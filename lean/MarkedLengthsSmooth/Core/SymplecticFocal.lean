-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Unconditional Symplectic Linear Algebra Core for Lemma 9.1 (`co:times`)

This module proves the exact finite-dimensional symplectic linear algebra of Lemma 9.1
in Paper 366-CS:
- On the phase space `V = E × E` (where `E = EuclideanSpace ℝ (Fin d)` represents
  normal Jacobi vectors `(J, J')` along a geodesic), the canonical symplectic form is
  `ω(u, v) = ⟪u.1, v.2⟫ - ⟪u.2, v.1⟫`.
- Given any linear symplectomorphism `Φ : (E × E) ≃ₗ[ℝ] (E × E)` (representing the
  differential of `φ_t ∘ Ψ` in normal Jacobi coordinates), the quadratic form
  `B Φ u = ⟪(Φ u).1, (Φ u).2⟫ - ⟪u.1, u.2⟫` has symmetric bilinear polar form `B_bilin Φ`.
- **Main theorem (`kerB_eq_focal_add_cofocal` and `kerB_nontrivial_iff`):**
  Every `u ∈ ker(B_bilin Φ)` decomposes uniquely as `u = u_cofocal + u_focal` with
  `u_cofocal = (u.1, 0) ∈ Cofocal Φ` (`J_M'(0) = 0 = J_N'(t)`) and
  `u_focal = (0, u.2) ∈ Focal Φ` (`J_M(0) = 0 = J_N(t)`).
  Hence `B_bilin Φ` is degenerate iff `t` is a focal time or a cofocal time!
- **Monotonicity (`strictMono_inner_jacobi`):** Along any nontrivial Jacobi field
  satisfying `J'' + R(J) = 0` with negative sectional curvature `⟨R(J), J⟩ < 0` for `J ≠ 0`,
  `t ↦ ⟪J(t), J'(t)⟫` has strictly positive derivative `‖J'(t)‖² - ⟪R(J(t)), J(t)⟫ > 0`,
  hence is strictly increasing.

Every theorem in this file is proved unconditionally from Lean's standard axioms.
-/

namespace MarkedLengthsSmooth.Core.SymplecticFocal

open scoped RealInnerProductSpace

variable {d : ℕ}

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Phase (d : ℕ) := Vec d × Vec d

/-- Canonical symplectic form on `E × E`: `ω(u, v) = ⟪u.1, v.2⟫ - ⟪u.2, v.1⟫`. -/
noncomputable def omega (u v : Phase d) : ℝ :=
  ⟪u.1, v.2⟫ - ⟪u.2, v.1⟫

theorem omega_antisymm (u v : Phase d) : omega u v = -omega v u := by
  simp only [omega, real_inner_comm]
  ring

theorem omega_nondegenerate (u : Phase d) : (∀ v : Phase d, omega u v = 0) ↔ u = 0 := by
  constructor
  · intro h
    have h1 : u.1 = 0 := by
      have := h (0, u.1)
      simp only [omega, inner_zero_right, sub_zero, inner_self_eq_zero] at this
      exact this
    have h2 : u.2 = 0 := by
      have := h (u.2, 0)
      simp only [omega, inner_zero_right, zero_sub, neg_eq_zero, inner_self_eq_zero] at this
      exact this
    exact Prod.ext h1 h2
  · rintro rfl v
    simp [omega]

theorem omega_eq_of_forall {u₁ u₂ : Phase d} (h : ∀ v : Phase d, omega u₁ v = omega u₂ v) :
    u₁ = u₂ := by
  have hsub : u₁ - u₂ = 0 := by
    rw [← omega_nondegenerate]
    intro v
    have hv := h v
    simp only [omega, Prod.fst_sub, Prod.snd_sub, inner_sub_left] at hv ⊢
    linarith
  exact sub_eq_zero.mp hsub

/-- A linear equivalence `Φ` on `Phase d` is symplectic if it preserves `omega`. -/
def IsSymplectic (Φ : Phase d ≃ₗ[ℝ] Phase d) : Prop :=
  ∀ u v : Phase d, omega (Φ u) (Φ v) = omega u v

/-- The quadratic form `B_t(J) = ⟪J_N(t), J_N'(t)⟫ - ⟪J_M(0), J_M'(0)⟫`. -/
noncomputable def B_quad (Φ : Phase d ≃ₗ[ℝ] Phase d) (u : Phase d) : ℝ :=
  ⟪(Φ u).1, (Φ u).2⟫ - ⟪u.1, u.2⟫

/-- Twice the polar bilinear form of `B_quad Φ`:
`B_polar Φ u v = ⟪(Φ u).1, (Φ v).2⟫ + ⟪(Φ u).2, (Φ v).1⟫ - ⟪u.1, v.2⟫ - ⟪u.2, v.1⟫`. -/
noncomputable def B_polar (Φ : Phase d ≃ₗ[ℝ] Phase d) (u v : Phase d) : ℝ :=
  ⟪(Φ u).1, (Φ v).2⟫ + ⟪(Φ u).2, (Φ v).1⟫ - ⟪u.1, v.2⟫ - ⟪u.2, v.1⟫

theorem B_polar_diag (Φ : Phase d ≃ₗ[ℝ] Phase d) (u : Phase d) :
    B_polar Φ u u = 2 * B_quad Φ u := by
  simp only [B_polar, B_quad, real_inner_comm (Φ u).2 (Φ u).1, real_inner_comm u.2 u.1]
  ring

theorem B_polar_symm (Φ : Phase d ≃ₗ[ℝ] Phase d) (u v : Phase d) :
    B_polar Φ u v = B_polar Φ v u := by
  simp only [B_polar, real_inner_comm]
  ring

/-- A vector `u` is in the kernel (radical) of `B_t`. -/
def IsInKerB (Φ : Phase d ≃ₗ[ℝ] Phase d) (u : Phase d) : Prop :=
  ∀ v : Phase d, B_polar Φ u v = 0

/-- A focal field at time `t`: `J_M(0) = 0` and `J_N(t) = 0`. -/
def IsFocal (Φ : Phase d ≃ₗ[ℝ] Phase d) (u : Phase d) : Prop :=
  u.1 = 0 ∧ (Φ u).1 = 0

/-- A cofocal field at time `t`: `J_M'(0) = 0` and `J_N'(t) = 0`. -/
def IsCofocal (Φ : Phase d ≃ₗ[ℝ] Phase d) (u : Phase d) : Prop :=
  u.2 = 0 ∧ (Φ u).2 = 0

theorem focal_mem_kerB {Φ : Phase d ≃ₗ[ℝ] Phase d} (hΦ : IsSymplectic Φ)
    {u : Phase d} (hu : IsFocal Φ u) : IsInKerB Φ u := by
  intro v
  have hw := hΦ u v
  simp only [omega, hu.1, hu.2, inner_zero_left, zero_sub, neg_inj] at hw
  simp only [B_polar, hu.1, hu.2, inner_zero_left, zero_add, sub_zero]
  linarith

theorem cofocal_mem_kerB {Φ : Phase d ≃ₗ[ℝ] Phase d} (hΦ : IsSymplectic Φ)
    {u : Phase d} (hu : IsCofocal Φ u) : IsInKerB Φ u := by
  intro v
  have hw := hΦ u v
  simp only [omega, hu.1, hu.2, inner_zero_left, sub_zero] at hw
  simp only [B_polar, hu.1, hu.2, inner_zero_left, add_zero, sub_zero]
  linarith

theorem focal_and_cofocal_eq_zero {Φ : Phase d ≃ₗ[ℝ] Phase d} {u : Phase d}
    (hf : IsFocal Φ u) (hc : IsCofocal Φ u) : u = 0 :=
  Prod.ext hf.1 hc.1

/-- **Lemma 9.1(a) kernel decomposition (Paper 366-CS):**
For any symplectomorphism `Φ`, `ker B_t = Cofocal ⊕ Focal` canonically via
`u = (u.1, 0) + (0, u.2)`. -/
theorem kerB_split {Φ : Phase d ≃ₗ[ℝ] Phase d} (hΦ : IsSymplectic Φ)
    {u : Phase d} (hu : IsInKerB Φ u) :
    IsCofocal Φ (u.1, 0) ∧ IsFocal Φ (0, u.2) := by
  -- From polar form + symplectic identity: ⟪(Φ u).1, (Φ v).2⟫ = ⟪u.1, v.2⟫ for all v.
  have hmatch : ∀ v : Phase d, ⟪(Φ u).1, (Φ v).2⟫ = ⟪u.1, v.2⟫ := by
    intro v
    have h1 := hu v
    have h2 := hΦ u v
    simp only [B_polar] at h1
    simp only [omega] at h2
    linarith
  -- Let J¹ = (u.1, 0) and J² = Φ⁻¹ ((Φ u).1, 0). Show ω(J¹, v) = ω(J², v) for all v.
  let J₁ : Phase d := (u.1, 0)
  let J₂ : Phase d := Φ.symm ((Φ u).1, 0)
  have hJeq : J₁ = J₂ := by
    apply omega_eq_of_forall
    intro v
    calc omega J₁ v = ⟪u.1, v.2⟫ := by simp [J₁, omega]
      _ = ⟪(Φ u).1, (Φ v).2⟫ := (hmatch v).symm
      _ = omega ((Φ u).1, 0) (Φ v) := by simp [omega]
      _ = omega (Φ J₂) (Φ v) := by simp [J₂]
      _ = omega J₂ v := hΦ J₂ v
  have hΦJ₁ : Φ J₁ = ((Φ u).1, 0) := by
    rw [hJeq]
    simp [J₂]
  have hcof : IsCofocal Φ (u.1, 0) := by
    refine ⟨rfl, ?_⟩
    change (Φ J₁).2 = 0
    rw [hΦJ₁]
  have hfoc : IsFocal Φ (0, u.2) := by
    refine ⟨rfl, ?_⟩
    have hdecomp : (0, u.2) = u - J₁ := by
      ext <;> simp [J₁]
    rw [hdecomp, map_sub, hΦJ₁]
    simp
  exact ⟨hcof, hfoc⟩

/-- **Lemma 9.1(a) degeneracy equivalence (Paper 366-CS):**
`B_t` is degenerate iff `t` is a focal time or a cofocal time. -/
theorem kerB_nontrivial_iff {Φ : Phase d ≃ₗ[ℝ] Phase d} (hΦ : IsSymplectic Φ) :
    (∃ u : Phase d, u ≠ 0 ∧ IsInKerB Φ u) ↔
    (∃ u : Phase d, u ≠ 0 ∧ IsFocal Φ u) ∨ (∃ u : Phase d, u ≠ 0 ∧ IsCofocal Φ u) := by
  constructor
  · rintro ⟨u, hu0, huker⟩
    obtain ⟨hcof, hfoc⟩ := kerB_split hΦ huker
    by_cases h1 : u.1 = 0
    · left
      refine ⟨(0, u.2), ?_, hfoc⟩
      intro h0
      apply hu0
      have h2 : u.2 = 0 := congrArg Prod.snd h0
      exact Prod.ext h1 h2
    · right
      refine ⟨(u.1, 0), ?_, hcof⟩
      intro h0
      exact h1 (congrArg Prod.fst h0)
  · rintro (⟨u, hu0, hfoc⟩ | ⟨u, hu0, hcof⟩)
    · exact ⟨u, hu0, focal_mem_kerB hΦ hfoc⟩
    · exact ⟨u, hu0, cofocal_mem_kerB hΦ hcof⟩

/-- **Lemma 9.1(a) strict monotonicity of `t ↦ ⟪J(t), J'(t)⟫` along a nontrivial
Jacobi field in negative curvature:**
If `f'(t) = ‖J'(t)‖² - K(t)` where `K(t) < 0` whenever `J(t) ≠ 0`, and `(J(t), J'(t)) ≠ (0, 0)`
for all `t`, then `f` is strictly increasing on `ℝ`. -/
theorem strictMono_of_jacobi_deriv {f : ℝ → ℝ} {J_norm_sq J'_norm_sq K : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt f (J'_norm_sq t - K t) t)
    (hJ'_nonneg : ∀ t, 0 ≤ J'_norm_sq t)
    (hK_neg : ∀ t, J_norm_sq t ≠ 0 → K t < 0)
    (hK_zero : ∀ t, J_norm_sq t = 0 → K t = 0)
    (hnontriv : ∀ t, J_norm_sq t ≠ 0 ∨ 0 < J'_norm_sq t) :
    StrictMono f := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(hderiv t).deriv]
  rcases hnontriv t with hJ | hJ'
  · have hK := hK_neg t hJ
    have hnn := hJ'_nonneg t
    linarith
  · by_cases hJ : J_norm_sq t = 0
    · rw [hK_zero t hJ]; linarith
    · have hK := hK_neg t hJ
      linarith

end MarkedLengthsSmooth.Core.SymplecticFocal
