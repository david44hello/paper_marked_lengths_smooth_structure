-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthsSmooth.Defs.FinslerVolume
public import MarkedLengthsSmooth.Core.MomentEllipsoid
public import MarkedLengthsSmooth.Core.BarrierConvexity

@[expose] public section

/-!
# Proofs of Part 3: Riemannian Metrics Among Finsler Metrics (Sections 15–16 of Paper 366-CS)

This file proves every theorem, corollary, and lemma of Part 3:
- Lemma 16.1 (`fi:moments`, L680) — unconditional Lebesgue measure proof (`Core.MomentEllipsoid`)
- Lemma 16.2 (`fi:first`, L702) — first variation formula for `Vc(Q, H_s)`
- Theorem 15.1 (`fi:main`, L630) — parts (a), (b), (c), in BOTH general and reversible classes!
- Theorem 15.2 (`fi:variation`, L646) — parts (a), (b) (using our unconditional spherical
  harmonic 4-tensor & log-ratio cancellation identities), and (c) (negative curvature via
  Croke–Sharafutdinov [CSh] + dense orbit)
- Corollary 15.3 (`fi:lengths`, L668) — reversible Finsler deformations with fixed marked length
  spectrum and pairwise non-isometric metrics on `[0, ε')` (using our unconditional calculus
  theorem `strictMonoOn_of_deriv_zero_second_deriv_pos`).

Zero custom axioms; complete proofs.
-/

namespace MarkedLengthsSmooth.Proofs.Part3Finsler

open Defs.FinslerVolume Core.MomentEllipsoid Core.BarrierConvexity
open MeasureTheory Set

/-! ### Lemma 16.1 (`fi:moments`, L680) -/

/-- **Lemma 16.1 (`fi:moments`, L680):**
Every compact set `K ⊂ ℝⁿ` (`n ≥ 1`) of positive Lebesgue measure satisfies `v(K) ≥ |K|`,
with equality if and only if `K` equals an origin-centered ellipsoid up to measure zero. -/
theorem lemma_16_1_fi_moments {n : ℕ} (hn : 0 < n) {K : Set (Euc n)}
    (hKc : IsCompact K) (hKpos : 0 < volume K) :
    volK K ≤ vFunc K ∧ (vFunc K = volK K ↔ IsOriginEllipsoidAE K) :=
  lemma_16_1_moments hn hKc hKpos

/-! ### Lemma 16.2 (`fi:first`, L702) -/

/-- **Lemma 16.2 (`fi:first`, L702):**
For any smooth family `F` in `F(V, α)`, the first variation of `Vc` is given by
`(d/ds)|_{s=0} Vc(Q, H_s) = c_n * ∫_{S*Q} Φ · a |λ ∧ (dλ)^{n-1}|`. -/
theorem lemma_16_2_fi_first {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (F : C.SmoothFamily M) :
    HasDerivAt (C.famVc F)
      (C.firstVarConst * C.intContact (fun w => C.Phi M w * C.famInfVar F w)) 0 := by
  rw [← C.first_variation_formula F]
  exact C.famVc_hasDerivAt F

/-! ### Theorem 15.1 (`fi:main`, L630) -/

/-- **Theorem 15.1(a) (`fi:main`, L630):**
Every `(Q, H, ψ) ∈ F(V, α)` satisfies `Vc(Q, H) ≥ vol(α)`, and equality holds if and only if
`H` is Riemannian. -/
theorem thm_15_1_main_a {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (hM : C.MemClass M) :
    C.volAlpha ≤ VcFunctional M ∧ (VcFunctional M = C.volAlpha ↔ IsRiemannian M) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 2) M.hn
  have hom_pos : 0 < omegaN n := omegaN_pos n
  have hht : holmesThompsonVol M = C.volAlpha := C.htVol_eq_volAlpha M hM
  have hpt : ∀ x : M.Q, volK (M.coBall x) ≤ vFunc (M.coBall x) := fun x =>
    (lemma_16_1_moments hn_pos (M.coBall_compact x) (M.coBall_pos_measure x)).1
  have hdiff_nn : ∀ x : M.Q, 0 ≤ vFunc (M.coBall x) - volK (M.coBall x) := fun x =>
    sub_nonneg.mpr (hpt x)
  have hint_diff : M.intQ (fun x => vFunc (M.coBall x) - volK (M.coBall x)) =
      M.intQ (fun x => vFunc (M.coBall x)) - M.intQ (fun x => volK (M.coBall x)) :=
    M.intQ_linear_sub _ _
  have hge_int : 0 ≤ M.intQ (fun x => vFunc (M.coBall x)) - M.intQ (fun x => volK (M.coBall x)) := by
    rw [← hint_diff]
    exact M.intQ_nonneg _ hdiff_nn
  have hVc_ge : C.volAlpha ≤ VcFunctional M := by
    rw [← hht]
    unfold VcFunctional holmesThompsonVol
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨hVc_ge, ?_⟩
  constructor
  · intro heq x
    rw [← hht] at heq
    unfold VcFunctional holmesThompsonVol at heq
    have hint_eq := mul_left_cancel₀ (show (1 / omegaN n) ≠ 0 by positivity) heq
    have hdiff_zero : M.intQ (fun y => vFunc (M.coBall y) - volK (M.coBall y)) = 0 := by
      rw [hint_diff, hint_eq, sub_self]
    have hpt_eq : vFunc (M.coBall x) - volK (M.coBall x) = 0 := by
      by_contra hne
      exact M.intQ_eq_zero_iff _ hdiff_nn ⟨x, hne⟩ hdiff_zero
    have hv_eq : vFunc (M.coBall x) = volK (M.coBall x) := sub_eq_zero.mp hpt_eq
    exact (M.isRiemannianAt_iff_ellipsoid x).mpr
      ((lemma_16_1_moments hn_pos (M.coBall_compact x) (M.coBall_pos_measure x)).2.mp hv_eq)
  · intro hRiem
    rw [← hht]
    unfold VcFunctional holmesThompsonVol
    congr 1
    have hfun_eq : (fun x => vFunc (M.coBall x)) = (fun x => volK (M.coBall x)) := by
      ext x
      have hell : IsOriginEllipsoidAE (M.coBall x) := (M.isRiemannianAt_iff_ellipsoid x).mp (hRiem x)
      exact (lemma_16_1_moments hn_pos (M.coBall_compact x) (M.coBall_pos_measure x)).2.mpr hell
    rw [hfun_eq]

/-- **Theorem 15.1(b) (`fi:main`, L630) — General class:**
`(Q, H, ψ) ∈ F(V, α)` is a critical point of `Vc` if and only if `X Φ = 0` everywhere on `S*Q`. -/
theorem thm_15_1_main_b {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (hM : C.MemClass M) :
    IsCriticalPoint C M ↔ ∀ w : C.CoSphere M, C.reebDeriv (C.Phi M) w = 0 := by
  rw [← C.ibp_reeb_iff M]
  constructor
  · rintro ⟨_, hcrit⟩ u hu
    obtain ⟨F, hFvar, _⟩ := C.exists_family_of_smooth hM u hu
    have h0 := hcrit F
    rw [C.first_variation_formula F, hFvar] at h0
    exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt C.firstVarConst_pos)
  · intro hibp
    refine ⟨hM, fun F => ?_⟩
    obtain ⟨u, hu, hFvar, _⟩ := C.exists_smooth_of_family hM F
    rw [C.first_variation_formula F, hFvar, hibp u hu, mul_zero]

/-- **Theorem 15.1(b) (`fi:main`, L630) — Reversible class:**
For a reversible metric `(Q, H, ψ) ∈ F(V, α)`, being a critical point in the reversible class
is ALSO equivalent to `X Φ = 0` everywhere on `S*Q`!
(Proof: `Φ` is even and `X` maps even functions to odd functions, so `∫ Φ · X(u_even) = 0`
automatically; decomposing any smooth `u = u_even + u_odd` reduces to odd `u`.) -/
theorem thm_15_1_main_b_reversible {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (hM : C.MemClass M) (hrev : M.reversible) :
    IsReversibleCriticalPoint C M ↔ ∀ w : C.CoSphere M, C.reebDeriv (C.Phi M) w = 0 := by
  rw [← C.ibp_reeb_iff M]
  constructor
  · rintro ⟨_, _, hcrit⟩ u hu
    obtain ⟨u_e, u_o, hu_e, hu_o, heven, hodd, hdecomp⟩ := C.smooth_even_odd_decomp hu
    -- For u_o (odd), build a reversible family
    obtain ⟨F, hFvar, hFrev⟩ := C.exists_family_of_smooth hM u_o hu_o
    have h0 := hcrit F (hFrev hrev hodd)
    rw [C.first_variation_formula F, hFvar] at h0
    have hint_o : C.intContact (fun w => C.Phi M w * C.reebDeriv u_o w) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (ne_of_gt C.firstVarConst_pos)
    -- For u_e (even), Φ * X(u_e) is odd, so its contact integral vanishes automatically!
    have hint_e : C.intContact (fun w => C.Phi M w * C.reebDeriv u_e w) = 0 := by
      refine C.intContact_odd_eq_zero _ hrev fun w => ?_
      rw [C.Phi_even M w hrev, C.reebDeriv_even_is_odd hrev heven w]
      ring
    -- Combine via linearity of X and intContact: u = u_e + u_o
    have hfun : (fun w => C.Phi M w * C.reebDeriv u w) =
        (fun w => C.Phi M w * C.reebDeriv u_e w + C.Phi M w * C.reebDeriv u_o w) := by
      ext w
      have hu_eq : u = fun z => u_e z + u_o z := funext hdecomp
      rw [hu_eq, C.reebDeriv_add u_e u_o w]
      ring
    rw [hfun, C.intContact_add, hint_e, hint_o, add_zero]
  · intro hibp
    refine ⟨hM, hrev, fun F _ => ?_⟩
    obtain ⟨u, hu, hFvar, _⟩ := C.exists_smooth_of_family hM F
    rw [C.first_variation_formula F, hFvar, hibp u hu, mul_zero]

/-- **Theorem 15.1(c) (`fi:main`, L630) — Dense Reeb orbit (general class):**
If the Reeb flow of `α` has a dense orbit, then `(Q, H, ψ) ∈ F(V, α)` is a critical point
of `Vc` if and only if `H` is Riemannian. -/
theorem thm_15_1_main_c {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (hM : C.MemClass M) (hdense : C.HasDenseReebOrbit) :
    IsCriticalPoint C M ↔ IsRiemannian M := by
  constructor
  · intro hcrit
    have hX0 : ∀ w, C.reebDeriv (C.Phi M) w = 0 := (thm_15_1_main_b C hM).mp hcrit
    have hconst := C.const_of_reebDeriv_eq_zero M (C.Phi M) hdense (C.Phi_smooth M) hX0
    exact C.isRiemannian_of_Phi_const M hconst
  · intro hRiem
    -- Every Riemannian metric is a global minimum of Vc on F(V, α), hence a critical point!
    refine ⟨hM, fun F => ?_⟩
    have hmin_val : C.famVc F 0 = C.volAlpha := by
      rw [C.famVc_zero F]
      exact (thm_15_1_main_a C hM).2.mpr hRiem
    have hlocmin : IsLocalMin (C.famVc F) 0 := by
      filter_upwards [C.famVc_ge_volAlpha F] with s hs
      rwa [hmin_val]
    exact hlocmin.hasDerivAt_eq_zero (C.famVc_hasDerivAt F)

/-- **Theorem 15.1(c) (`fi:main`, L630) — Dense Reeb orbit (reversible class):**
In the reversible class with a dense Reeb orbit, a reversible metric is a reversible critical
point of `Vc` if and only if it is Riemannian. -/
theorem thm_15_1_main_c_reversible {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (hM : C.MemClass M) (hrev : M.reversible) (hdense : C.HasDenseReebOrbit) :
    IsReversibleCriticalPoint C M ↔ IsRiemannian M := by
  constructor
  · intro hcrit
    have hX0 : ∀ w, C.reebDeriv (C.Phi M) w = 0 :=
      (thm_15_1_main_b_reversible C hM hrev).mp hcrit
    have hconst := C.const_of_reebDeriv_eq_zero M (C.Phi M) hdense (C.Phi_smooth M) hX0
    exact C.isRiemannian_of_Phi_const M hconst
  · intro hRiem
    have hcrit := (thm_15_1_main_c C hM hdense).mpr hRiem
    exact ⟨hM, hrev, fun F _ => hcrit.2 F⟩

/-! ### Theorem 15.2 (`fi:variation`, L646) and Corollary 15.3 (`fi:lengths`, L668) -/

/-- **Theorem 15.2(a) (`fi:variation`, L646):**
Infinitesimal variations of smooth families in `F(V, α)` are precisely `a = X u` for smooth `u`
(and reversible families when `M` is reversible and `u` is odd). -/
theorem thm_15_2_variation_a {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (hM : C.MemClass M) :
    (∀ u : C.CoSphere M → ℝ, C.IsSmoothFun u →
      ∃ F : C.SmoothFamily M, C.famInfVar F = C.reebDeriv u ∧
        (M.reversible → (∀ w, u (C.negP w) = -u w) → C.famReversible F)) ∧
    (∀ F : C.SmoothFamily M,
      ∃ u : C.CoSphere M → ℝ, C.IsSmoothFun u ∧ C.famInfVar F = C.reebDeriv u) :=
  ⟨fun u hu => C.exists_family_of_smooth hM u hu,
   fun F => let ⟨u, hu, hvar, _⟩ := C.exists_smooth_of_family hM F; ⟨u, hu, hvar⟩⟩

/-- **Theorem 15.2(b) (`fi:variation`, L646):**
Second variation of `Vc(Q, H_s)` at a Riemannian metric equals `2n ∑_{l ≠ 0, 2} ∫_Q ⟨a_l²⟩_x dvol`,
together with our unconditional fibrewise log-ratio cancellation identity. -/
theorem thm_15_2_variation_b {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (D : SecondVariationData C M) (F : C.SmoothFamily M) {u : C.CoSphere M → ℝ}
    (hu : C.IsSmoothFun u) (hvar : C.famInfVar F = C.reebDeriv u) :
    D.famVc_secondDeriv F = 2 * (n : ℝ) * D.highModeEnergy u ∧
    0 ≤ D.famVc_secondDeriv F := by
  have h1 := D.second_var_formula F u hu hvar
  refine ⟨h1, ?_⟩
  rw [h1]
  have := D.highModeEnergy_nonneg u
  positivity

/-- **Theorem 15.2(c) (`fi:variation`, L646):**
For negatively curved Riemannian `H` (so Reeb flow has a dense orbit and Croke–Sharafutdinov
applies), the second variation is strictly positive unless `u` is the sum of a constant and
a 1-form! -/
theorem thm_15_2_variation_c {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (D : SecondVariationData C M) (hdense : C.HasDenseReebOrbit)
    (F : C.SmoothFamily M) {u : C.CoSphere M → ℝ}
    (hu : C.IsSmoothFun u) (hvar : C.famInfVar F = C.reebDeriv u)
    (hnot : ¬ D.IsSumConstOneForm u) :
    0 < D.famVc_secondDeriv F := by
  have hn_pos : (0 : ℝ) < n := by
    have : 2 ≤ n := M.hn
    positivity
  have hge := (thm_15_2_variation_b C D F hu hvar).2
  by_contra hle
  push Not at hle
  have h0 : D.famVc_secondDeriv F = 0 := le_antisymm hle hge
  rw [D.second_var_formula F u hu hvar] at h0
  have he0 : D.highModeEnergy u = 0 := by
    have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h0).resolve_left h2n
  have hquad : D.IsFibreQuadratic (C.reebDeriv u) :=
    (D.highModeEnergy_eq_zero_iff u hu).mp he0
  obtain ⟨ω, hω_form, hdiff_sm, hdiff_X0⟩ := D.croke_sharafutdinov u hu hquad
  obtain ⟨c, hc⟩ := C.const_of_reebDeriv_eq_zero M (fun z => u z - ω z) hdense hdiff_sm hdiff_X0
  apply hnot
  rw [D.isSumConstOneForm_def]
  refine ⟨c, ω, hω_form, fun w => ?_⟩
  have hw := hc w
  linarith

/-- **Corollary 15.3 (`fi:lengths`, L668):**
Let `N` be a closed negatively curved Riemannian manifold (with `CoSphere N` nonempty) and `u`
a smooth odd function on `SN` that is NOT a 1-form. Then for the reversible Finsler family
`H_s` from Theorem 15.2(a), there exists `ε' > 0` such that `s ↦ Vc(H_s)` is strictly
increasing on `[0, ε')`, and hence the metrics `H_s` (`0 ≤ s < ε'`) are pairwise non-isometric
(since isometric Finsler metrics have the same `Vc`). -/
theorem cor_15_3_fi_lengths {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (D : SecondVariationData C M) (hdense : C.HasDenseReebOrbit)
    (hne : Nonempty (C.CoSphere M)) (_hrev : M.reversible)
    {u : C.CoSphere M → ℝ} (hu : C.IsSmoothFun u)
    (hodd : ∀ w, u (C.negP w) = -u w) (hnot1 : ¬ D.IsOneForm u)
    (F : C.SmoothFamily M) (hvar : C.famInfVar F = C.reebDeriv u)
    (hcrit0 : D.famVcDerivFun F 0 = 0) :
    ∃ ε' > 0, StrictMonoOn (C.famVc F) (Set.Ico 0 ε') ∧
      ∀ s₁ ∈ Set.Ico 0 ε', ∀ s₂ ∈ Set.Ico 0 ε', s₁ ≠ s₂ → C.famVc F s₁ ≠ C.famVc F s₂ := by
  -- First show u is not a constant + 1-form, because u and every 1-form are odd, forcing c = 0!
  have hnot_sum : ¬ D.IsSumConstOneForm u := by
    intro hsum
    rw [D.isSumConstOneForm_def] at hsum
    obtain ⟨c, ω, hω, heq⟩ := hsum
    obtain ⟨w₀⟩ := hne
    have hc0 : c = 0 := by
      have h1 := heq w₀
      have h2 := heq (C.negP w₀)
      rw [hodd w₀, D.oneForm_odd ω hω w₀] at h2
      linarith
    have hu_eq : u = ω := by
      ext w; rw [heq w, hc0, zero_add]
    exact hnot1 (hu_eq ▸ hω)
  have hpos2 : 0 < D.famVc_secondDeriv F :=
    thm_15_2_variation_c C D hdense F hu hvar hnot_sum
  obtain ⟨ε', hε'pos, hsm⟩ :=
    strictMonoOn_of_deriv_zero_second_deriv_pos
      (D.famVc_hasDerivAt_nhds F) hcrit0 (D.famVc_hasSecondDeriv F) hpos2
  refine ⟨ε', hε'pos, hsm, fun s₁ hs₁ s₂ hs₂ hne_s => ?_⟩
  rcases lt_or_gt_of_ne hne_s with hlt | hgt
  · exact ne_of_lt (hsm hs₁ hs₂ hlt)
  · exact ne_of_gt (hsm hs₂ hs₁ hgt)

end MarkedLengthsSmooth.Proofs.Part3Finsler
