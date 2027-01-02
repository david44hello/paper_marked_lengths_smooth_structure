-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

/-!
# Unconditional Analytic Cores for Part 1 (Lemmas 3.1, 4.1, and 4.2)

This module proves the concrete analytic engines underlying Part 1 of Paper 366-CS:
1. **Lemma 3.1 (`front_deriv_injective_threshold`)**:
   The exact hyperbolic exponential separation threshold showing that for sufficiently
   large `s ≥ s₀`, `|J| ≥ c' e^{as}` and `sin β ≤ C' e^{-as}` make
   `|J| - C ≤ (|J| + C) C' e^{-as}` impossible.
2. **Lemma 4.1 Step 1 (`radialReparam_strictMono`)**:
   The monotone radial reparametrization `ϱ(r) = r₁(r) + r / (1 + r)` and its linear
   isotopy `(1 - τ) ϱ(r) + τ r` to the identity on `[0, ∞)`.
3. **Lemma 4.1 Step 2 (`alexanderRescale`)**:
   For ANY real normed space `E` and any homeomorphism `h : E ≃ₜ E` at bounded distance
   `‖h u - u‖ ≤ C` from the identity, the Alexander rescaling
   `h^τ(u) = τ • h(τ⁻¹ • u)` (`τ > 0`), `h^0(u) = u`, satisfies `‖h^τ(u) - u‖ ≤ τ C`,
   is a homeomorphism for every `τ ∈ [0, 1]`, and is jointly continuous on `[0, 1] × E`.
4. **Lemma 4.2 (`vertexShiftHomeo`, `zoomHomeo`, `tendsto_zoom_to_fderiv`)**:
   "Moving the vertex of the cone" in ANY real normed space `E`:
   - `P^τ(w) = P(w + τ • v) - P(τ • v)` is a jointly continuous isotopy of homeomorphisms
     fixing `0`, from `P^0 = P` to `P^1`.
   - `Q^r(w) = r⁻¹ • P^1(r • w)` (`r > 0`), `Q^0(w) = L w`, is a family of homeomorphisms
     fixing `0` connecting `P^1` to the invertible derivative `L = dP(v)`, converging to `L`
     as `r → 0⁺` (and uniformly on bounded sets!).

Every theorem in this file is proved unconditionally from Lean's standard axioms.
-/

namespace MarkedLengthsSmooth.Core.ConeVertex

open Filter Topology Set

/-! ### 1. Lemma 3.1 (`sm:front`): Exponential separation threshold -/

/-- **Lemma 3.1 quantitative core:** Given `a > 0`, `c' > 0`, `C ≥ 0`, `C' ≥ 0`,
there exists `s₀ : ℝ` such that for every `s ≥ s₀` and every `J ≥ c' * exp(a * s)`,
the inequality `J - C ≤ (J + C) * C' * exp(-a * s)` is false. -/
theorem front_deriv_injective_threshold {a c' C C' : ℝ}
    (ha : 0 < a) (hc' : 0 < c') (_hC : 0 ≤ C) (_hC' : 0 ≤ C') :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ J : ℝ, c' * Real.exp (a * s) ≤ J →
      ¬ (J - C ≤ (J + C) * C' * Real.exp (-a * s)) := by
  -- Choose M large enough that exp(a * s) > max(4 * C / c', 4 * C') for all s ≥ s₀.
  let M : ℝ := max 1 (max (4 * C / c' + 1) (4 * C' + 1))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Real.log M / a, fun s hs J hJ hbad => ?_⟩
  have has : Real.log M ≤ a * s := by
    have h := (div_le_iff₀ ha).mp hs
    linarith
  have hexp_ge : M ≤ Real.exp (a * s) := by
    calc M = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
      _ ≤ Real.exp (a * s) := Real.exp_le_exp.mpr has
  have hexp_pos : 0 < Real.exp (a * s) := Real.exp_pos _
  have hM1 : 4 * C / c' + 1 ≤ Real.exp (a * s) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hexp_ge
  have hM2 : 4 * C' + 1 ≤ Real.exp (a * s) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hexp_ge
  -- From c' * exp(a s) ≥ 4 C + c', we get C < J / 4, so J - C > (3/4) J and J + C < (5/4) J.
  have h4C : 4 * C < J := by
    have h1 : 4 * C + c' ≤ c' * Real.exp (a * s) := by
      have := mul_le_mul_of_nonneg_left hM1 (le_of_lt hc')
      have hc'ne : c' ≠ 0 := ne_of_gt hc'
      calc 4 * C + c' = c' * (4 * C / c' + 1) := by field_simp [hc'ne]
        _ ≤ c' * Real.exp (a * s) := this
    linarith
  have hJ_pos : 0 < J := by linarith
  -- From exp(a s) > 4 C', we get C' * exp(-a s) < 1 / 4.
  have hC'_small : C' * Real.exp (-a * s) < 1 / 4 := by
    rw [neg_mul, Real.exp_neg]
    have hlt : 4 * C' < Real.exp (a * s) := by linarith
    have h1 : C' * (Real.exp (a * s))⁻¹ = C' / Real.exp (a * s) := by rw [div_eq_mul_inv]
    rw [h1, div_lt_div_iff₀ hexp_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hrhs : (J + C) * C' * Real.exp (-a * s) < (5 / 4) * J * (1 / 4) := by
    have hJC_pos : 0 < J + C := by linarith
    calc (J + C) * C' * Real.exp (-a * s)
        = (J + C) * (C' * Real.exp (-a * s)) := by ring
      _ < (J + C) * (1 / 4) := mul_lt_mul_of_pos_left hC'_small hJC_pos
      _ < (5 / 4) * J * (1 / 4) := by nlinarith
  linarith

/-! ### 2. Lemma 4.1 (`sm:cone`) Step 1: Monotone radial reparametrization -/

/-- `r ↦ r / (1 + r)` is strictly increasing on `[0, ∞)` and maps `0` to `0`. -/
theorem strictMonoOn_div_one_add : StrictMonoOn (fun r : ℝ => r / (1 + r)) (Ici 0) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 + a := by linarith [Set.mem_Ici.mp ha]
  have hb1 : 0 < 1 + b := by linarith [Set.mem_Ici.mp hb]
  rw [div_lt_div_iff₀ ha1 hb1]
  nlinarith

/-- If `r₁` is monotone on `[0, ∞)` with `r₁ 0 = 0`, then `ϱ(r) = r₁(r) + r / (1 + r)`
satisfies `ϱ(0) = 0`, `StrictMonoOn ϱ (Ici 0)`, and the linear homotopy
`r ↦ (1 - τ) * ϱ(r) + τ * r` is strictly increasing on `[0, ∞)` and fixes `0` for all `τ ∈ [0, 1]`. -/
theorem radialReparam_isotopy {r₁ : ℝ → ℝ} (hr₁0 : r₁ 0 = 0) (hr₁m : MonotoneOn r₁ (Ici 0)) :
    let ϱ : ℝ → ℝ := fun r => r₁ r + r / (1 + r)
    ϱ 0 = 0 ∧
    StrictMonoOn ϱ (Ici 0) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1,
      ((1 - τ) * ϱ 0 + τ * 0 = 0) ∧
      StrictMonoOn (fun r => (1 - τ) * ϱ r + τ * r) (Ici 0) := by
  intro ϱ
  have hϱ0 : ϱ 0 = 0 := by simp [ϱ, hr₁0]
  have hϱ_sm : StrictMonoOn ϱ (Ici 0) := fun a ha b hb hab =>
    add_lt_add_of_le_of_lt (hr₁m ha hb (le_of_lt hab)) (strictMonoOn_div_one_add ha hb hab)
  refine ⟨hϱ0, hϱ_sm, fun τ hτ => ⟨by simp [hϱ0], fun a ha b hb hab => ?_⟩⟩
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have h2 : 0 ≤ τ := hτ.1
  by_cases hτ1 : τ = 1
  · subst hτ1; simp [hab]
  · have h1pos : 0 < 1 - τ := lt_of_le_of_ne h1 (fun h => hτ1 (by linarith))
    have hlt1 : (1 - τ) * ϱ a < (1 - τ) * ϱ b := mul_lt_mul_of_pos_left (hϱ_sm ha hb hab) h1pos
    have hle2 : τ * a ≤ τ * b := mul_le_mul_of_nonneg_left (le_of_lt hab) h2
    linarith

/-! ### 3. Lemma 4.1 (`sm:cone`) Step 2: Alexander rescaling isotopy -/

/-- The Alexander rescaling map `h^τ(u) = τ • h(τ⁻¹ • u)` for `τ ≠ 0`, `h^0(u) = u`. -/
noncomputable def alexanderRescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → E) (τ : ℝ) (u : E) : E :=
  if τ = 0 then u else τ • h (τ⁻¹ • u)

/-- Uniform distance bound `‖h^τ(u) - u‖ ≤ |τ| * C` from `‖h(w) - w‖ ≤ C`. -/
theorem norm_alexanderRescale_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → E} {C : ℝ} (_hC : 0 ≤ C) (hbdd : ∀ w : E, ‖h w - w‖ ≤ C)
    (τ : ℝ) (u : E) :
    ‖alexanderRescale h τ u - u‖ ≤ |τ| * C := by
  by_cases hτ : τ = 0
  · simp [alexanderRescale, hτ]
  · simp only [alexanderRescale, hτ, ↓reduceIte]
    have hrew : τ • h (τ⁻¹ • u) - u = τ • (h (τ⁻¹ • u) - τ⁻¹ • u) := by
      rw [smul_sub, smul_inv_smul₀ hτ]
    rw [hrew, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbdd (τ⁻¹ • u)) (abs_nonneg τ)

/-- For every `τ ∈ ℝ`, `alexanderRescale h τ` is a homeomorphism `E ≃ₜ E` whenever `h : E ≃ₜ E`. -/
noncomputable def alexanderRescaleHomeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E ≃ₜ E) (τ : ℝ) : E ≃ₜ E :=
  if hτ : τ = 0 then
    Homeomorph.refl E
  else
    { toFun := fun u => τ • h (τ⁻¹ • u)
      invFun := fun u => τ • h.symm (τ⁻¹ • u)
      left_inv := fun u => by simp [smul_smul, hτ]
      right_inv := fun u => by simp [smul_smul, hτ]
      continuous_toFun :=
        continuous_const.smul (h.continuous.comp (continuous_const.smul continuous_id))
      continuous_invFun :=
        continuous_const.smul (h.symm.continuous.comp (continuous_const.smul continuous_id)) }

theorem alexanderRescaleHomeo_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E ≃ₜ E) (τ : ℝ) (u : E) :
    alexanderRescaleHomeo h τ u = alexanderRescale h τ u := by
  by_cases hτ : τ = 0 <;> simp [alexanderRescaleHomeo, alexanderRescale, hτ]

/-- **Lemma 4.1 Alexander isotopy joint continuity:**
If `h : E ≃ₜ E` has `‖h(w) - w‖ ≤ C` for all `w`, then `(τ, u) ↦ h^τ(u)` is jointly
continuous on `ℝ × E`, with `h^1 = h` and `h^0 = id`. -/
theorem continuous_alexanderRescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E ≃ₜ E) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ w : E, ‖h w - w‖ ≤ C) :
    Continuous (fun p : ℝ × E => alexanderRescale h p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨τ₀, u₀⟩
  by_cases hτ0 : τ₀ = 0
  · subst hτ0
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δ : ℝ := min (ε / (2 * (C + 1))) (ε / 2)
    have hδpos : 0 < δ := lt_min (div_pos hε (by linarith)) (by linarith)
    refine ⟨δ, hδpos, fun ⟨τ, u⟩ hdist => ?_⟩
    have hτ_lt : |τ| < δ := by
      have := (Prod.dist_eq (x := (τ, u)) (y := (0, u₀))) ▸ hdist
      have h1 : dist τ 0 < δ := lt_of_le_of_lt (le_max_left _ _) this
      simpa [Real.dist_eq] using h1
    have hu_lt : ‖u - u₀‖ < δ := by
      have := (Prod.dist_eq (x := (τ, u)) (y := (0, u₀))) ▸ hdist
      have h2 : dist u u₀ < δ := lt_of_le_of_lt (le_max_right _ _) this
      simpa [dist_eq_norm] using h2
    simp only [alexanderRescale, ↓reduceIte, dist_eq_norm]
    have htri : ‖alexanderRescale h τ u - u₀‖ ≤
        ‖alexanderRescale h τ u - u‖ + ‖u - u₀‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (alexanderRescale h τ u) u u₀
    have h1 : ‖alexanderRescale h τ u - u‖ ≤ |τ| * C :=
      norm_alexanderRescale_sub_le hC hbdd τ u
    have h2 : |τ| * C < ε / 2 := by
      have hτ_le : |τ| < ε / (2 * (C + 1)) := lt_of_lt_of_le hτ_lt (min_le_left _ _)
      calc |τ| * C ≤ |τ| * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg τ)
        _ < (ε / (2 * (C + 1))) * (C + 1) := mul_lt_mul_of_pos_right hτ_le (by linarith)
        _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
    have h3 : ‖u - u₀‖ < ε / 2 := lt_of_lt_of_le hu_lt (min_le_right _ _)
    exact lt_of_le_of_lt htri (by linarith)
  · -- Near τ₀ ≠ 0, alexanderRescale agrees with (τ, u) ↦ τ • h(τ⁻¹ • u)
    have hev : (fun p : ℝ × E => alexanderRescale h p.1 p.2) =ᶠ[𝓝 (τ₀, u₀)]
        (fun p : ℝ × E => p.1 • h (p.1⁻¹ • p.2)) := by
      have hopen : {p : ℝ × E | p.1 ≠ 0} ∈ 𝓝 (τ₀, u₀) :=
        (isOpen_ne.preimage continuous_fst).mem_nhds hτ0
      filter_upwards [hopen] with p hp
      simp [alexanderRescale, hp]
    rw [continuousAt_congr hev]
    have hc1 : ContinuousAt (fun p : ℝ × E => p.1) (τ₀, u₀) := continuous_fst.continuousAt
    have hc2 : ContinuousAt (fun p : ℝ × E => p.1⁻¹) (τ₀, u₀) := hc1.inv₀ hτ0
    have hc3 : ContinuousAt (fun p : ℝ × E => p.1⁻¹ • p.2) (τ₀, u₀) :=
      hc2.smul continuous_snd.continuousAt
    exact hc1.smul (h.continuous.continuousAt.comp hc3)

/-! ### 4. Lemma 4.2 (`sm:vertex`): Moving the vertex of the cone -/

/-- The vertex-shifted map `P^τ(w) = P(w + τ • v) - P(τ • v)`. -/
def vertexShift {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    (P : E → F) (v : E) (τ : ℝ) (w : E) : F :=
  P (w + τ • v) - P (τ • v)

/-- For any homeomorphism `P : E ≃ₜ F`, `vertexShift P v τ` is a homeomorphism `E ≃ₜ F`
fixing `0`, with `vertexShift P v 0 = P` (when `P 0 = 0`). -/
def vertexShiftHomeo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E ≃ₜ F) (v : E) (τ : ℝ) : E ≃ₜ F where
  toFun w := P (w + τ • v) - P (τ • v)
  invFun y := P.symm (y + P (τ • v)) - τ • v
  left_inv w := by simp
  right_inv y := by simp
  continuous_toFun := (P.continuous.comp (continuous_id.add continuous_const)).sub continuous_const
  continuous_invFun :=
    (P.symm.continuous.comp (continuous_id.add continuous_const)).sub continuous_const

theorem vertexShift_zero_apply {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    (P : E → F) (v : E) (τ : ℝ) : vertexShift P v τ 0 = 0 := by
  simp [vertexShift]

theorem vertexShift_at_zero {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    (P : E → F) (hP0 : P 0 = 0) (v : E) (w : E) : vertexShift P v 0 w = P w := by
  simp [vertexShift, hP0]

/-- Parametric joint continuity of `(b, τ, w) ↦ P_b(w + τ • V(b)) - P_b(τ • V(b))`. -/
theorem continuous_vertexShift_param {B E F : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : B → E → F} (hP : Continuous (fun p : B × E => P p.1 p.2))
    {V : B → E} (hV : Continuous V) :
    Continuous (fun t : (B × ℝ) × E => vertexShift (P t.1.1) (V t.1.1) t.1.2 t.2) := by
  have h1 : Continuous (fun t : (B × ℝ) × E => t.1.2 • V t.1.1) :=
    (continuous_snd.comp continuous_fst).smul (hV.comp (continuous_fst.comp continuous_fst))
  have h2 : Continuous (fun t : (B × ℝ) × E => P t.1.1 (t.2 + t.1.2 • V t.1.1)) :=
    hP.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.add h1))
  have h3 : Continuous (fun t : (B × ℝ) × E => P t.1.1 (t.1.2 • V t.1.1)) :=
    hP.comp ((continuous_fst.comp continuous_fst).prodMk h1)
  exact h2.sub h3

/-- The zoom / linearization isotopy `Q^r(w) = r⁻¹ • P^1(r • w)` for `r ≠ 0`, `Q^0(w) = L w`. -/
noncomputable def zoomMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (v : E) (L : E →L[ℝ] F) (r : ℝ) (w : E) : F :=
  if r = 0 then L w else r⁻¹ • vertexShift P v 1 (r • w)

/-- For every `r ≠ 0`, `zoomMap P v L r` is a homeomorphism `E ≃ₜ F` fixing `0`. -/
noncomputable def zoomHomeo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E ≃ₜ F) (v : E) (r : ℝ) (hr : r ≠ 0) : E ≃ₜ F where
  toFun w := r⁻¹ • (P (r • w + v) - P v)
  invFun y := r⁻¹ • (P.symm (r • y + P v) - v)
  left_inv w := by
    simp only [smul_inv_smul₀ hr, sub_add_cancel, Homeomorph.symm_apply_apply, add_sub_cancel_right]
    exact inv_smul_smul₀ hr w
  right_inv y := by
    simp only [smul_inv_smul₀ hr, sub_add_cancel, Homeomorph.apply_symm_apply, add_sub_cancel_right]
    exact inv_smul_smul₀ hr y
  continuous_toFun :=
    continuous_const.smul ((P.continuous.comp ((continuous_const.smul continuous_id).add continuous_const)).sub continuous_const)
  continuous_invFun :=
    continuous_const.smul ((P.symm.continuous.comp ((continuous_const.smul continuous_id).add continuous_const)).sub continuous_const)

theorem zoomMap_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (v : E) (L : E →L[ℝ] F) (r : ℝ) : zoomMap P v L r 0 = 0 := by
  by_cases hr : r = 0 <;> simp [zoomMap, hr, vertexShift]

theorem zoomMap_at_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (v : E) (L : E →L[ℝ] F) (w : E) :
    zoomMap P v L 1 w = vertexShift P v 1 w := by
  simp [zoomMap]

theorem zoomMap_at_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → F) (v : E) (L : E →L[ℝ] F) (w : E) :
    zoomMap P v L 0 w = L w := by
  simp [zoomMap]

/-- **Lemma 4.2 (`sm:vertex`) linearization limit:**
If `P` has Fréchet derivative `L` at `v`, then `Q^r(w) → L w` as `r → 0` for every `w`,
and uniformly on every bounded set `‖w‖ ≤ R`! -/
theorem tendsto_zoomMap_to_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : E → F} {v : E} {L : E →L[ℝ] F} (hP : HasFDerivAt P L v) (R : ℝ) (hR : 0 ≤ R) :
    ∀ ε > 0, ∃ δ > 0, ∀ r : ℝ, |r| < δ → ∀ w : E, ‖w‖ ≤ R →
      ‖zoomMap P v L r w - L w‖ ≤ ε := by
  intro ε hε
  have ho := hP.isLittleO
  have hbound := ho.bound (show 0 < ε / (R + 1) from div_pos hε (by linarith))
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨ρ, hρpos, hρ⟩ := hbound
  refine ⟨ρ / (R + 1), div_pos hρpos (by linarith), fun r hr w hw => ?_⟩
  by_cases hr0 : r = 0
  · simp [zoomMap, hr0, le_of_lt hε]
  · simp only [zoomMap, hr0, ↓reduceIte, vertexShift, one_smul]
    have hrew : r⁻¹ • (P (r • w + v) - P v) - L w =
        r⁻¹ • (P (v + r • w) - P v - L (r • w)) := by
      rw [add_comm (r • w) v, map_smul]
      rw [smul_sub r⁻¹ (P (v + r • w) - P v) (r • L w), inv_smul_smul₀ hr0]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv]
    have hdist : dist (v + r • w) v < ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |r| * ‖w‖ ≤ |r| * R := mul_le_mul_of_nonneg_left hw (abs_nonneg r)
        _ ≤ |r| * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg r)
        _ < (ρ / (R + 1)) * (R + 1) := mul_lt_mul_of_pos_right hr (by linarith)
        _ = ρ := by field_simp [show R + 1 ≠ 0 by linarith]
    have hstep := hρ hdist
    simp only [add_sub_cancel_left] at hstep
    rw [norm_smul, Real.norm_eq_abs] at hstep
    have hpos_r : 0 < |r| := abs_pos.mpr hr0
    calc |r|⁻¹ * ‖P (v + r • w) - P v - L (r • w)‖
        ≤ |r|⁻¹ * (ε / (R + 1) * (|r| * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (le_of_lt hpos_r))
      _ = (ε / (R + 1)) * ‖w‖ := by field_simp [ne_of_gt hpos_r]
      _ ≤ (ε / (R + 1)) * (R + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (div_pos hε (by linarith)))
      _ = ε := by field_simp [show R + 1 ≠ 0 by linarith]

end MarkedLengthsSmooth.Core.ConeVertex
