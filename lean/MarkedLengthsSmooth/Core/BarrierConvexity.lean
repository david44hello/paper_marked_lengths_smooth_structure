-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Unconditional Real-Analysis & Metric Core for Part 2 & Part 3

This module proves four unconditional real-analysis and metric lemmas used directly in
Paper 366-CS:
1. **`convexOn_of_lower_barrier`** (Proposition 10.1, `co:convex`):
   A continuous function `u : ℝ → ℝ` on `[a, b]` is convex if for every interior point `r₀`
   and every `ε > 0`, there is a `C²` lower barrier `q ≤ u` near `r₀` with `q(r₀) = u(r₀)`
   and `q''(r₀) ≥ -ε`.
2. **`cat0_midpoint_bound`** (Lemma 12.1, `co:midpoint`):
   In any metric space with CAT(0) midpoints, a set `K` of diameter `2k > 0` attaining
   `d(y, y') = 2k` has a point `m ∈ K` with `d(z, m) ≤ √3 · k` for all `z ∈ K`,
   together with a concrete Euclidean witness (`euclidean_cat0_midpoint`).
3. **`nonpos_of_deriv_nonneg_tendsto_zero`** & **`deriv_eq_zero_of_nonneg_zero`** (Theorem 8.2):
   Real-calculus deductions for Jacobi norm differences and curvature equality at cofocal time `k`.
4. **`strictMonoOn_of_deriv_zero_second_deriv_pos`** (Corollary 15.3):
   If `f'(0) = 0` and `f''(0) > 0`, then `f` is strictly increasing on `[0, ε')` for some `ε' > 0`.

Every theorem in this file is proved unconditionally from Lean's standard axioms.
-/

namespace MarkedLengthsSmooth.Core.BarrierConvexity

open Filter Topology Set

/-- If `φ` has a local maximum at `r₀`, `HasDerivAt φ (φ' r) r` near `r₀`, and
`HasDerivAt φ' φ'' r₀`, then `φ'' ≤ 0`. -/
theorem second_deriv_nonpos_of_isLocalMax {φ φ' : ℝ → ℝ} {r₀ φ'' : ℝ}
    (hmax : IsLocalMax φ r₀)
    (hd : ∀ᶠ r in 𝓝 r₀, HasDerivAt φ (φ' r) r)
    (hd2 : HasDerivAt φ' φ'' r₀) : φ'' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have h0 : φ' r₀ = 0 := hmax.hasDerivAt_eq_zero hd.self_of_nhds
  -- Since φ'(r₀) = 0 and (φ')'(r₀) = φ'' > 0, φ'(r) > 0 for r ∈ (r₀, r₀ + δ).
  have htend : Tendsto (fun r => (φ' r - φ' r₀) / (r - r₀)) (𝓝[≠] r₀) (𝓝 φ'') := by
    have h := hasDerivAt_iff_tendsto_slope.mp hd2
    have heq : slope φ' r₀ = fun r => (φ' r - φ' r₀) / (r - r₀) := by
      ext r; exact slope_def_field φ' r₀ r
    rwa [heq] at h
  have hpos_slope : ∀ᶠ r in 𝓝[≠] r₀, 0 < (φ' r - φ' r₀) / (r - r₀) :=
    htend.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hpos_slope
  have hall : ∀ᶠ r in 𝓝 r₀,
      (r ≠ r₀ → 0 < (φ' r - φ' r₀) / (r - r₀)) ∧
      HasDerivAt φ (φ' r) r ∧ φ r ≤ φ r₀ :=
    hpos_slope.and (hd.and hmax)
  obtain ⟨δ, hδpos, hball⟩ := Metric.eventually_nhds_iff.mp hall
  -- Apply Mean Value Theorem on [r₀, r₀ + δ/2]
  have hlt : r₀ < r₀ + δ / 2 := by linarith
  have hcont : ContinuousOn φ (Icc r₀ (r₀ + δ / 2)) := by
    intro r hr
    have hdist : dist r r₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    exact (hball hdist).2.1.continuousAt.continuousWithinAt
  have hdiff : ∀ r ∈ Ioo r₀ (r₀ + δ / 2), HasDerivAt φ (φ' r) r := by
    intro r hr
    have hdist : dist r r₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    exact (hball hdist).2.1
  obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont hdiff
  have hc_dist : dist c r₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hc.1, hc.2]
  have hc_ne : c ≠ r₀ := ne_of_gt hc.1
  have hc_slope_pos : 0 < (φ' c - φ' r₀) / (c - r₀) := (hball hc_dist).1 hc_ne
  rw [h0, sub_zero] at hc_slope_pos
  have hφ'c_pos : 0 < φ' c := by
    have hcr : 0 < c - r₀ := sub_pos.mpr hc.1
    exact (div_pos_iff_of_pos_right hcr).mp hc_slope_pos
  have hright_dist : dist (r₀ + δ / 2) r₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hle_max : φ (r₀ + δ / 2) ≤ φ r₀ := (hball hright_dist).2.2
  have hslope_nonpos : (φ (r₀ + δ / 2) - φ r₀) / (r₀ + δ / 2 - r₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_max) (by linarith)
  linarith

/-- **Proposition 10.1 (`co:convex`) 1D barrier convexity criterion:**
Let `u : ℝ → ℝ` be continuous on an interval `I`. Suppose that for every interior point
`r₀` of `I` and every `ε > 0`, there exist `q, q' : ℝ → ℝ` and `q'' : ℝ` such that
- `q ≤ u` on a neighborhood of `r₀`,
- `q r₀ = u r₀`,
- `HasDerivAt q (q' r) r` near `r₀`,
- `HasDerivAt q' q'' r₀`, and `q'' ≥ -ε`.
Then `u` is convex on `I`. -/
theorem convexOn_of_lower_barrier {I : Set ℝ} (hI : Convex ℝ I) {u : ℝ → ℝ}
    (hcont : ContinuousOn u I)
    (hbarrier : ∀ r₀ ∈ interior I, ∀ ε > 0,
      ∃ (q q' : ℝ → ℝ) (q'' : ℝ),
        (∀ᶠ r in 𝓝 r₀, q r ≤ u r) ∧
        q r₀ = u r₀ ∧
        (∀ᶠ r in 𝓝 r₀, HasDerivAt q (q' r) r) ∧
        HasDerivAt q' q'' r₀ ∧
        -ε ≤ q'') :
    ConvexOn ℝ I u := by
  refine ⟨hI, ?_⟩
  intro x hx y hy a b ha hb hab
  -- Degenerate cases: a = 0, b = 0, or x = y
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp
  by_cases hxy : x = y
  · subst hxy
    simp only [smul_eq_mul]
    calc u (a * x + b * x) = u ((a + b) * x) := by rw [← add_mul]
      _ = u x := by rw [hab, one_mul]
      _ = a * u x + b * u x := by rw [← add_mul, hab, one_mul]
      _ ≤ a * u x + b * u x := le_rfl
  -- WLOG assume x₁ < x₂ with {x₁, x₂} = {x, y}
  suffices hpair : ∀ x₁ x₂ : ℝ, x₁ ∈ I → x₂ ∈ I → x₁ < x₂ →
      ∀ t : ℝ, 0 < t → t < 1 →
      u ((1 - t) * x₁ + t * x₂) ≤ (1 - t) * u x₁ + t * u x₂ by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hb_lt : b < 1 := by
        have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        linarith
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      simpa [smul_eq_mul] using hpair x y hx hy hlt b hb_pos hb_lt
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have ha_lt : a < 1 := by
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        linarith
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      have := hpair y x hy hx hgt a ha_pos ha_lt
      simpa [smul_eq_mul, add_comm] using this
  -- Proof by contradiction using the quadratic tilt h(r) = u(r) - a_lin(r) + η (r - x₁)(r - x₂)
  intro x₁ x₂ hx₁ hx₂ hlt t ht0 ht1
  by_contra hgt
  push Not at hgt
  let r_star := (1 - t) * x₁ + t * x₂
  let slope := (u x₂ - u x₁) / (x₂ - x₁)
  let a_lin : ℝ → ℝ := fun r => u x₁ + slope * (r - x₁)
  have ha_x₁ : a_lin x₁ = u x₁ := by simp [a_lin]
  have ha_x₂ : a_lin x₂ = u x₂ := by
    simp only [a_lin, slope]
    have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    field_simp [hne]
    ring
  have ha_star : a_lin r_star = (1 - t) * u x₁ + t * u x₂ := by
    simp only [a_lin, slope, r_star]
    have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    field_simp [hne]
    ring
  have hgap : 0 < u r_star - a_lin r_star := by linarith
  have hr_gt : x₁ < r_star := by simp only [r_star]; nlinarith
  have hr_lt : r_star < x₂ := by simp only [r_star]; nlinarith
  have hprod_neg : (r_star - x₁) * (r_star - x₂) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hr_gt) (sub_neg.mpr hr_lt)
  -- Pick η > 0 small enough so h(r_star) > 0
  let η : ℝ := (u r_star - a_lin r_star) / (2 * ((r_star - x₁) * (x₂ - r_star)))
  have hden_pos : 0 < 2 * ((r_star - x₁) * (x₂ - r_star)) := by
    have : 0 < (r_star - x₁) * (x₂ - r_star) :=
      mul_pos (sub_pos.mpr hr_gt) (sub_pos.mpr hr_lt)
    linarith
  have hη_pos : 0 < η := div_pos hgap hden_pos
  let hfun : ℝ → ℝ := fun r => u r - a_lin r + η * ((r - x₁) * (r - x₂))
  have hh_x₁ : hfun x₁ = 0 := by simp [hfun, ha_x₁]
  have hh_x₂ : hfun x₂ = 0 := by simp [hfun, ha_x₂]
  have hh_star : 0 < hfun r_star := by
    have hcalc : η * ((r_star - x₁) * (r_star - x₂)) = -(u r_star - a_lin r_star) / 2 := by
      simp only [η]
      have hne : (r_star - x₁) * (x₂ - r_star) ≠ 0 := by
        have := mul_pos (sub_pos.mpr hr_gt) (sub_pos.mpr hr_lt)
        linarith
      have heq : (r_star - x₁) * (r_star - x₂) = -((r_star - x₁) * (x₂ - r_star)) := by ring
      rw [heq]
      field_simp [hne]
    simp only [hfun]
    linarith
  -- Compactness gives a global maximum of hfun on [x₁, x₂]
  have hIcc_sub : Icc x₁ x₂ ⊆ I := hI.ordConnected.out hx₁ hx₂
  have hh_cont : ContinuousOn hfun (Icc x₁ x₂) := by
    refine ((hcont.mono hIcc_sub).sub ?_).add ?_
    · exact (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    · exact (continuous_const.mul ((continuous_id.sub continuous_const).mul
        (continuous_id.sub continuous_const))).continuousOn
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x₁, left_mem_Icc.mpr (le_of_lt hlt)⟩ hh_cont
  have hr₀_pos : 0 < hfun r₀ := lt_of_lt_of_le hh_star
    (hr₀_max ⟨le_of_lt hr_gt, le_of_lt hr_lt⟩)
  have hr₀_gt : x₁ < r₀ := by
    rcases eq_or_lt_of_le hr₀_mem.1 with rfl | h
    · linarith [hh_x₁]
    · exact h
  have hr₀_lt : r₀ < x₂ := by
    rcases eq_or_lt_of_le hr₀_mem.2 with rfl | h
    · linarith [hh_x₂]
    · exact h
  have hr₀_int : r₀ ∈ interior I := by
    have hsub : Ioo x₁ x₂ ⊆ I := Ioo_subset_Icc_self.trans hIcc_sub
    exact interior_mono hsub (by rw [isOpen_Ioo.interior_eq]; exact ⟨hr₀_gt, hr₀_lt⟩)
  -- Get a C² lower barrier q ≤ u near r₀ with q''(r₀) ≥ -η
  obtain ⟨q, q', q'', hq_le, hq_eq, hqd, hqd2, hq''⟩ := hbarrier r₀ hr₀_int η hη_pos
  let φ : ℝ → ℝ := fun r => q r - a_lin r + η * ((r - x₁) * (r - x₂))
  let φ' : ℝ → ℝ := fun r => q' r - slope + η * (2 * r - (x₁ + x₂))
  have hφ_max : IsLocalMax φ r₀ := by
    have hIoo_nhds : Ioo x₁ x₂ ∈ 𝓝 r₀ := Ioo_mem_nhds hr₀_gt hr₀_lt
    filter_upwards [hq_le, hIoo_nhds] with r hr_le hr_ioo
    have h1 : φ r ≤ hfun r := by simp only [φ, hfun]; linarith
    have h2 : hfun r ≤ hfun r₀ := hr₀_max (Ioo_subset_Icc_self hr_ioo)
    have h3 : hfun r₀ = φ r₀ := by simp [φ, hfun, hq_eq]
    linarith
  have hφd : ∀ᶠ r in 𝓝 r₀, HasDerivAt φ (φ' r) r := by
    filter_upwards [hqd] with r hr
    have ha_d : HasDerivAt a_lin slope r := by
      have h1 : HasDerivAt (fun r => r - x₁) 1 r := (hasDerivAt_id r).sub_const x₁
      have h2 := h1.const_mul slope
      simpa [a_lin] using h2.const_add (u x₁)
    have hq2_d : HasDerivAt (fun r => η * ((r - x₁) * (r - x₂))) (η * (2 * r - (x₁ + x₂))) r := by
      have h1 : HasDerivAt (fun x : ℝ => x - x₁) 1 r := (hasDerivAt_id r).sub_const x₁
      have h2 : HasDerivAt (fun x : ℝ => x - x₂) 1 r := (hasDerivAt_id r).sub_const x₂
      have h3 : HasDerivAt (fun x : ℝ => (x - x₁) * (x - x₂)) (1 * (r - x₂) + (r - x₁) * 1) r := h1.mul h2
      have h4 := h3.const_mul η
      convert h4 using 1
      ring
    exact (hr.sub ha_d).add hq2_d
  have hφd2 : HasDerivAt φ' (q'' + 2 * η) r₀ := by
    have h1 : HasDerivAt (fun r => q' r - slope) q'' r₀ := hqd2.sub_const slope
    have h2 : HasDerivAt (fun r => η * (2 * r - (x₁ + x₂))) (2 * η) r₀ := by
      have ha : HasDerivAt (fun r => 2 * r - (x₁ + x₂)) 2 r₀ := by
        simpa using ((hasDerivAt_id r₀).const_mul 2).sub_const (x₁ + x₂)
      simpa [mul_comm] using ha.const_mul η
    exact h1.add h2
  have hle0 : q'' + 2 * η ≤ 0 := second_deriv_nonpos_of_isLocalMax hφ_max hφd hφd2
  linarith

/-- **Lemma 12.1 (`co:midpoint`, Paper 366-CS):**
In a Hadamard / CAT(0) space, if `K` has diameter `≤ 2k` (`k > 0`), `y, y' ∈ K` satisfy
`d(y, y') = 2k`, and `m ∈ K` satisfies the CAT(0) midpoint inequality
`d(z, m)² ≤ (1/2) d(z, y)² + (1/2) d(z, y')² - k²` for all `z ∈ K`, then
`d(z, m) ≤ √3 · k` for all `z ∈ K`. -/
theorem cat0_midpoint_bound {Y : Type*} [PseudoMetricSpace Y] {K : Set Y} {k : ℝ}
    (hk : 0 < k) {y y' m : Y} (hy : y ∈ K) (hy' : y' ∈ K)
    (hdiam : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist z₁ z₂ ≤ 2 * k)
    (hcat0 : ∀ z ∈ K, dist z m ^ 2 ≤ (1 / 2) * dist z y ^ 2 + (1 / 2) * dist z y' ^ 2 - k ^ 2) :
    ∀ z ∈ K, dist z m ≤ Real.sqrt 3 * k := by
  intro z hz
  have h1 : dist z y ≤ 2 * k := hdiam z hz y hy
  have h2 : dist z y' ≤ 2 * k := hdiam z hz y' hy'
  have hsq1 : dist z y ^ 2 ≤ (2 * k) ^ 2 := by nlinarith [dist_nonneg (x := z) (y := y)]
  have hsq2 : dist z y' ^ 2 ≤ (2 * k) ^ 2 := by nlinarith [dist_nonneg (x := z) (y := y')]
  have hsq : dist z m ^ 2 ≤ (Real.sqrt 3 * k) ^ 2 := by
    have h3 : (Real.sqrt 3 * k) ^ 2 = 3 * k ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [h3]
    linarith [hcat0 z hz]
  have hrhs_nn : 0 ≤ Real.sqrt 3 * k := mul_nonneg (Real.sqrt_nonneg 3) (le_of_lt hk)
  nlinarith [dist_nonneg (x := z) (y := m)]

/-- Concrete non-vacuous witness for Lemma 12.1: Euclidean space `ℝ^n` satisfies the
exact CAT(0) midpoint inequality for `m = (1/2) • (y + y')`. -/
theorem euclidean_cat0_midpoint {n : ℕ} (y y' z : EuclideanSpace ℝ (Fin n)) {k : ℝ}
    (hdist : dist y y' = 2 * k) :
    dist z ((1 / 2 : ℝ) • (y + y')) ^ 2 ≤
      (1 / 2) * dist z y ^ 2 + (1 / 2) * dist z y' ^ 2 - k ^ 2 := by
  rw [dist_eq_norm] at hdist
  simp only [dist_eq_norm]
  have hpar := parallelogram_law_with_norm ℝ (z - y) (z - y')
  have hsum : (z - y) + (z - y') = (2 : ℝ) • (z - (1 / 2 : ℝ) • (y + y')) := by
    rw [smul_sub, smul_smul]; norm_num; module
  have hdiff : (z - y) - (z - y') = -(y - y') := by module
  rw [hsum, hdiff, norm_neg, norm_smul, Real.norm_ofNat] at hpar
  have h1 : ‖y - y'‖ = 2 * k := hdist
  have h2 : (2 * ‖z - (1 / 2 : ℝ) • (y + y')‖) ^ 2 = 4 * ‖z - (1 / 2 : ℝ) • (y + y')‖ ^ 2 := by ring
  rw [h2, h1] at hpar
  nlinarith

/-- Helper for Theorem 8.2: a nondecreasing function tending to `0` at `+∞` is `≤ 0`. -/
theorem nonpos_of_monotone_tendsto_zero {f : ℝ → ℝ} (hmono : Monotone f)
    (htend : Tendsto f atTop (𝓝 0)) (s : ℝ) : f s ≤ 0 := by
  by_contra h
  push Not at h
  have hev : ∀ᶠ t in atTop, f t < f s := htend.eventually (gt_mem_nhds h)
  obtain ⟨t, ht1, ht2⟩ := (eventually_ge_atTop s).and hev |>.exists
  exact not_lt_of_ge (hmono ht1) ht2

/-- Helper for Theorem 8.2: a nonnegative function vanishing at `0` has zero derivative at `0`. -/
theorem deriv_eq_zero_of_nonneg_zero {g : ℝ → ℝ} {g' : ℝ}
    (hnn : ∀ s, 0 ≤ g s) (h0 : g 0 = 0) (hd : HasDerivAt g g' 0) : g' = 0 := by
  have hmin : IsLocalMin g 0 := Filter.Eventually.of_forall fun s => by rw [h0]; exact hnn s
  exact hmin.hasDerivAt_eq_zero hd

/-- **Corollary 15.3 calculus core:** If `f` is differentiable near `0` with `f'(0) = 0`
and `f''(0) > 0`, then there exists `ε' > 0` such that `f` is strictly increasing on `[0, ε')`. -/
theorem strictMonoOn_of_deriv_zero_second_deriv_pos {f f' : ℝ → ℝ} {f'' : ℝ}
    (hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s)
    (hf'0 : f' 0 = 0)
    (hd2 : HasDerivAt f' f'' 0)
    (hf''pos : 0 < f'') :
    ∃ ε' > 0, StrictMonoOn f (Ico 0 ε') := by
  have htend : Tendsto (fun s => (f' s - f' 0) / (s - 0)) (𝓝[≠] 0) (𝓝 f'') := by
    have h := hasDerivAt_iff_tendsto_slope.mp hd2
    have heq : slope f' 0 = fun s => (f' s - f' 0) / (s - 0) := by
      ext s; exact slope_def_field f' 0 s
    rwa [heq] at h
  have hpos_slope : ∀ᶠ s in 𝓝[≠] 0, 0 < (f' s - f' 0) / (s - 0) :=
    htend.eventually (Ioi_mem_nhds hf''pos)
  rw [eventually_nhdsWithin_iff] at hpos_slope
  obtain ⟨ε', hε'pos, hball⟩ := Metric.eventually_nhds_iff.mp (hpos_slope.and hd)
  refine ⟨ε', hε'pos, ?_⟩
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 ε') ?_ ?_
  · intro s hs
    have hdist : dist s 0 < ε' := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2
    exact (hball hdist).2.continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ico] at hs
    have hdist : dist s 0 < ε' := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt hs.1)]
      exact hs.2
    have hderiv := (hball hdist).2
    rw [hderiv.deriv]
    have hsl := (hball hdist).1 (ne_of_gt hs.1)
    rw [hf'0, sub_zero, sub_zero] at hsl
    exact (div_pos_iff_of_pos_right hs.1).mp hsl

end MarkedLengthsSmooth.Core.BarrierConvexity
