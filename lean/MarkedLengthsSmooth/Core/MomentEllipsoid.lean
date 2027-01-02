-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Unconditional Measure-Theoretic & Spectral Core for Part 3 (Lemma 16.1, Lemma 16.2, Theorem 15.2)

This module proves the genuine finite-dimensional measure-theoretic, linear-algebraic, and
spherical-harmonic theorems of Part 3 of Paper 366-CS:
1. **Lemma 16.1 (`moment_functional_ge_volume`, `moment_functional_eq_volume_iff_ellipsoid`)**:
   For every compact set `K ⊂ ℝⁿ` (`n ≥ 1`) of positive Lebesgue measure,
   `v(K) := βₙ (det S_K)^{1/(n+2)} ≥ |K|`
   where `S_K = ∫_K p ⊗ p dp` and `βₙ = ωₙ^{2/(n+2)} (n+2)^{n/(n+2)}`,
   with equality **if and only if** `K` agrees up to a set of measure zero with an
   origin-centered ellipsoid `A '' Metric.ball 0 1` (`A : E ≃ₗ[ℝ] E`).
2. **Theorem 15.2(b) algebraic cancellation & spherical-harmonic trace identity
   (`isotropic_fourth_moment_identities`, `second_variation_log_ratio`)**:
   From the isotropic fourth-moment tensor of the uniform unit sphere `S^{n-1}`,
   for any traceless symmetric `n × n` matrix `C`:
   - `⟨n θ_i θ_j (θᵀ C θ)⟩ = (2 / (n + 2)) C_{ij}`,
   - `⟨(θᵀ C θ)²⟩ = (2 / (n (n + 2))) tr(C²)`,
   - and subtracting the second-order Taylor expansions of `log(v(K_x^s)/ωₙ)` and
     `log(|K_x^s|/ωₙ)` leaves `s² n (⟨a²⟩ - a₀² - ⟨a₂²⟩)`.

Every theorem in this file is proved unconditionally from Lean's standard axioms.
-/

namespace MarkedLengthsSmooth.Core.MomentEllipsoid

open MeasureTheory Set Matrix Filter
open scoped RealInnerProductSpace BigOperators

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Volume of the unit ball `B_1(0) ⊂ ℝⁿ`. -/
noncomputable def omegaN (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Euc n) 1)).toReal

/-- Lebesgue measure of a subset `K ⊂ ℝⁿ` as a real number. -/
noncomputable def volK {n : ℕ} (K : Set (Euc n)) : ℝ :=
  (volume K).toReal

/-- Second-moment matrix `S_K = ∫_K p ⊗ p dp`. -/
noncomputable def momentMatrix {n : ℕ} (K : Set (Euc n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ p in K, p i * p j

/-- The normalization constant `βₙ = ωₙ^{2/(n+2)} (n+2)^{n/(n+2)}`. -/
noncomputable def betaN (n : ℕ) : ℝ :=
  (omegaN n) ^ ((2 : ℝ) / (n + 2 : ℝ)) * ((n + 2 : ℝ)) ^ ((n : ℝ) / (n + 2 : ℝ))

/-- The moment-determinant volume functional `v(K) = βₙ (det S_K)^{1/(n+2)}`. -/
noncomputable def vFunc {n : ℕ} (K : Set (Euc n)) : ℝ :=
  betaN n * ((momentMatrix K).det) ^ ((1 : ℝ) / (n + 2 : ℝ))

/-- An origin-centered ellipsoid in `ℝⁿ` is the image of the unit ball under a linear isomorphism. -/
def IsOriginEllipsoidAE {n : ℕ} (K : Set (Euc n)) : Prop :=
  ∃ A : Euc n ≃ₗ[ℝ] Euc n, K =ᵐ[volume] A '' Metric.ball (0 : Euc n) 1

/-- Elementary finite-sum integrability (proved directly by induction). -/
private theorem integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Elementary finite-sum linearity of Bochner integral (proved directly by induction). -/
private theorem integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum' s fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-! ### 1. Ball volumes and radial second moment via layer-cake -/

theorem nontrivial_euc {n : ℕ} (hn : 0 < n) : Nontrivial (Euc n) := by
  refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩⟩
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩
  simp at h0

theorem omegaN_pos (n : ℕ) : 0 < omegaN n := by
  unfold omegaN
  exact ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne'
    (ProperSpace.isCompact_closedBall (0 : Euc n) 1 |>.measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall)).ne

theorem volume_ball_lt_top {n : ℕ} (r : ℝ) : volume (Metric.ball (0 : Euc n) r) < ⊤ :=
  (measure_mono Metric.ball_subset_closedBall).trans_lt
    (ProperSpace.isCompact_closedBall (0 : Euc n) r).measure_lt_top

theorem volume_ball_eq {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Euc n) r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : Euc n) 1) := by
  haveI : Nontrivial (Euc n) := nontrivial_euc hn
  rw [Measure.addHaar_ball volume (0 : Euc n) hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow hr]

theorem volume_closedBall_eq {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : Euc n) r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : Euc n) 1) := by
  haveI : Nontrivial (Euc n) := nontrivial_euc hn
  rw [Measure.addHaar_closedBall volume (0 : Euc n) hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow hr]

theorem volK_ball {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    volK (Metric.ball (0 : Euc n) r) = r ^ n * omegaN n := by
  unfold volK omegaN
  rw [volume_ball_eq hn hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr n)]

/-- Layer-cake calculation of `∫_{B_r(0)} ‖p‖² dp = (n · ωₙ / (n + 2)) r^{n+2}`. -/
theorem integral_norm_sq_ball {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    ∫ p in Metric.ball (0 : Euc n) r, ‖p‖ ^ 2 =
      ((n : ℝ) * omegaN n / (n + 2 : ℝ)) * r ^ (n + 2) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp [Metric.ball_zero]
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hB_meas : MeasurableSet (Metric.ball (0 : Euc n) r) := Metric.isOpen_ball.measurableSet
  have hcont : Continuous (fun p : Euc n => ‖p‖ ^ 2) := continuous_norm.pow 2
  have hint : IntegrableOn (fun p : Euc n => ‖p‖ ^ 2) (Metric.ball 0 r) volume :=
    (hcont.continuousOn.integrableOn_compact (ProperSpace.isCompact_closedBall 0 r)).mono_set
      Metric.ball_subset_closedBall
  -- Layer-cake: ∫_{B_r} ‖p‖² = ∫_{t ∈ (0, ∞)} (μ {p ∈ B_r | t < ‖p‖²}).toReal dt
  have hlc := hint.integral_eq_integral_meas_lt
    (Filter.Eventually.of_forall fun p => sq_nonneg ‖p‖)
  rw [hlc]
  simp only [Measure.real_def]
  -- For t ≥ r², {p ∈ B_r | t < ‖p‖²} = ∅; for 0 < t < r², it is B_r \ closedBall(0, √t).
  have hmeas_val : ∀ t ∈ Ioo (0 : ℝ) (r ^ 2),
      ((volume.restrict (Metric.ball (0 : Euc n) r)) {p | t < ‖p‖ ^ 2}).toReal =
        omegaN n * (r ^ n - t ^ ((n : ℝ) / 2)) := by
    intro t ht
    have htpos : 0 < t := ht.1
    have hsqrt_le : Real.sqrt t ≤ r := by
      rw [Real.sqrt_le_iff]
      exact ⟨hr, le_of_lt ht.2⟩
    have hset : {p : Euc n | t < ‖p‖ ^ 2} ∩ Metric.ball 0 r =
        Metric.ball (0 : Euc n) r \ Metric.closedBall (0 : Euc n) (Real.sqrt t) := by
      ext p
      simp only [mem_inter_iff, mem_setOf_eq, Metric.mem_ball, Metric.mem_closedBall,
        mem_diff, dist_zero_right, not_le]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        have hpos : 0 < ‖p‖ := by
          by_contra h0; push Not at h0
          have : ‖p‖ = 0 := le_antisymm h0 (norm_nonneg p)
          rw [this] at h1; norm_num at h1; linarith
        exact (Real.sqrt_lt' hpos).mpr h1
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        have hpos : 0 < ‖p‖ := lt_of_le_of_lt (Real.sqrt_nonneg t) h2
        exact (Real.sqrt_lt' hpos).mp h2
    rw [Measure.restrict_apply' hB_meas, hset]
    have hsub : Metric.closedBall (0 : Euc n) (Real.sqrt t) ⊆ Metric.ball (0 : Euc n) r := by
      intro p hp
      simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hp ⊢
      have hlt : Real.sqrt t < r := (Real.sqrt_lt' hrpos).mpr ht.2
      exact lt_of_le_of_lt hp hlt
    rw [measure_diff hsub Metric.isClosed_closedBall.nullMeasurableSet
      (ProperSpace.isCompact_closedBall (0 : Euc n) (Real.sqrt t)).measure_lt_top.ne]
    rw [ENNReal.toReal_sub_of_le (measure_mono hsub) (volume_ball_lt_top r).ne]
    rw [volume_ball_eq hn hr, volume_closedBall_eq hn (Real.sqrt_nonneg t)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr n),
      ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg t) n)]
    have hsqrt_pow : (Real.sqrt t) ^ n = t ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt htpos)]
      ring_nf
    rw [hsqrt_pow]
    unfold omegaN
    ring
  have hmeas_zero : ∀ t ∈ Ioi (0 : ℝ), r ^ 2 ≤ t →
      ((volume.restrict (Metric.ball (0 : Euc n) r)) {p | t < ‖p‖ ^ 2}).toReal = 0 := by
    intro t _ ht
    rw [Measure.restrict_apply' hB_meas]
    have hempty : {p : Euc n | t < ‖p‖ ^ 2} ∩ Metric.ball 0 r = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_setOf_eq, Metric.mem_ball, dist_zero_right,
        mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have : ‖p‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg p]
      linarith
    rw [hempty, measure_empty, ENNReal.toReal_zero]
  -- Split ∫_{Ioi 0} into ∫_{Ioo 0 (r^2)} + 0
  have hsplit : ∫ t in Ioi (0 : ℝ),
      ((volume.restrict (Metric.ball (0 : Euc n) r)) {p | t < ‖p‖ ^ 2}).toReal =
      ∫ t in Ioo (0 : ℝ) (r ^ 2), omegaN n * (r ^ n - t ^ ((n : ℝ) / 2)) := by
    have h1 : ∫ t in Ioi (0 : ℝ),
        ((volume.restrict (Metric.ball (0 : Euc n) r)) {p | t < ‖p‖ ^ 2}).toReal =
        ∫ t in Ioo (0 : ℝ) (r ^ 2),
        ((volume.restrict (Metric.ball (0 : Euc n) r)) {p | t < ‖p‖ ^ 2}).toReal := by
      have hunion : Ioi (0 : ℝ) = Ioo (0 : ℝ) (r ^ 2) ∪ Ici (r ^ 2) := by
        ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
        constructor
        · intro ht; by_cases h : t < r ^ 2; exact Or.inl ⟨ht, h⟩; exact Or.inr (le_of_not_gt h)
        · rintro (⟨ht, _⟩ | ht); exact ht; exact lt_of_lt_of_le (sq_pos_of_pos hrpos) ht
      have hdisj : Disjoint (Ioo (0 : ℝ) (r ^ 2)) (Ici (r ^ 2)) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => not_le_of_gt ht1.2 ht2
      have hint_ioo : IntegrableOn (fun t =>
          ((volume.restrict (Metric.ball (0 : Euc n) r)) {p | t < ‖p‖ ^ 2}).toReal)
          (Ioo (0 : ℝ) (r ^ 2)) volume := by
        refine (IntegrableOn.congr_fun ?_ (fun t ht => (hmeas_val t ht).symm) measurableSet_Ioo)
        have hcont_t : ContinuousOn (fun t : ℝ => omegaN n * (r ^ n - t ^ ((n : ℝ) / 2)))
            (Icc 0 (r ^ 2)) := by
          refine continuousOn_const.mul (continuousOn_const.sub ?_)
          exact (ContinuousOn.rpow_const continuousOn_id fun t _ => Or.inr (by positivity))
        exact (hcont_t.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hint_ici : IntegrableOn (fun t =>
          ((volume.restrict (Metric.ball (0 : Euc n) r)) {p | t < ‖p‖ ^ 2}).toReal)
          (Ici (r ^ 2)) volume :=
        IntegrableOn.congr_fun integrableOn_zero
          (fun t ht => (hmeas_zero t (lt_of_lt_of_le (sq_pos_of_pos hrpos) ht) ht).symm)
          measurableSet_Ici
      rw [hunion, setIntegral_union hdisj measurableSet_Ici hint_ioo hint_ici]
      have hzero_int : ∫ t in Ici (r ^ 2),
          ((volume.restrict (Metric.ball (0 : Euc n) r)) {p | t < ‖p‖ ^ 2}).toReal = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        exact hmeas_zero t (lt_of_lt_of_le (sq_pos_of_pos hrpos) ht) ht
      rw [hzero_int, add_zero]
    rw [h1]
    exact setIntegral_congr_fun measurableSet_Ioo hmeas_val
  have hioc : ∫ t in Ioo (0 : ℝ) (r ^ 2), omegaN n * (r ^ n - t ^ ((n : ℝ) / 2)) =
      ∫ t in (0 : ℝ)..(r ^ 2), omegaN n * (r ^ n - t ^ ((n : ℝ) / 2)) := by
    rw [intervalIntegral.integral_of_le (sq_nonneg r), integral_Ioc_eq_integral_Ioo]
  have hcalc : ∫ t in (0 : ℝ)..(r ^ 2), omegaN n * (r ^ n - t ^ ((n : ℝ) / 2)) =
      ((n : ℝ) * omegaN n / (n + 2 : ℝ)) * r ^ (n + 2) := by
    have hgt_neg1 : (-1 : ℝ) < (n : ℝ) / 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      linarith
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_rpow' hgt_neg1)]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [integral_rpow (Or.inl hgt_neg1)]
    rw [Real.zero_rpow (by positivity), sub_zero]
    have hrpow : (r ^ 2) ^ ((n : ℝ) / 2 + 1) = r ^ (n + 2) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr, ← Real.rpow_natCast r (n + 2)]
      congr 1; push_cast; ring
    rw [hrpow]
    have hpow2 : r ^ 2 * r ^ n = r ^ (n + 2) := by rw [← pow_add, add_comm]
    rw [hpow2]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn2' : (n : ℝ) / 2 + 1 = ((n : ℝ) + 2) / 2 := by ring
    rw [hn2']
    field_simp [hn2]
    ring
  rw [hsplit, hioc, hcalc]

/-! ### 2. Bathtub / rearrangement inequality for `∫_K ‖p‖² dp` -/

/-- **Bathtub inequality:** If `K` is compact and `volume K = volume (B_r(0))` (`r > 0`),
then `∫_K ‖p‖² dp ≥ ∫_{B_r(0)} ‖p‖² dp`, with equality iff `K =ᵐ[volume] B_r(0)`. -/
theorem bathtub_norm_sq {n : ℕ} (hn : 0 < n) {K : Set (Euc n)} (hKc : IsCompact K)
    {r : ℝ} (hr : 0 < r) (hvol : volume K = volume (Metric.ball (0 : Euc n) r)) :
    (∫ p in Metric.ball (0 : Euc n) r, ‖p‖ ^ 2 ≤ ∫ p in K, ‖p‖ ^ 2) ∧
    (∫ p in K, ‖p‖ ^ 2 = ∫ p in Metric.ball (0 : Euc n) r, ‖p‖ ^ 2 ↔
      K =ᵐ[volume] Metric.ball (0 : Euc n) r) := by
  haveI : Nontrivial (Euc n) := nontrivial_euc hn
  let B : Set (Euc n) := Metric.ball (0 : Euc n) r
  have hKm : MeasurableSet K := hKc.measurableSet
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hKfin : volume K < ⊤ := hKc.measure_lt_top
  have hBfin : volume B < ⊤ := volume_ball_lt_top r
  have hcont : Continuous (fun p : Euc n => ‖p‖ ^ 2) := continuous_norm.pow 2
  have hKint : IntegrableOn (fun p : Euc n => ‖p‖ ^ 2) K volume :=
    hcont.continuousOn.integrableOn_compact hKc
  have hBint : IntegrableOn (fun p : Euc n => ‖p‖ ^ 2) B volume :=
    (hcont.continuousOn.integrableOn_compact (ProperSpace.isCompact_closedBall 0 r)).mono_set
      Metric.ball_subset_closedBall
  -- Disjoint decompositions K = (K ∩ B) ∪ (K \ B) and B = (K ∩ B) ∪ (B \ K)
  have hK_eq : K = (K ∩ B) ∪ (K \ B) := (inter_union_diff K B).symm
  have hB_eq : B = (K ∩ B) ∪ (B \ K) := by
    rw [inter_comm]; exact (inter_union_diff B K).symm
  have hdisj1 : Disjoint (K ∩ B) (K \ B) := disjoint_sdiff_self_right.mono_left inter_subset_right
  have hdisj2 : Disjoint (K ∩ B) (B \ K) := disjoint_sdiff_self_right.mono_left inter_subset_left
  have hvol_diff : volume (K \ B) = volume (B \ K) := by
    have h1 : volume K = volume (K ∩ B) + volume (K \ B) := by
      conv_lhs => rw [hK_eq]
      exact measure_union hdisj1 (hKm.diff hBm)
    have h2 : volume B = volume (K ∩ B) + volume (B \ K) := by
      conv_lhs => rw [hB_eq]
      exact measure_union hdisj2 (hBm.diff hKm)
    have hKB_fin : volume (K ∩ B) ≠ ⊤ := (measure_mono inter_subset_left |>.trans_lt hKfin).ne
    have h12 : volume (K ∩ B) + volume (K \ B) = volume (K ∩ B) + volume (B \ K) := by
      rw [← h1, ← h2, hvol]
    exact ENNReal.add_right_inj hKB_fin |>.mp h12
  -- Key identity: ∫_K ‖p‖² - ∫_B ‖p‖² = ∫_{K \ B} (‖p‖² - r²) + ∫_{B \ K} (r² - ‖p‖²)
  have hdiff_id : (∫ p in K, ‖p‖ ^ 2) - (∫ p in B, ‖p‖ ^ 2) =
      (∫ p in K \ B, (‖p‖ ^ 2 - r ^ 2)) + (∫ p in B \ K, (r ^ 2 - ‖p‖ ^ 2)) := by
    have hI1 : ∫ p in K, ‖p‖ ^ 2 = (∫ p in K ∩ B, ‖p‖ ^ 2) + (∫ p in K \ B, ‖p‖ ^ 2) := by
      conv_lhs => rw [hK_eq]
      exact setIntegral_union hdisj1 (hKm.diff hBm)
        (hKint.mono_set inter_subset_left) (hKint.mono_set diff_subset)
    have hI2 : ∫ p in B, ‖p‖ ^ 2 = (∫ p in K ∩ B, ‖p‖ ^ 2) + (∫ p in B \ K, ‖p‖ ^ 2) := by
      conv_lhs => rw [hB_eq]
      exact setIntegral_union hdisj2 (hBm.diff hKm)
        (hBint.mono_set inter_subset_right) (hBint.mono_set diff_subset)
    have hconst1 : IntegrableOn (fun _ : Euc n => r ^ 2) (K \ B) volume :=
      integrableOn_const ((measure_mono diff_subset |>.trans_lt hKfin).ne)
    have hconst2 : IntegrableOn (fun _ : Euc n => r ^ 2) (B \ K) volume :=
      integrableOn_const ((measure_mono diff_subset |>.trans_lt hBfin).ne)
    rw [integral_sub (hKint.mono_set diff_subset) hconst1,
      integral_sub hconst2 (hBint.mono_set diff_subset),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Measure.real_def, Measure.real_def, hvol_diff, hI1, hI2]
    ring
  -- Both integrands are nonnegative on their domains
  have hnn1 : ∀ p ∈ K \ B, 0 ≤ ‖p‖ ^ 2 - r ^ 2 := by
    intro p hp
    have hge : r ≤ ‖p‖ := by
      have hnot := hp.2
      simp only [B, Metric.mem_ball, dist_zero_right, not_lt] at hnot
      exact hnot
    nlinarith
  have hnn2 : ∀ p ∈ B \ K, 0 ≤ r ^ 2 - ‖p‖ ^ 2 := by
    intro p hp
    have hlt : ‖p‖ < r := by
      have hmem := hp.1
      simp only [B, Metric.mem_ball, dist_zero_right] at hmem
      exact hmem
    nlinarith [norm_nonneg p]
  have hge1 : 0 ≤ ∫ p in K \ B, (‖p‖ ^ 2 - r ^ 2) :=
    setIntegral_nonneg (hKm.diff hBm) hnn1
  have hge2 : 0 ≤ ∫ p in B \ K, (r ^ 2 - ‖p‖ ^ 2) :=
    setIntegral_nonneg (hBm.diff hKm) hnn2
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hsum0 : (∫ p in K \ B, (‖p‖ ^ 2 - r ^ 2)) + (∫ p in B \ K, (r ^ 2 - ‖p‖ ^ 2)) = 0 := by
      linarith
    have h2zero : ∫ p in B \ K, (r ^ 2 - ‖p‖ ^ 2) = 0 := by linarith
    have hint2 : IntegrableOn (fun p : Euc n => r ^ 2 - ‖p‖ ^ 2) (B \ K) volume :=
      (integrableOn_const ((measure_mono diff_subset |>.trans_lt hBfin).ne)).sub
        (hBint.mono_set diff_subset)
    have hae2 : ∀ᵐ p ∂(volume.restrict (B \ K)), r ^ 2 - ‖p‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem (hBm.diff hKm) hnn2) hint2).mp h2zero
    have hpos2 : ∀ᵐ p ∂(volume.restrict (B \ K)), 0 < r ^ 2 - ‖p‖ ^ 2 :=
      ae_restrict_of_forall_mem (hBm.diff hKm) fun p hp => by
        have hlt : ‖p‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hp.1
        nlinarith [norm_nonneg p]
    have hBK_zero : volume (B \ K) = 0 := by
      have hempty : ∀ᵐ p ∂(volume.restrict (B \ K)), False := by
        filter_upwards [hae2, hpos2] with p h1 h2
        linarith
      rw [ae_iff] at hempty
      simpa [Measure.restrict_apply_univ] using hempty
    have hKB_zero : volume (K \ B) = 0 := hvol_diff.trans hBK_zero
    exact MeasureTheory.ae_eq_set.mpr ⟨hKB_zero, hBK_zero⟩
  · intro hae
    exact setIntegral_congr_set hae

/-! ### 3. Positive definiteness and affine equivariance of `momentMatrix K` -/

/-- `momentMatrix K` is symmetric positive definite for any compact `K ⊂ ℝⁿ` (`n ≥ 1`)
with `0 < volume K`. -/
theorem momentMatrix_posDef {n : ℕ} (hn : 0 < n) {K : Set (Euc n)}
    (hKc : IsCompact K) (hKpos : 0 < volume K) :
    (momentMatrix K).PosDef := by
  have hKm : MeasurableSet K := hKc.measurableSet
  have hsymm : (momentMatrix K).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, momentMatrix, Matrix.of_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun w hw => ?_
  have hint_ij : ∀ i j : Fin n, IntegrableOn (fun p : Euc n => p i * p j) K volume := fun i j =>
    (((EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj j).continuous).continuousOn).integrableOn_compact hKc
  have hquad : star w ⬝ᵥ (momentMatrix K).mulVec w =
      ∫ p in K, (∑ i : Fin n, w i * p i) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, momentMatrix, Matrix.of_apply]
    have h1 : ∀ i : Fin n, w i * ∑ j : Fin n, (∫ p in K, p i * p j) * w j =
        ∫ p in K, w i * ∑ j : Fin n, (p i * p j) * w j := by
      intro i
      rw [integral_const_mul, integral_finset_sum']
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_mul_const]
      · intro j _; exact (hint_ij i j).mul_const (w j)
    simp_rw [h1]
    rw [← integral_finset_sum']
    · congr 1; ext p
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · intro i _
      refine (integrable_finset_sum' _ fun j _ => (hint_ij i j).mul_const (w j)).const_mul (w i)
  rw [hquad]
  -- Let L : Euc n →ₗ[ℝ] ℝ be p ↦ ∑ i, w i * p i. Since w ≠ 0, ker L ≠ ⊤, so volume (ker L) = 0.
  let L : Euc n →ₗ[ℝ] ℝ :=
    { toFun := fun p => ∑ i : Fin n, w i * p i
      map_add' := fun p q => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c p => by simp [Finset.mul_sum]; congr 1; ext i; ring }
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop
    obtain ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := Function.ne_iff.mp hw
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker L := by
      rw [htop]; trivial
    rw [LinearMap.mem_ker] at hmem
    have hval : L (EuclideanSpace.single i (1 : ℝ)) = w i := by
      have hs : ∀ j : Fin n, (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
        intro j; simp [EuclideanSpace.single]
      simp [L, hs]
    exact hi (hval ▸ hmem)
  have hker_zero : volume (LinearMap.ker L : Set (Euc n)) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne_top
  have hsupp_pos : 0 < volume (Function.support (fun p : Euc n => (∑ i : Fin n, w i * p i) ^ 2) ∩ K) := by
    have hsub : K \ (LinearMap.ker L : Set (Euc n)) ⊆
        Function.support (fun p : Euc n => (∑ i : Fin n, w i * p i) ^ 2) ∩ K := by
      intro p ⟨hpK, hpnot⟩
      refine ⟨?_, hpK⟩
      rw [Function.mem_support]
      intro hsq0
      exact hpnot (sq_eq_zero_iff.mp hsq0)
    have hvol_diff : volume (K \ (LinearMap.ker L : Set (Euc n))) = volume K :=
      measure_sdiff_null hker_zero
    exact lt_of_lt_of_le (hvol_diff ▸ hKpos) (measure_mono hsub)
  have hint_sq : IntegrableOn (fun p : Euc n => (∑ i : Fin n, w i * p i) ^ 2) K volume := by
    have hcont : Continuous (fun p : Euc n => (∑ i : Fin n, w i * p i) ^ 2) := by
      fun_prop
    exact hcont.continuousOn.integrableOn_compact hKc
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun p => sq_nonneg _) hint_sq).mpr hsupp_pos

/-- Matrix representation of a linear equivalence `A : Euc n ≃ₗ[ℝ] Euc n` in the standard basis. -/
noncomputable def toMat {n : ℕ} (A : Euc n ≃ₗ[ℝ] Euc n) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap

theorem toMat_mulVec {n : ℕ} (A : Euc n ≃ₗ[ℝ] Euc n) (p : Euc n) (i : Fin n) :
    (A p) i = ∑ k : Fin n, toMat A i k * p k := by
  have h := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap p
  have hi := congrFun h i
  simpa [toMat, Matrix.mulVec, dotProduct] using hi.symm

theorem toMat_det_eq {n : ℕ} (A : Euc n ≃ₗ[ℝ] Euc n) :
    (toMat A).det = LinearMap.det A.toLinearMap := by
  exact LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap

/-- Affine equivariance of `volK`: `|A K| = |det A| · |K|`. -/
theorem volK_linear_image {n : ℕ} (A : Euc n ≃ₗ[ℝ] Euc n) (K : Set (Euc n)) :
    volK (A '' K) = |LinearMap.det A.toLinearMap| * volK K := by
  unfold volK
  have h := Measure.addHaar_image_linearMap volume A.toLinearMap K
  change (volume (A.toLinearMap '' K)).toReal = _
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Affine equivariance of `momentMatrix`:
`S_{A K} = |det A| • (M_A * S_K * M_Aᵀ)`. -/
theorem momentMatrix_linear_image {n : ℕ} (A : Euc n ≃ₗ[ℝ] Euc n)
    {K : Set (Euc n)} (hKc : IsCompact K) :
    momentMatrix (A '' K) =
      |LinearMap.det A.toLinearMap| • (toMat A * momentMatrix K * (toMat A)ᵀ) := by
  have hKm : MeasurableSet K := hKc.measurableSet
  let Ac : Euc n →L[ℝ] Euc n := A.toLinearMap.toContinuousLinearMap
  have hfderiv : ∀ x ∈ K, HasFDerivWithinAt A Ac K x := fun x _ =>
    Ac.hasFDerivAt.hasFDerivWithinAt
  have hdetAc : Ac.det = LinearMap.det A.toLinearMap := rfl
  ext i j
  simp only [momentMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hKm hfderiv A.injective.injOn]
  simp only [smul_eq_mul, hdetAc, integral_const_mul]
  congr 1
  have hint_kl : ∀ k l : Fin n, IntegrableOn (fun p : Euc n => p k * p l) K volume := fun k l =>
    (((EuclideanSpace.proj k).continuous.mul (EuclideanSpace.proj l).continuous).continuousOn).integrableOn_compact hKc
  have hpoint : ∀ p : Euc n, (A p) i * (A p) j =
      ∑ k : Fin n, ∑ l : Fin n, (toMat A i k * toMat A j l) * (p k * p l) := by
    intro p
    rw [toMat_mulVec A p i, toMat_mulVec A p j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hpoint]
  rw [integral_finset_sum' _ fun k _ =>
    integrable_finset_sum' _ fun l _ => (hint_kl k l).const_mul _]
  have hswap : ∑ k : Fin n, ∫ p in K, ∑ l : Fin n, (toMat A i k * toMat A j l) * (p k * p l) =
      ∑ k : Fin n, ∑ l : Fin n, (toMat A i k * toMat A j l) * ∫ p in K, p k * p l := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum' _ fun l _ => (hint_kl k l).const_mul _]
    refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Affine equivariance of `vFunc`: `v(A K) = |det A| · v(K)` for compact `K` with `0 < volume K`. -/
theorem vFunc_linear_image {n : ℕ} (hn : 0 < n) (A : Euc n ≃ₗ[ℝ] Euc n)
    {K : Set (Euc n)} (hKc : IsCompact K) (hKpos : 0 < volume K) :
    vFunc (A '' K) = |LinearMap.det A.toLinearMap| * vFunc K := by
  unfold vFunc
  rw [momentMatrix_linear_image A hKc]
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    toMat_det_eq A]
  have hdetA_pos : 0 < |LinearMap.det A.toLinearMap| := by
    rw [abs_pos, ← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hdetS_pos : 0 < (momentMatrix K).det := (momentMatrix_posDef hn hKc hKpos).det_pos
  have hprod : |LinearMap.det A.toLinearMap| ^ n *
      (LinearMap.det A.toLinearMap * (momentMatrix K).det * LinearMap.det A.toLinearMap) =
      |LinearMap.det A.toLinearMap| ^ (n + 2) * (momentMatrix K).det := by
    have hsq : LinearMap.det A.toLinearMap * LinearMap.det A.toLinearMap =
        |LinearMap.det A.toLinearMap| ^ 2 := by rw [sq_abs, sq]
    calc |LinearMap.det A.toLinearMap| ^ n *
          (LinearMap.det A.toLinearMap * (momentMatrix K).det * LinearMap.det A.toLinearMap)
        = |LinearMap.det A.toLinearMap| ^ n *
          (LinearMap.det A.toLinearMap * LinearMap.det A.toLinearMap) * (momentMatrix K).det := by ring
      _ = |LinearMap.det A.toLinearMap| ^ n * |LinearMap.det A.toLinearMap| ^ 2 * (momentMatrix K).det := by rw [hsq]
      _ = |LinearMap.det A.toLinearMap| ^ (n + 2) * (momentMatrix K).det := by rw [← pow_add]
  rw [hprod, Real.mul_rpow (pow_nonneg (le_of_lt hdetA_pos) _) (le_of_lt hdetS_pos)]
  have hpow : (|LinearMap.det A.toLinearMap| ^ (n + 2)) ^ ((1 : ℝ) / (n + 2 : ℝ)) =
      |LinearMap.det A.toLinearMap| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdetA_pos)]
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hexp : ((n + 2 : ℕ) : ℝ) * ((1 : ℝ) / (n + 2 : ℝ)) = 1 := by
      push_cast; field_simp [hne]
    rw [hexp, Real.rpow_one]
  rw [hpow]
  ring

/-- Spectral whitening: for any positive definite `S`, there exists `A : Euc n ≃ₗ[ℝ] Euc n`
such that `toMat A * S * (toMat A)ᵀ = 1`. -/
theorem exists_whitening_equiv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∃ A : Euc n ≃ₗ[ℝ] Euc n, toMat A * S * (toMat A)ᵀ = 1 := by
  have hH : S.IsHermitian := hS.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hH.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := hS.eigenvalues_pos
  -- M = diagonal (lam i ^ (-1/2)) * Uᵀ satisfies M * S * Mᵀ = 1
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹)
  let M : Matrix (Fin n) (Fin n) ℝ := Dinv * Uᵀ
  have hU_ortho : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using h
  have hMSM : M * S * Mᵀ = 1 := by
    calc M * S * Mᵀ
        = (Dinv * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) * (U * Dinvᵀ) := by
            rw [hspec]; simp [M, Matrix.transpose_mul]
      _ = Dinv * (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) * Dinv := by
            simp only [Dinv, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal lam * Dinv := by rw [hU_ortho, Matrix.mul_one, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹) := by
            simp [Dinv, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
            rw [← Matrix.diagonal_one]
            congr 1; ext i
            have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
              Real.mul_self_sqrt (le_of_lt (hlam_pos i))
            have hne : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i))
            field_simp [hne]
            linarith [hsq]
  have hdetM : M.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMSM
    rw [Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  let e : Euc n ≃ₗ[ℝ] Euc n :=
    (Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis M).equivOfDetNeZero
      (by rwa [LinearMap.det_toLin])
  refine ⟨e, ?_⟩
  have htoMat : toMat e = M := by
    unfold toMat
    exact LinearMap.toMatrix_toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis M
  rwa [htoMat]

/-! ### 4. Main Theorem: Lemma 16.1 (`fi:moments`) -/

/-- **Lemma 16.1 (`fi:moments`, Paper 366-CS):**
Every compact set `K ⊂ ℝⁿ` (`n ≥ 1`) of positive Lebesgue measure satisfies
1. `v(K) ≥ |K|`, and
2. `v(K) = |K|` if and only if `K` equals an origin-centered ellipsoid up to measure zero. -/
theorem lemma_16_1_moments {n : ℕ} (hn : 0 < n) {K : Set (Euc n)}
    (hKc : IsCompact K) (hKpos : 0 < volume K) :
    volK K ≤ vFunc K ∧ (vFunc K = volK K ↔ IsOriginEllipsoidAE K) := by
  -- Step 1: Whiten S_K by A : Euc n ≃ₗ[ℝ] Euc n so momentMatrix (A '' K) = σ • 1
  have hSpos : (momentMatrix K).PosDef := momentMatrix_posDef hn hKc hKpos
  obtain ⟨A, hA_white⟩ := exists_whitening_equiv hSpos
  let K' : Set (Euc n) := A '' K
  let dA : ℝ := |LinearMap.det A.toLinearMap|
  have hdA_pos : 0 < dA := by
    change 0 < |LinearMap.det A.toLinearMap|
    rw [abs_pos, ← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hK'c : IsCompact K' := hKc.image A.toLinearMap.toContinuousLinearMap.continuous
  have hK'vol_eq : volK K' = dA * volK K := volK_linear_image A K
  have hK'v_eq : vFunc K' = dA * vFunc K := vFunc_linear_image hn A hKc hKpos
  have hK'mat : momentMatrix K' = dA • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [momentMatrix_linear_image A hKc, hA_white]
  have hK'pos : 0 < volume K' := by
    change 0 < volume (A.toLinearMap '' K)
    rw [Measure.addHaar_image_linearMap]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hdA_pos).ne' hKpos.ne'
  have hvolK'_pos : 0 < volK K' := ENNReal.toReal_pos hK'pos.ne' hK'c.measure_lt_top.ne
  -- Step 2: Trace of momentMatrix K' equals ∫_{K'} ‖p‖² dp = n * dA
  have htrace : (n : ℝ) * dA = ∫ p in K', ‖p‖ ^ 2 := by
    have hdiag : ∀ i : Fin n, ∫ p in K', p i * p i = dA := fun i => by
      have hi := congrFun (congrFun hK'mat i) i
      simpa [momentMatrix] using hi
    have hint_i : ∀ i : Fin n, IntegrableOn (fun p : Euc n => p i * p i) K' volume := fun i =>
      (((EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj i).continuous).continuousOn).integrableOn_compact hK'c
    have hsum_int : ∑ i : Fin n, ∫ p in K', p i * p i = ∫ p in K', ∑ i : Fin n, p i * p i :=
      (integral_finset_sum' _ fun i _ => hint_i i).symm
    have hnorm_sq : ∀ p : Euc n, ∑ i : Fin n, p i * p i = ‖p‖ ^ 2 := fun p => by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    simp_rw [hnorm_sq] at hsum_int
    rw [← hsum_int]
    simp [hdiag]
  -- Step 3: Choose r > 0 with |B_r(0)| = |K'|
  let r : ℝ := (volK K' / omegaN n) ^ ((1 : ℝ) / (n : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hvolK'_pos (omegaN_pos n)) _
  have hr_pow : r ^ n = volK K' / omegaN n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (div_pos hvolK'_pos (omegaN_pos n)))]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
    have hexp : ((1 : ℝ) / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hn_ne]
    rw [hexp, Real.rpow_one]
  have hvol_B_eq : volume K' = volume (Metric.ball (0 : Euc n) r) := by
    have htoReal : (volume K').toReal = (volume (Metric.ball (0 : Euc n) r)).toReal := by
      change volK K' = volK (Metric.ball (0 : Euc n) r)
      rw [volK_ball hn (le_of_lt hr_pos), hr_pow]
      field_simp [ne_of_gt (omegaN_pos n)]
    exact (ENNReal.toReal_eq_toReal_iff' hK'c.measure_lt_top.ne (volume_ball_lt_top r).ne).mp htoReal
  -- Step 4: Apply bathtub inequality & exact ball integral
  obtain ⟨hbt_le, hbt_iff⟩ := bathtub_norm_sq hn hK'c hr_pos hvol_B_eq
  rw [integral_norm_sq_ball hn (le_of_lt hr_pos)] at hbt_le hbt_iff
  -- Step 5: Deduce dA ≥ (ωₙ / (n + 2)) r^{n + 2} and hence vFunc K' ≥ volK K'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdA_ge : (omegaN n / (n + 2 : ℝ)) * r ^ (n + 2) ≤ dA := by
    have h1 : ((n : ℝ) * omegaN n / (n + 2 : ℝ)) * r ^ (n + 2) ≤ (n : ℝ) * dA := by
      rwa [htrace]
    have h2 : (n : ℝ) * ((omegaN n / (n + 2 : ℝ)) * r ^ (n + 2)) ≤ (n : ℝ) * dA := by
      have heq : (n : ℝ) * ((omegaN n / (n + 2 : ℝ)) * r ^ (n + 2)) =
          ((n : ℝ) * omegaN n / (n + 2 : ℝ)) * r ^ (n + 2) := by ring
      linarith
    exact le_of_mul_le_mul_left h2 hn_pos
  -- Compute vFunc K' = betaN n * dA ^ (n / (n + 2))
  have hvK'_formula : vFunc K' = betaN n * dA ^ ((n : ℝ) / (n + 2 : ℝ)) := by
    unfold vFunc
    rw [hK'mat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdA_pos)]
    congr 2; ring
  have hRHS_eq : betaN n * ((omegaN n / (n + 2 : ℝ)) * r ^ (n + 2)) ^ ((n : ℝ) / (n + 2 : ℝ)) =
      volK K' := by
    unfold betaN
    have h1 : 0 < omegaN n / (n + 2 : ℝ) := div_pos (omegaN_pos n) hn2_pos
    rw [Real.mul_rpow (le_of_lt h1) (pow_nonneg (le_of_lt hr_pos) _)]
    rw [Real.div_rpow (le_of_lt (omegaN_pos n)) (le_of_lt hn2_pos)]
    have hrpow2 : (r ^ (n + 2)) ^ ((n : ℝ) / (n + 2 : ℝ)) = r ^ n := by
      rw [← Real.rpow_natCast r (n + 2), ← Real.rpow_mul (le_of_lt hr_pos), ← Real.rpow_natCast r n]
      congr 1; push_cast; field_simp [ne_of_gt hn2_pos]
    rw [hrpow2]
    have hcancel_n2 : ((n + 2 : ℝ)) ^ ((n : ℝ) / (n + 2 : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hn2_pos _).ne'
    have hom_comb : (omegaN n) ^ ((2 : ℝ) / (n + 2 : ℝ)) * (omegaN n) ^ ((n : ℝ) / (n + 2 : ℝ)) =
        omegaN n := by
      rw [← Real.rpow_add (omegaN_pos n)]
      have hexp : (2 : ℝ) / (n + 2 : ℝ) + (n : ℝ) / (n + 2 : ℝ) = 1 := by
        field_simp [ne_of_gt hn2_pos]; ring
      rw [hexp, Real.rpow_one]
    calc (omegaN n) ^ ((2 : ℝ) / (n + 2 : ℝ)) * (n + 2 : ℝ) ^ ((n : ℝ) / (n + 2 : ℝ)) *
          ((omegaN n) ^ ((n : ℝ) / (n + 2 : ℝ)) / (n + 2 : ℝ) ^ ((n : ℝ) / (n + 2 : ℝ)) * r ^ n)
        = ((omegaN n) ^ ((2 : ℝ) / (n + 2 : ℝ)) * (omegaN n) ^ ((n : ℝ) / (n + 2 : ℝ))) *
          ((n + 2 : ℝ) ^ ((n : ℝ) / (n + 2 : ℝ)) / (n + 2 : ℝ) ^ ((n : ℝ) / (n + 2 : ℝ))) * r ^ n := by ring
      _ = omegaN n * 1 * r ^ n := by rw [hom_comb, div_self hcancel_n2]
      _ = volK K' := by rw [mul_one, hr_pow]; field_simp [ne_of_gt (omegaN_pos n)]
  have hbeta_pos : 0 < betaN n :=
    mul_pos (Real.rpow_pos_of_pos (omegaN_pos n) _) (Real.rpow_pos_of_pos hn2_pos _)
  have hv_le_K' : volK K' ≤ vFunc K' := by
    rw [hvK'_formula, ← hRHS_eq]
    have hnn_rhs : 0 ≤ (omegaN n / (n + 2 : ℝ)) * r ^ (n + 2) :=
      mul_nonneg (div_nonneg (le_of_lt (omegaN_pos n)) (le_of_lt hn2_pos)) (pow_nonneg (le_of_lt hr_pos) _)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hnn_rhs hdA_ge (div_nonneg (le_of_lt hn_pos) (le_of_lt hn2_pos)))
      (le_of_lt hbeta_pos)
  have hv_le : volK K ≤ vFunc K := by
    have : dA * volK K ≤ dA * vFunc K := by rwa [← hK'vol_eq, ← hK'v_eq]
    exact le_of_mul_le_mul_left this hdA_pos
  refine ⟨hv_le, ?_⟩
  constructor
  · intro heq
    have heq' : vFunc K' = volK K' := by rw [hK'v_eq, hK'vol_eq, heq]
    rw [hvK'_formula, ← hRHS_eq] at heq'
    have hrpow_eq := mul_left_cancel₀ (ne_of_gt hbeta_pos) heq'
    have hdA_eq : dA = (omegaN n / (n + 2 : ℝ)) * r ^ (n + 2) := by
      have hpos_rhs : 0 < (omegaN n / (n + 2 : ℝ)) * r ^ (n + 2) :=
        mul_pos (div_pos (omegaN_pos n) hn2_pos) (pow_pos hr_pos _)
      have hexp_pos : (0 : ℝ) < (n : ℝ) / (n + 2 : ℝ) := div_pos hn_pos hn2_pos
      exact Real.rpow_left_inj (le_of_lt hdA_pos) (le_of_lt hpos_rhs) (ne_of_gt hexp_pos) |>.mp hrpow_eq
    have hint_eq : ∫ p in K', ‖p‖ ^ 2 = ((n : ℝ) * omegaN n / (n + 2 : ℝ)) * r ^ (n + 2) := by
      rw [← htrace, hdA_eq]; ring
    have hae_K' : K' =ᵐ[volume] Metric.ball (0 : Euc n) r := hbt_iff.mp hint_eq
    -- Pull back via A⁻¹ and r-scaling: K =ᵐ (A⁻¹ ∘ (r • ·)) '' B_1(0)
    let S_r : Euc n ≃ₗ[ℝ] Euc n := LinearEquiv.smulOfNeZero ℝ (Euc n) r (ne_of_gt hr_pos)
    refine ⟨S_r.trans A.symm, ?_⟩
    have hball_img : S_r '' Metric.ball (0 : Euc n) 1 = Metric.ball (0 : Euc n) r := by
      ext y
      simp only [mem_image, Metric.mem_ball, dist_zero_right, S_r, LinearEquiv.smulOfNeZero_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr_pos)]
        calc r * ‖x‖ < r * 1 := mul_lt_mul_of_pos_left hx hr_pos
          _ = r := mul_one r
      · intro hy
        refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ (ne_of_gt hr_pos) y⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))]
        exact (inv_mul_lt_one₀ hr_pos).mpr hy
    have htarget : (S_r.trans A.symm) '' Metric.ball (0 : Euc n) 1 = A.symm '' Metric.ball (0 : Euc n) r := by
      have hcomp : ((S_r.trans A.symm) : Euc n → Euc n) = (A.symm : Euc n → Euc n) ∘ (S_r : Euc n → Euc n) := rfl
      rw [hcomp, image_comp, hball_img]
    rw [htarget]
    have hK_eq_pre : K = A.symm '' K' := by
      simp [K', image_image]
    rw [hK_eq_pre]
    have hpre1 : A.symm '' K' \ A.symm '' Metric.ball (0 : Euc n) r =
        A.symm.toLinearMap '' (K' \ Metric.ball (0 : Euc n) r) := (image_sdiff A.symm.injective _ _).symm
    have hpre2 : A.symm '' Metric.ball (0 : Euc n) r \ A.symm '' K' =
        A.symm.toLinearMap '' (Metric.ball (0 : Euc n) r \ K') := (image_sdiff A.symm.injective _ _).symm
    obtain ⟨h1, h2⟩ := MeasureTheory.ae_eq_set.mp hae_K'
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [hpre1, Measure.addHaar_image_linearMap, h1, mul_zero]
    · rw [hpre2, Measure.addHaar_image_linearMap, h2, mul_zero]
  · rintro ⟨E, hE⟩
    have hB1c : IsCompact (Metric.closedBall (0 : Euc n) 1) := ProperSpace.isCompact_closedBall 0 1
    have hB1_ae : Metric.ball (0 : Euc n) 1 =ᵐ[volume] Metric.closedBall (0 : Euc n) 1 := by
      haveI : Nontrivial (Euc n) := nontrivial_euc hn
      have hdiff : Metric.closedBall (0 : Euc n) 1 \ Metric.ball (0 : Euc n) 1 =
          Metric.sphere (0 : Euc n) 1 := Metric.closedBall_sdiff_ball
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · rw [Set.diff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
      · rw [hdiff]; exact Measure.addHaar_sphere volume (0 : Euc n) 1
    have hB1_pos : 0 < volume (Metric.closedBall (0 : Euc n) 1) :=
      (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    have hEB1_ae : K =ᵐ[volume] E '' Metric.closedBall (0 : Euc n) 1 := by
      refine hE.trans ?_
      have h1 : E '' Metric.ball (0 : Euc n) 1 \ E '' Metric.closedBall (0 : Euc n) 1 =
          E.toLinearMap '' (Metric.ball (0 : Euc n) 1 \ Metric.closedBall (0 : Euc n) 1) :=
        (image_sdiff E.injective _ _).symm
      have h2 : E '' Metric.closedBall (0 : Euc n) 1 \ E '' Metric.ball (0 : Euc n) 1 =
          E.toLinearMap '' (Metric.closedBall (0 : Euc n) 1 \ Metric.ball (0 : Euc n) 1) :=
        (image_sdiff E.injective _ _).symm
      obtain ⟨ha, hb⟩ := MeasureTheory.ae_eq_set.mp hB1_ae
      exact MeasureTheory.ae_eq_set.mpr
        ⟨by rw [h1, Measure.addHaar_image_linearMap, ha, mul_zero],
         by rw [h2, Measure.addHaar_image_linearMap, hb, mul_zero]⟩
    -- vFunc and volK are invariant under a.e. equality
    have hvol_eq : volK K = volK (E '' Metric.closedBall (0 : Euc n) 1) := by
      unfold volK; rw [measure_congr hEB1_ae]
    have hmat_eq : momentMatrix K = momentMatrix (E '' Metric.closedBall (0 : Euc n) 1) := by
      ext i j; exact setIntegral_congr_set hEB1_ae
    have hv_eq : vFunc K = vFunc (E '' Metric.closedBall (0 : Euc n) 1) := by
      unfold vFunc; rw [hmat_eq]
    rw [hv_eq, hvol_eq, vFunc_linear_image hn E hB1c hB1_pos, volK_linear_image E]
    congr 1
    -- Show vFunc (closedBall 0 1) = volK (closedBall 0 1)
    have hmat_B1 : momentMatrix (Metric.closedBall (0 : Euc n) 1) =
        (omegaN n / (n + 2 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      -- By coordinate sign reflection (flipping i), off-diagonal entries vanish; by coordinate swap, diagonal entries are equal.
      ext i j
      by_cases hij : i = j
      · subst hij
        -- All diagonal entries are equal by swapping coordinates i and k
        have hdiag_eq : ∀ k : Fin n,
            ∫ p in Metric.closedBall (0 : Euc n) 1, p k * p k =
            ∫ p in Metric.closedBall (0 : Euc n) 1, p i * p i := by
          intro k
          let sw : Euc n ≃ₗ[ℝ] Euc n :=
            { toFun := fun p => WithLp.toLp 2 (fun m => p (Equiv.swap i k m))
              invFun := fun p => WithLp.toLp 2 (fun m => p (Equiv.swap i k m))
              left_inv := fun p => by ext m; change p (Equiv.swap i k (Equiv.swap i k m)) = p m; simp
              right_inv := fun p => by ext m; change p (Equiv.swap i k (Equiv.swap i k m)) = p m; simp
              map_add' := fun p q => by ext m; rfl
              map_smul' := fun c p => by ext m; rfl }
          -- Wait: sw is an orthogonal reflection, |det sw| = 1, maps closedBall 0 1 to itself
          have hnorm_sw : ∀ p : Euc n, ‖sw p‖ = ‖p‖ := by
            intro p
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
            congr 1
            have h1 : ∀ m : Fin n, (sw p) m = p (Equiv.swap i k m) := fun m => rfl
            simp_rw [h1]
            exact Equiv.sum_comp (Equiv.swap i k) (fun m => ‖p m‖ ^ 2)
          have himg : sw '' Metric.closedBall (0 : Euc n) 1 = Metric.closedBall (0 : Euc n) 1 := by
            ext y
            simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
            constructor
            · rintro ⟨x, hx, rfl⟩; rwa [hnorm_sw]
            · intro hy; exact ⟨sw.symm y, by
                have := hnorm_sw (sw.symm y); simp at this; linarith, by simp⟩
          have hdet_sw : |LinearMap.det sw.toLinearMap| = 1 := by
            have hvol := Measure.addHaar_image_linearMap volume sw.toLinearMap (Metric.closedBall 0 1)
            have himg' : sw.toLinearMap '' Metric.closedBall (0 : Euc n) 1 = Metric.closedBall (0 : Euc n) 1 := himg
            rw [himg'] at hvol
            have hpos : volume (Metric.closedBall (0 : Euc n) 1) ≠ 0 := hB1_pos.ne'
            have htop : volume (Metric.closedBall (0 : Euc n) 1) ≠ ⊤ := hB1c.measure_lt_top.ne
            have h1 : ENNReal.ofReal |LinearMap.det sw.toLinearMap| = 1 := by
              have hmul : ENNReal.ofReal |LinearMap.det sw.toLinearMap| *
                  volume (Metric.closedBall (0 : Euc n) 1) =
                  1 * volume (Metric.closedBall (0 : Euc n) 1) := by rw [one_mul, ← hvol]
              exact (ENNReal.mul_left_inj hpos htop).mp hmul
            exact (ENNReal.ofReal_eq_one).mp h1
          have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
            hB1c.measurableSet
            (fun x _ => sw.toLinearMap.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
            sw.injective.injOn (fun p : Euc n => p i * p i)
          have himg_c : sw.toLinearMap.toContinuousLinearMap '' Metric.closedBall (0 : Euc n) 1 =
              Metric.closedBall (0 : Euc n) 1 := himg
          rw [himg_c] at hchg
          have hdet_eq : sw.toLinearMap.toContinuousLinearMap.det = LinearMap.det sw.toLinearMap := rfl
          have hchg' : ∫ p in Metric.closedBall (0 : Euc n) 1, p i * p i =
              ∫ p in Metric.closedBall (0 : Euc n) 1, (sw p) i * (sw p) i := by
            simpa [hdet_eq, hdet_sw] using hchg
          rw [hchg']
          refine setIntegral_congr_fun hB1c.measurableSet fun p _ => ?_
          have hswi : (sw p) i = p k := by change p (Equiv.swap i k i) = p k; simp
          rw [hswi]
        have hsum : (n : ℝ) * (∫ p in Metric.closedBall (0 : Euc n) 1, p i * p i) =
            ∫ p in Metric.closedBall (0 : Euc n) 1, ‖p‖ ^ 2 := by
          have hint_k : ∀ k : Fin n,
              IntegrableOn (fun p : Euc n => p k * p k) (Metric.closedBall (0 : Euc n) 1) volume :=
            fun k => (((EuclideanSpace.proj k).continuous.mul (EuclideanSpace.proj k).continuous).continuousOn).integrableOn_compact hB1c
          calc (n : ℝ) * (∫ p in Metric.closedBall (0 : Euc n) 1, p i * p i)
              = ∑ k : Fin n, ∫ p in Metric.closedBall (0 : Euc n) 1, p k * p k := by
                  simp [hdiag_eq]
            _ = ∫ p in Metric.closedBall (0 : Euc n) 1, ∑ k : Fin n, p k * p k :=
                  (integral_finset_sum' _ fun k _ => hint_k k).symm
            _ = ∫ p in Metric.closedBall (0 : Euc n) 1, ‖p‖ ^ 2 := by
                  congr 1; ext p; rw [EuclideanSpace.norm_sq_eq]
                  refine Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, sq]
        have hball_int : ∫ p in Metric.closedBall (0 : Euc n) 1, ‖p‖ ^ 2 =
            (n : ℝ) * omegaN n / (n + 2 : ℝ) := by
          rw [← setIntegral_congr_set hB1_ae, integral_norm_sq_ball hn zero_le_one, one_pow, mul_one]
        rw [hball_int] at hsum
        simp only [momentMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        have h1 : (n : ℝ) * (∫ p in Metric.closedBall (0 : Euc n) 1, p i * p i) =
            (n : ℝ) * (omegaN n / (n + 2 : ℝ)) := by rw [hsum]; ring
        exact mul_left_cancel₀ (ne_of_gt hn_pos) h1
      · -- Off-diagonal: sign flip in coordinate i negates p i * p j and preserves closedBall 0 1
        let fl : Euc n ≃ₗ[ℝ] Euc n :=
          { toFun := fun p => WithLp.toLp 2 (fun m => if m = i then -(p m) else p m)
            invFun := fun p => WithLp.toLp 2 (fun m => if m = i then -(p m) else p m)
            left_inv := fun p => by
              ext m; change (if m = i then -(if m = i then -(p m) else p m) else (if m = i then -(p m) else p m)) = p m
              split_ifs <;> simp
            right_inv := fun p => by
              ext m; change (if m = i then -(if m = i then -(p m) else p m) else (if m = i then -(p m) else p m)) = p m
              split_ifs <;> simp
            map_add' := fun p q => by
              ext m; change (if m = i then -(p m + q m) else p m + q m) =
                (if m = i then -(p m) else p m) + (if m = i then -(q m) else q m)
              split_ifs <;> ring
            map_smul' := fun c p => by
              ext m; change (if m = i then -(c * p m) else c * p m) =
                c * (if m = i then -(p m) else p m)
              split_ifs <;> ring }
        have hnorm_fl : ∀ p : Euc n, ‖fl p‖ = ‖p‖ := by
          intro p
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          congr 1; refine Finset.sum_congr rfl fun m _ => ?_
          change ‖if m = i then -(p m) else p m‖ ^ 2 = ‖p m‖ ^ 2
          split_ifs <;> simp
        have himg : fl '' Metric.closedBall (0 : Euc n) 1 = Metric.closedBall (0 : Euc n) 1 := by
          ext y
          simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
          constructor
          · rintro ⟨x, hx, rfl⟩; rwa [hnorm_fl]
          · intro hy; exact ⟨fl.symm y, by
              have := hnorm_fl (fl.symm y); simp at this; linarith, by simp⟩
        have hdet_fl : |LinearMap.det fl.toLinearMap| = 1 := by
          have hvol := Measure.addHaar_image_linearMap volume fl.toLinearMap (Metric.closedBall 0 1)
          have himg' : fl.toLinearMap '' Metric.closedBall (0 : Euc n) 1 = Metric.closedBall (0 : Euc n) 1 := himg
          rw [himg'] at hvol
          have h1 : ENNReal.ofReal |LinearMap.det fl.toLinearMap| = 1 := by
            have hmul : ENNReal.ofReal |LinearMap.det fl.toLinearMap| *
                volume (Metric.closedBall (0 : Euc n) 1) =
                1 * volume (Metric.closedBall (0 : Euc n) 1) := by rw [one_mul, ← hvol]
            exact (ENNReal.mul_left_inj hB1_pos.ne' hB1c.measure_lt_top.ne).mp hmul
          exact (ENNReal.ofReal_eq_one).mp h1
        have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
          hB1c.measurableSet
          (fun x _ => fl.toLinearMap.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
          fl.injective.injOn (fun p : Euc n => p i * p j)
        have himg_c : fl.toLinearMap.toContinuousLinearMap '' Metric.closedBall (0 : Euc n) 1 =
            Metric.closedBall (0 : Euc n) 1 := himg
        rw [himg_c] at hchg
        have hdet_eq : fl.toLinearMap.toContinuousLinearMap.det = LinearMap.det fl.toLinearMap := rfl
        have hchg' : ∫ p in Metric.closedBall (0 : Euc n) 1, p i * p j =
            ∫ p in Metric.closedBall (0 : Euc n) 1, (fl p) i * (fl p) j := by
          simpa [hdet_eq, hdet_fl] using hchg
        have hneg : ∀ p : Euc n, (fl p) i * (fl p) j = -(p i * p j) := fun p => by
          change (if i = i then -(p i) else p i) * (if j = i then -(p j) else p j) = -(p i * p j)
          rw [if_pos rfl, if_neg (Ne.symm hij)]; ring
        have hneg_int : ∫ p in Metric.closedBall (0 : Euc n) 1, (fl p) i * (fl p) j =
            -(∫ p in Metric.closedBall (0 : Euc n) 1, p i * p j) := by
          simp_rw [hneg]
          exact integral_neg _
        rw [hneg_int] at hchg'
        simp only [momentMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          smul_eq_mul, mul_zero]
        linarith
    unfold vFunc volK betaN
    rw [hmat_B1, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      ← measure_congr hB1_ae]
    change (omegaN n) ^ ((2 : ℝ) / (n + 2 : ℝ)) * (n + 2 : ℝ) ^ ((n : ℝ) / (n + 2 : ℝ)) *
      ((omegaN n / (n + 2 : ℝ)) ^ n) ^ ((1 : ℝ) / (n + 2 : ℝ)) = omegaN n
    have h1 : 0 < omegaN n / (n + 2 : ℝ) := div_pos (omegaN_pos n) hn2_pos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1)]
    have hexp : (n : ℝ) * ((1 : ℝ) / (n + 2 : ℝ)) = (n : ℝ) / (n + 2 : ℝ) := by ring
    rw [hexp, Real.div_rpow (le_of_lt (omegaN_pos n)) (le_of_lt hn2_pos)]
    have hcancel_n2 : ((n + 2 : ℝ)) ^ ((n : ℝ) / (n + 2 : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hn2_pos _).ne'
    have hom_comb : (omegaN n) ^ ((2 : ℝ) / (n + 2 : ℝ)) * (omegaN n) ^ ((n : ℝ) / (n + 2 : ℝ)) =
        omegaN n := by
      rw [← Real.rpow_add (omegaN_pos n)]
      have hexp2 : (2 : ℝ) / (n + 2 : ℝ) + (n : ℝ) / (n + 2 : ℝ) = 1 := by
        field_simp [ne_of_gt hn2_pos]; ring
      rw [hexp2, Real.rpow_one]
    calc (omegaN n) ^ ((2 : ℝ) / (n + 2 : ℝ)) * (n + 2 : ℝ) ^ ((n : ℝ) / (n + 2 : ℝ)) *
          ((omegaN n) ^ ((n : ℝ) / (n + 2 : ℝ)) / (n + 2 : ℝ) ^ ((n : ℝ) / (n + 2 : ℝ)))
        = ((omegaN n) ^ ((2 : ℝ) / (n + 2 : ℝ)) * (omegaN n) ^ ((n : ℝ) / (n + 2 : ℝ))) *
          ((n + 2 : ℝ) ^ ((n : ℝ) / (n + 2 : ℝ)) / (n + 2 : ℝ) ^ ((n : ℝ) / (n + 2 : ℝ))) := by ring
      _ = omegaN n * 1 := by rw [hom_comb, div_self hcancel_n2]
      _ = omegaN n := mul_one _

/-! ### 5. Spherical harmonic deg-2 and second-variation algebra (Theorem 15.2(b)) -/

/-- Exact isotropic 4-tensor contraction for a traceless symmetric matrix `C`. -/
theorem isotropic_fourth_moment_identities {n : ℕ} (hn : 0 < n)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC_symm : C.IsSymm) (hC_tr : C.trace = 0) :
    let M4 : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
      ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
       (if i = k then 1 else 0) * (if j = l then 1 else 0) +
       (if i = l then 1 else 0) * (if j = k then 1 else 0)) / ((n : ℝ) * (n + 2 : ℝ))
    (∀ i j, (n : ℝ) * ∑ k : Fin n, ∑ l : Fin n, M4 i j k l * C k l =
      (2 / (n + 2 : ℝ)) * C i j) ∧
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, M4 i j k l * C i j * C k l =
      (2 / ((n : ℝ) * (n + 2 : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, (C i j) ^ 2) := by
  intro M4
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hn2_ne : (n + 2 : ℝ) ≠ 0 := by positivity
  have htr : ∑ k : Fin n, C k k = 0 := by simpa [Matrix.trace, Matrix.diag] using hC_tr
  have h1 : ∀ i j, (n : ℝ) * ∑ k : Fin n, ∑ l : Fin n, M4 i j k l * C k l =
      (2 / (n + 2 : ℝ)) * C i j := by
    intro i j
    have hsum : ∑ k : Fin n, ∑ l : Fin n,
        (((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
          (if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = k then 1 else 0)) * C k l) =
        2 * C i j := by
      have hsplit : ∀ k l : Fin n,
          (((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
            (if i = k then 1 else 0) * (if j = l then 1 else 0) +
            (if i = l then 1 else 0) * (if j = k then 1 else 0)) * C k l) =
          (if i = j then (1 : ℝ) else 0) * (if k = l then C k l else 0) +
          (if i = k then (if j = l then C k l else 0) else 0) +
          (if i = l then (if j = k then C k l else 0) else 0) := by
        intro k l
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have ha : ∑ k : Fin n, ∑ l : Fin n,
          (if i = j then (1 : ℝ) else 0) * (if k = l then C k l else 0) = 0 := by
        simp [Finset.mul_sum, htr]
      have hb : ∑ k : Fin n, ∑ l : Fin n,
          (if i = k then (if j = l then C k l else 0) else 0) = C i j := by
        simp
      have hc : ∑ k : Fin n, ∑ l : Fin n,
          (if i = l then (if j = k then C k l else 0) else 0) = C j i := by
        rw [Finset.sum_comm]
        simp
      have hsym : C j i = C i j := congrFun (congrFun hC_symm i) j
      rw [ha, hb, hc, hsym]
      ring
    have hdiv : ∑ k : Fin n, ∑ l : Fin n, M4 i j k l * C k l =
        (∑ k : Fin n, ∑ l : Fin n,
          (((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
            (if i = k then 1 else 0) * (if j = l then 1 else 0) +
            (if i = l then 1 else 0) * (if j = k then 1 else 0)) * C k l)) /
        ((n : ℝ) * (n + 2 : ℝ)) := by
      simp only [M4, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hdiv, hsum]
    field_simp [hn_ne, hn2_ne]
  refine ⟨h1, ?_⟩
  have h2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, M4 i j k l * C i j * C k l =
      ∑ i : Fin n, ∑ j : Fin n, C i j * (∑ k : Fin n, ∑ l : Fin n, M4 i j k l * C k l) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [h2]
  have hstep : ∀ i j, ∑ k : Fin n, ∑ l : Fin n, M4 i j k l * C k l =
      (2 / ((n : ℝ) * (n + 2 : ℝ))) * C i j := by
    intro i j
    have hij := h1 i j
    field_simp [hn_ne, hn2_ne] at hij ⊢
    linarith
  simp_rw [hstep]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem 15.2(b) exact second-variation cancellation identity (Paper 366-CS):**
Subtracting the second-order Taylor expansions of `log(v(K_x^s)/ωₙ)` and `log(|K_x^s|/ωₙ)`
with `tr(A²) = n a₀² + (2n/(n+2)) ⟨a₂²⟩` yields exact cancellation of `s ⟨a⟩` and `s² ⟨b⟩`,
leaving `s² n (⟨a²⟩ - a₀² - ⟨a₂²⟩)`. -/
theorem second_variation_log_ratio (n : ℕ) (s a0 m1 m2 q2 q2_deg2 trA2 : ℝ)
    (hm1 : m1 = a0)
    (htrA2 : trA2 = (n : ℝ) * a0 ^ 2 + (2 * (n : ℝ) / ((n : ℝ) + 2)) * q2_deg2) :
    ((n : ℝ) * s * m1 + (n : ℝ) * s ^ 2 * m2 +
      ((n : ℝ) * ((n : ℝ) + 1) / 2) * s ^ 2 * q2 - (((n : ℝ) + 2) / 2) * s ^ 2 * trA2) -
    ((n : ℝ) * s * m1 + (n : ℝ) * s ^ 2 * m2 +
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * s ^ 2 * q2 - ((n : ℝ) ^ 2 / 2) * s ^ 2 * m1 ^ 2) =
    s ^ 2 * (n : ℝ) * (q2 - a0 ^ 2 - q2_deg2) := by
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [hm1, htrA2]
  field_simp [hn2]
  ring

end MarkedLengthsSmooth.Core.MomentEllipsoid
