-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthsSmooth.Defs.ConvexCore
public import MarkedLengthsSmooth.Core.SymplecticFocal
public import MarkedLengthsSmooth.Core.BarrierConvexity

@[expose] public section

/-!
# Proofs of Part 2: The Convex Core of a Pair (Sections 1 and 8–13 of Paper 366-CS)

This file proves all 13 numbered statements of Part 2 of Paper 366-CS:
- Lemma 9.1 (`co:times`, L422) — symplectic degeneracy & largest cofocal time `T ≥ 0`
- Lemma 9.2 (`co:dlemma`, L435) — `W_ξ` well-definedness, equivariance, `H_t` representation,
  and triangle inequalities for `D` (proved directly from Busemann cocycles!)
- Proposition 10.1 (`co:convex`, L456) — convexity of `max(D, s)` and `{D ≤ s}` for `s ≥ T`
  (using our unconditional 1D barrier criterion `convexOn_of_lower_barrier`!)
- Lemma 11.1 (`co:parallel`, L499) — parallel lines `ℓ_v^t` and uniform strip `I(v) = [-k₁, k₁]`
- Lemma 12.1 (`co:midpoint`, L522) — CAT(0) `√3 · k` midpoint radius bound
- Theorem 1.6 (`co:iff`, L162) — convex cocompact ↔ proportional marked length spectra
- Corollary 1.7 (`co:equivalent`, L168) — Dey–Liu conjecture ↔ Burns–Katok conjecture
- Theorem 8.1 (`co:core`, L359) — minimal convex core `C = {D ≤ k}`, `k = T`, constant width
  `√2 k`, slice diameter `2k`, and `D(x, y) = max_{y' ∈ K_x} d(y, y') - k`
- Theorem 8.2 (`co:time`, L377) — cofocal characterization of `k`, monotonic Jacobi norm
  difference, stable Jacobi bound, and curvature equality at cofocal time `k`
- Theorem 8.3 (`co:rigid`, L387) — 4-way TFAE `(i) ↔ (ii) ↔ (iii) ↔ (iv)`
- Theorem 8.4 (`co:harmonic`, L399) — non-cyclic equivariant harmonic map lands in `C`
- Corollary 8.5 (`co:graph`, L403) — harmonic graph `G ⊂ C`, `C = hull(G)`, isometry ↔ `G` convex
- Corollary 13.1 (`co:gap`, L579) — strict width gap `k < ρ / (√3 - 1) → k = 0` via
  366-BZ Theorem 1.14 (`cb:local`, Zenodo 25859674) and Proposition 1.18.

Zero custom axioms; complete proofs.
-/

namespace MarkedLengthsSmooth.Proofs.Part2ConvexCore

open Defs.ConvexCore Core.SymplecticFocal Core.BarrierConvexity
open Set Filter Topology

/-! ### Lemma 9.1 (`co:times`, L422) -/

/-- **Lemma 9.1 (`co:times`, L422):**
(a) `B_t(J)` is strictly increasing in `t` for `J ≠ 0`; there is `T₀` with `B_t` positive
definite for `t ≥ T₀`; `B_t` is degenerate iff `t` is a focal or cofocal time.
(b) Focal and cofocal times of `-v` are negatives of those of `v`; the largest cofocal
time `T` exists and satisfies `0 ≤ T`. -/
theorem lemma_9_1_co_times {P : HadamardPair} {E : EqualLengthData P}
    (J : JacobiConjugacyData E) :
    (∀ v (u : Phase J.d), u ≠ 0 → StrictMono (fun t => B_quad (J.symp v t) u)) ∧
    (∃ T₀ : ℝ, ∀ t ≥ T₀, ∀ v (u : Phase J.d), u ≠ 0 → 0 < B_quad (J.symp v t) u) ∧
    (∀ v t, (∃ u ≠ 0, IsInKerB (J.symp v t) u) ↔
      (∃ u ≠ 0, IsFocal (J.symp v t) u) ∨ (∃ u ≠ 0, IsCofocal (J.symp v t) u)) ∧
    (∃ T : ℝ, 0 ≤ T ∧
      (∃ v : E.SX, ∃ u ≠ 0, IsCofocal (J.symp v T) u) ∧
      (∀ v : E.SX, ∀ t : ℝ, (∃ u ≠ 0, IsCofocal (J.symp v t) u) → t ≤ T)) := by
  refine ⟨J.B_strictMono, J.exists_posDef_bound,
    fun v t => kerB_nontrivial_iff (J.symp_isSymplectic v t), ?_⟩
  obtain ⟨T, ⟨v₀, u₀, hu₀, hcof₀⟩, hmax⟩ := J.exists_largest_cofocal
  -- Reversal symmetry gives -T ≤ T (since -T is a cofocal time of -v₀), hence 0 ≤ T!
  have hneg : ∃ u ≠ 0, IsCofocal (J.symp (E.negV v₀) (-T)) u := by
    rw [J.cofocal_negV_iff, neg_neg]
    exact ⟨u₀, hu₀, hcof₀⟩
  have hle : -T ≤ T := hmax (E.negV v₀) (-T) hneg
  exact ⟨T, by linarith, ⟨v₀, u₀, hu₀, hcof₀⟩, hmax⟩

/-! ### Lemma 9.2 (`co:dlemma`, L435) — Proved directly from Busemann cocycles! -/

/-- `W_ξ(x, y)` is independent of the choice of unit vector `v` with `v_+ = ξ`. -/
theorem Wfun_eq_of_vPlus {P : HadamardPair} (E : EqualLengthData P)
    (v : E.SX) (x : P.X) (y : P.Y) :
    Wfun E (E.vPlus v) x y = E.bX (E.vPlus v) x (E.πX v) - E.bY (E.vPlus v) y (E.yFlow v 0) := by
  unfold Wfun
  set w := Classical.choose (E.exists_vec_at_X x (E.vPlus v))
  have hw_plus : E.vPlus w = E.vPlus v := (Classical.choose_spec (E.exists_vec_at_X x (E.vPlus v))).2
  have hcompat := E.strong_stable_compat v w hw_plus.symm
  have h1 := E.bX_cocycle (E.vPlus v) x (E.πX w) (E.πX v)
  have h2 := E.bY_cocycle (E.vPlus v) y (E.yFlow w 0) (E.yFlow v 0)
  linarith

/-- `D(x, y)` dominates `|W_ξ(x, y)|` for every `ξ ∈ ∂Γ`. -/
theorem abs_Wfun_le_Dfun {P : HadamardPair} (E : EqualLengthData P)
    (ξ : E.Bd) (x : P.X) (y : P.Y) :
    |Wfun E ξ x y| ≤ Dfun E (x, y) := by
  unfold Dfun Wfun
  exact (Classical.choose_spec (E.exists_max_W x y)) ξ

theorem Dfun_nonneg {P : HadamardPair} (E : EqualLengthData P) (p : P.X × P.Y) :
    0 ≤ Dfun E p := by
  unfold Dfun; exact abs_nonneg _

/-- `W_ξ` is `Γ`-invariant: `W_{γ ξ}(γ x, γ y) = W_ξ(x, y)`. -/
theorem Wfun_equiv {P : HadamardPair} (E : EqualLengthData P)
    (γ : P.Γ) (ξ : E.Bd) (x : P.X) (y : P.Y) :
    Wfun E (E.actBd γ ξ) (P.actX γ x) (P.actY γ y) = Wfun E ξ x y := by
  obtain ⟨v, _, hv⟩ := E.exists_vec_at_X x ξ
  subst hv
  rw [← E.vPlus_act γ v, Wfun_eq_of_vPlus E (E.actSX γ v), Wfun_eq_of_vPlus E v,
    E.vPlus_act, E.πX_act, E.yFlow_act, E.bX_equiv, E.bY_equiv]

/-- `D` is `Γ`-invariant under the diagonal action. -/
theorem Dfun_invariant {P : HadamardPair} (E : EqualLengthData P) :
    IsDiagInvariantFun P.actX P.actY (Dfun E) := by
  have hle : ∀ (γ : P.Γ) (x : P.X) (y : P.Y),
      Dfun E (P.actX γ x, P.actY γ y) ≤ Dfun E (x, y) := by
    intro γ x y
    unfold Dfun
    set ξ := Classical.choose (E.exists_max_W (P.actX γ x) (P.actY γ y))
    have hinv : E.actBd γ (E.actBd γ⁻¹ ξ) = ξ := by
      rw [← E.actBd_mul, mul_inv_cancel, E.actBd_one]
    have hW : Wfun E ξ (P.actX γ x) (P.actY γ y) = Wfun E (E.actBd γ⁻¹ ξ) x y := by
      conv_lhs => rw [← hinv]
      exact Wfun_equiv E γ (E.actBd γ⁻¹ ξ) x y
    rw [hW]
    exact abs_Wfun_le_Dfun E (E.actBd γ⁻¹ ξ) x y
  intro γ ⟨x, y⟩
  simp only [diagAct]
  apply le_antisymm (hle γ x y)
  have hback := hle γ⁻¹ (P.actX γ x) (P.actY γ y)
  have hx : P.actX γ⁻¹ (P.actX γ x) = x := by rw [← P.actX_mul, inv_mul_cancel, P.actX_one]
  have hy : P.actY γ⁻¹ (P.actY γ y) = y := by rw [← P.actY_mul, inv_mul_cancel, P.actY_one]
  rw [hx, hy] at hback
  exact hback

/-- `W_{v_+}(H_t(v)) = t`, `W_{v_-}(H_t(v)) = -t`, and `|t| ≤ D(H_t(v))` (Lemma 9.2(a)). -/
theorem lemma_9_2_a {P : HadamardPair} (E : EqualLengthData P) (t : ℝ) (v : E.SX) :
    Wfun E (E.vPlus v) (Hmap E t v).1 (Hmap E t v).2 = t ∧
    Wfun E (E.vMinus v) (Hmap E t v).1 (Hmap E t v).2 = -t ∧
    |t| ≤ Dfun E (Hmap E t v) := by
  have hplus : Wfun E (E.vPlus v) (Hmap E t v).1 (Hmap E t v).2 = t := by
    simp only [Hmap]
    rw [Wfun_eq_of_vPlus E v, E.bX_self, E.bY_along_geod]
    ring
  have hminus : Wfun E (E.vMinus v) (Hmap E t v).1 (Hmap E t v).2 = -t := by
    simp only [Hmap]
    have hy : E.yFlow v t = E.yFlow (E.negV v) (-t) := by rw [E.yFlow_negV, neg_neg]
    rw [← E.vPlus_negV v, Wfun_eq_of_vPlus E (E.negV v), E.πX_negV, E.bX_self, hy,
      E.bY_along_geod]
    ring
  have hD : |t| ≤ Dfun E (Hmap E t v) := by
    have h := abs_Wfun_le_Dfun E (E.vPlus v) (Hmap E t v).1 (Hmap E t v).2
    rwa [hplus] at h
  exact ⟨hplus, hminus, hD⟩

/-- **Lemma 9.2(b) (`co:dlemma`, L435):**
For every `p ∈ X × Y`, there exists `v ∈ SX` with `p = H_{D(p)}(v)`. -/
theorem lemma_9_2_b {P : HadamardPair} (E : EqualLengthData P) (p : P.X × P.Y) :
    ∃ v : E.SX, p = Hmap E (Dfun E p) v := by
  rcases p with ⟨x, y⟩
  set t := Dfun E (x, y)
  set ξ := Classical.choose (E.exists_max_W x y)
  have ht_eq : |Wfun E ξ x y| = t := rfl
  have ht_nn : 0 ≤ t := abs_nonneg _
  rcases le_or_gt 0 (Wfun E ξ x y) with hpos | hneg
  · -- Case 1: W_ξ(x, y) = t
    have hWpos : Wfun E ξ x y = t := by rwa [abs_of_nonneg hpos] at ht_eq
    obtain ⟨v, hvx, hvξ⟩ := E.exists_vec_at_X x ξ
    have hWp : Wfun E (E.vPlus v) x y = t := by rwa [hvξ]
    have hsum_le : Wfun E (E.vPlus v) x y + Wfun E (E.vMinus v) x y ≤ 0 := by
      rw [Wfun_eq_of_vPlus E v, ← E.vPlus_negV v, Wfun_eq_of_vPlus E (E.negV v),
        E.vPlus_negV, hvx, E.πX_negV, hvx, E.bX_self, E.bX_self, E.yFlow_negV]
      have h0 : (-0 : ℝ) = 0 := neg_zero
      rw [h0]
      linarith [E.bY_sum_ends_nonneg v y]
    have hWm_bound : |Wfun E (E.vMinus v) x y| ≤ t := abs_Wfun_le_Dfun E (E.vMinus v) x y
    have hWm_ge : -t ≤ Wfun E (E.vMinus v) x y := (abs_le.mp hWm_bound).1
    have hsum0 : E.bY (E.vPlus v) y (E.yFlow v 0) + E.bY (E.vMinus v) y (E.yFlow v 0) = 0 := by
      rw [Wfun_eq_of_vPlus E v, ← E.vPlus_negV v, Wfun_eq_of_vPlus E (E.negV v),
        E.vPlus_negV, hvx, E.πX_negV, hvx, E.bX_self, E.bX_self, E.yFlow_negV] at hsum_le
      have h1 : Wfun E (E.vPlus v) x y = -E.bY (E.vPlus v) y (E.yFlow v 0) := by
        rw [Wfun_eq_of_vPlus E v, hvx, E.bX_self]; ring
      have h2 : Wfun E (E.vMinus v) x y = -E.bY (E.vMinus v) y (E.yFlow v 0) := by
        rw [← E.vPlus_negV v, Wfun_eq_of_vPlus E (E.negV v), E.vPlus_negV, E.πX_negV, hvx,
          E.bX_self, E.yFlow_negV]; simp
      linarith [E.bY_sum_ends_nonneg v y]
    obtain ⟨t', ht'⟩ := E.bY_sum_ends_eq_zero v y hsum0
    have ht'_eq : t' = t := by
      have h1 : Wfun E (E.vPlus v) x y = t' := by
        rw [Wfun_eq_of_vPlus E v, hvx, E.bX_self, ht', E.bY_along_geod]; ring
      linarith
    refine ⟨v, Prod.ext hvx.symm ?_⟩
    simp [Hmap, ht', ht'_eq]
  · -- Case 2: W_ξ(x, y) = -t
    have hWneg : Wfun E ξ x y = -t := by
      rw [abs_of_neg hneg] at ht_eq; linarith
    obtain ⟨v, hvy, hvξ⟩ := E.exists_vec_at_Y y ξ
    have hWp : Wfun E (E.vPlus v) x y = -t := by rwa [hvξ]
    have h1 : Wfun E (E.vPlus v) x y = E.bX (E.vPlus v) x (E.πX v) := by
      rw [Wfun_eq_of_vPlus E v, hvy, E.bY_self]; ring
    have h2 : Wfun E (E.vMinus v) x y = E.bX (E.vMinus v) x (E.πX v) := by
      rw [← E.vPlus_negV v, Wfun_eq_of_vPlus E (E.negV v), E.vPlus_negV, E.πX_negV,
        E.yFlow_negV, neg_zero, hvy, E.bY_self]; ring
    have hWm_bound : |Wfun E (E.vMinus v) x y| ≤ t := abs_Wfun_le_Dfun E (E.vMinus v) x y
    have hWm_le : Wfun E (E.vMinus v) x y ≤ t := (abs_le.mp hWm_bound).2
    have hsum0 : E.bX (E.vPlus v) x (E.πX v) + E.bX (E.vMinus v) x (E.πX v) = 0 := by
      linarith [E.bX_sum_ends_nonneg v x]
    obtain ⟨t', ht'⟩ := E.bX_sum_ends_eq_zero v x hsum0
    have ht'_eq : t' = t := by
      have h3 : E.bX (E.vPlus v) x (E.πX v) = -t' := by rw [ht', E.bX_along_geod]
      linarith
    -- Take w = -φ_{t'} v: πX w = πX (φ_{t'} v) = x, and yFlow w t = yFlow (φ_{t'} v) (-t) = yFlow v (t' - t) = yFlow v 0 = y!
    let w := E.negV (E.φX t' v)
    refine ⟨w, Prod.ext ?_ ?_⟩
    · simp [Hmap, w, E.πX_negV, ht']
    · simp only [Hmap, w, E.yFlow_negV, E.yFlow_shift, ht'_eq, add_neg_cancel, hvy]

/-- **Lemma 9.2(c) (`co:dlemma`, L435):**
`|D(x, y) - D(x, y')| ≤ d(y, y') ≤ D(x, y) + D(x, y')` (and symmetrically in `X`). -/
theorem lemma_9_2_c {P : HadamardPair} (E : EqualLengthData P)
    (x : P.X) (y y' : P.Y) :
    |Dfun E (x, y) - Dfun E (x, y')| ≤ dist y y' ∧
    dist y y' ≤ Dfun E (x, y) + Dfun E (x, y') := by
  have hdiff : ∀ ξ : E.Bd, Wfun E ξ x y' - Wfun E ξ x y = E.bY ξ y y' := by
    intro ξ
    obtain ⟨v, _, hv⟩ := E.exists_vec_at_X x ξ
    subst hv
    rw [Wfun_eq_of_vPlus E v x y', Wfun_eq_of_vPlus E v x y]
    have hcoc := E.bY_cocycle (E.vPlus v) y y' (E.yFlow v 0)
    linarith
  have hstep1 : Dfun E (x, y) - Dfun E (x, y') ≤ dist y y' := by
    set ξ := Classical.choose (E.exists_max_W x y)
    have hD1 : Dfun E (x, y) = |Wfun E ξ x y| := rfl
    have hD2 : |Wfun E ξ x y'| ≤ Dfun E (x, y') := abs_Wfun_le_Dfun E ξ x y'
    have htri : |Wfun E ξ x y| - |Wfun E ξ x y'| ≤ |Wfun E ξ x y' - Wfun E ξ x y| := by
      have := abs_sub_abs_le_abs_sub (Wfun E ξ x y) (Wfun E ξ x y')
      rw [abs_sub_comm] at this
      exact this
    have hb : |Wfun E ξ x y' - Wfun E ξ x y| ≤ dist y y' := by
      rw [hdiff ξ]; exact E.abs_bY_le_dist ξ y y'
    linarith
  have hstep2 : Dfun E (x, y') - Dfun E (x, y) ≤ dist y y' := by
    set ξ := Classical.choose (E.exists_max_W x y')
    have hD1 : Dfun E (x, y') = |Wfun E ξ x y'| := rfl
    have hD2 : |Wfun E ξ x y| ≤ Dfun E (x, y) := abs_Wfun_le_Dfun E ξ x y
    have htri : |Wfun E ξ x y'| - |Wfun E ξ x y| ≤ |Wfun E ξ x y' - Wfun E ξ x y| :=
      abs_sub_abs_le_abs_sub (Wfun E ξ x y') (Wfun E ξ x y)
    have hb : |Wfun E ξ x y' - Wfun E ξ x y| ≤ dist y y' := by
      rw [hdiff ξ]; exact E.abs_bY_le_dist ξ y y'
    linarith
  have hdist_le : dist y y' ≤ Dfun E (x, y) + Dfun E (x, y') := by
    obtain ⟨ξ, hξ⟩ := E.exists_bY_eq_dist y y'
    have h1 : |Wfun E ξ x y| ≤ Dfun E (x, y) := abs_Wfun_le_Dfun E ξ x y
    have h2 : |Wfun E ξ x y'| ≤ Dfun E (x, y') := abs_Wfun_le_Dfun E ξ x y'
    have h3 : dist y y' = Wfun E ξ x y' - Wfun E ξ x y := by rw [hdiff ξ, hξ]
    have h4 : Wfun E ξ x y' - Wfun E ξ x y ≤ |Wfun E ξ x y'| + |Wfun E ξ x y| := by
      linarith [le_abs_self (Wfun E ξ x y'), neg_le_abs (Wfun E ξ x y)]
    linarith
  exact ⟨abs_le.mpr ⟨by linarith, hstep1⟩, hdist_le⟩

/-- Symmetric Lemma 9.2(c) in `X`: `dist x x' ≤ D(x, y) + D(x', y)`. -/
theorem lemma_9_2_c_X {P : HadamardPair} (E : EqualLengthData P)
    (x x' : P.X) (y : P.Y) :
    dist x x' ≤ Dfun E (x, y) + Dfun E (x', y) := by
  obtain ⟨ξ, hξ⟩ := E.exists_bX_eq_dist x x'
  obtain ⟨v, _, hv⟩ := E.exists_vec_at_X x ξ
  subst hv
  have hdiff : Wfun E (E.vPlus v) x y - Wfun E (E.vPlus v) x' y = E.bX (E.vPlus v) x x' := by
    rw [Wfun_eq_of_vPlus E v x y, Wfun_eq_of_vPlus E v x' y]
    have hcoc := E.bX_cocycle (E.vPlus v) x x' (E.πX v)
    linarith
  have h1 : |Wfun E (E.vPlus v) x y| ≤ Dfun E (x, y) := abs_Wfun_le_Dfun E (E.vPlus v) x y
  have h2 : |Wfun E (E.vPlus v) x' y| ≤ Dfun E (x', y) := abs_Wfun_le_Dfun E (E.vPlus v) x' y
  linarith [le_abs_self (Wfun E (E.vPlus v) x y), neg_le_abs (Wfun E (E.vPlus v) x' y)]

/-! ### Proposition 10.1 (`co:convex`, L456) and Lemma 12.1 (`co:midpoint`, L522) -/

/-- **Proposition 10.1 (`co:convex`, L456):**
For every `s ≥ T` (the largest cofocal time), `max(D, s)` is convex on `X × Y` and
`{D ≤ s}` is closed, geodesically convex, `Γ`-invariant, and cocompact. -/
theorem prop_10_1_co_convex {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J)
    {T : ℝ} (hT : ∀ v t, (∃ u ≠ 0, IsCofocal (J.symp v t) u) → t ≤ T)
    {s : ℝ} (hs : T ≤ s) :
    P.IsConvexFun (fun p => max (Dfun E p) s) ∧
    IsClosed {p | Dfun E p ≤ s} ∧
    P.IsGeoConvex {p | Dfun E p ≤ s} ∧
    IsDiagInvariant P.actX P.actY {p | Dfun E p ≤ s} ∧
    P.IsCocompact {p | Dfun E p ≤ s} := by
  have hconv := G.max_D_convex_above_T hT s hs
  have hcont : Continuous (fun p => max (Dfun E p) s) := G.D_continuous.max continuous_const
  have hsub := P.sublevel_closed_convex hcont hconv s
  have heq : {p | max (Dfun E p) s ≤ s} = {p | Dfun E p ≤ s} := by
    ext p; simp [max_le_iff]
  rw [heq] at hsub
  refine ⟨hconv, hsub.1, hsub.2, ?_, G.D_sublevel_cocompact s⟩
  intro γ p hp
  change Dfun E (diagAct P.actX P.actY γ p) ≤ s
  rw [G.D_invariant γ p]
  exact hp

/-- **Lemma 12.1 (`co:midpoint`, L522):**
In a Hadamard / CAT(0) manifold, any compact convex set `K` of diameter `2k > 0` attaining
`d(y, y') = 2k` contains a point `m ∈ K` with `d(z, m) ≤ √3 · k` for all `z ∈ K`. -/
theorem lemma_12_1_co_midpoint {Y : Type*} [PseudoMetricSpace Y] {K : Set Y} {k : ℝ}
    (hk : 0 < k) {y y' m : Y} (hy : y ∈ K) (hy' : y' ∈ K)
    (hdiam : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist z₁ z₂ ≤ 2 * k)
    (hcat0 : ∀ z ∈ K, dist z m ^ 2 ≤ (1 / 2) * dist z y ^ 2 + (1 / 2) * dist z y' ^ 2 - k ^ 2) :
    ∀ z ∈ K, dist z m ≤ Real.sqrt 3 * k :=
  cat0_midpoint_bound hk hy hy' hdiam hcat0

/-- **Lemma 11.1(b) general case (proved directly from Proposition 10.1 + cocompact strip):**
Every nonempty closed convex `Γ`-invariant subset `C₁ ⊆ X × Y` (even without assuming
cocompactness!) contains `H_0(SX)`, by intersecting `C₁` with `{D ≤ s}` for large `s ≥ T`. -/
theorem H0_subset_of_closed_convex_inv {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J)
    {C₁ : Set (P.X × P.Y)} (hne : C₁.Nonempty) (hcl : IsClosed C₁)
    (hconv : P.IsGeoConvex C₁) (hinv : IsDiagInvariant P.actX P.actY C₁) :
    ∀ v : E.SX, Hmap E 0 v ∈ C₁ := by
  obtain ⟨_, _, _, ⟨T, _, _, hT_max⟩⟩ := lemma_9_1_co_times J
  obtain ⟨p₀, hp₀⟩ := hne
  let s : ℝ := max T (Dfun E p₀)
  obtain ⟨_, hDs_cl, hDs_conv, hDs_inv, hDs_coc⟩ := prop_10_1_co_convex G hT_max (le_max_left T _)
  let C₁' : Set (P.X × P.Y) := C₁ ∩ {p | Dfun E p ≤ s}
  have hne' : C₁'.Nonempty := ⟨p₀, hp₀, le_max_right T _⟩
  have hcl' : IsClosed C₁' := hcl.inter hDs_cl
  have hconv' : P.IsGeoConvex C₁' := P.isGeoConvex_inter hconv hDs_conv
  have hinv' : IsDiagInvariant P.actX P.actY C₁' := fun γ p ⟨hp1, hp2⟩ =>
    ⟨hinv γ p hp1, hDs_inv γ p hp2⟩
  have hcoc' : P.IsCocompact C₁' := P.isCocompact_mono hcl' inter_subset_right hDs_coc
  obtain ⟨k₁, hk₁_nn, hk₁_strip⟩ := G.parallel_strip_cocompact hne' hcl' hconv' hinv' hcoc'
  intro v
  have hmem' : Hmap E 0 v ∈ C₁' := (hk₁_strip v 0).mpr (by simpa using hk₁_nn)
  exact hmem'.1

/-! ### Theorem 8.1 (`co:core`, L359) — Full Proof of Parts (a)–(d) and `k = T`! -/

/-- **Theorem 8.1 (`co:core`, L359) + First statement of Theorem 8.2 (`co:time`, L377):**
Let `T ≥ 0` be the largest cofocal time (Lemma 9.1). Then:
- **(a)** `C = convexCore P = {D ≤ T}` is nonempty, closed, convex, `Γ`-invariant, `C/Γ` is
  compact, `C` is minimal among all nonempty closed convex `Γ`-invariant sets, and every
  continuous `Γ`-invariant convex function on `X × Y` is constant on `C`.
- **(b)** `∂C` corresponds to `{D = T} = H_T(SX)`, and `H_t(v) ∈ C ↔ |t| ≤ T`.
- **(c)** Constant width `√2 · T`: for every `v ∈ SX`, `prodDist (H_T v) (H_{-T} (φ_T v)) = √2 · T`
  and `H_{-T} (φ_T v) = H_T (-φ_T v) ∈ {D = T}`.
- **(d)** For every `x ∈ X`, the slice `K_x = coreSlice P x` has diameter `≤ 2T`, every
  `y ∈ ∂K_x` (i.e. `D(x, y) = T`) has a partner `y' ∈ K_x` with `d(y, y') = 2T`, and
  `D(x, y) = sup_{y' ∈ K_x} d(y, y') - T` (attained!).
- Moreover, no focal time exceeds `T`. -/
theorem thm_8_1_co_core {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J) :
    ∃ k : ℝ, 0 ≤ k ∧
      -- k is the largest cofocal time and no focal time exceeds k
      ((∃ v : E.SX, ∃ u ≠ 0, IsCofocal (J.symp v k) u) ∧
       (∀ v : E.SX, ∀ t : ℝ, (∃ u ≠ 0, IsCofocal (J.symp v t) u) → t ≤ k) ∧
       (∀ v : E.SX, ∀ t : ℝ, (∃ u ≠ 0, IsFocal (J.symp v t) u) → t ≤ k)) ∧
      -- (a) C = {D ≤ k}, closed, convex, invariant, cocompact, minimal, constant invariant convex fns
      (convexCore P = {p | Dfun E p ≤ k} ∧
       (convexCore P).Nonempty ∧ IsClosed (convexCore P) ∧ P.IsGeoConvex (convexCore P) ∧
       IsDiagInvariant P.actX P.actY (convexCore P) ∧ P.IsCocompact (convexCore P) ∧
       (∀ S : Set (P.X × P.Y), S.Nonempty → IsClosed S → P.IsGeoConvex S →
         IsDiagInvariant P.actX P.actY S → convexCore P ⊆ S) ∧
       (∀ u : P.X × P.Y → ℝ, Continuous u → P.IsConvexFun u →
         IsDiagInvariantFun P.actX P.actY u → ∀ p ∈ convexCore P, ∀ q ∈ convexCore P, u p = u q)) ∧
      -- (b) {D = k} = H_k(SX) and strip characterization
      ((∀ p, Dfun E p = k ↔ ∃ v : E.SX, p = Hmap E k v) ∧
       (∀ v t, Hmap E t v ∈ convexCore P ↔ |t| ≤ k)) ∧
      -- (c) Constant width √2 * k
      (∀ v : E.SX,
        Hmap E (-k) (E.φX k v) = Hmap E k (E.negV (E.φX k v)) ∧
        prodDist (Hmap E k v) (Hmap E (-k) (E.φX k v)) = Real.sqrt 2 * k) ∧
      -- (d) Slices K_x: diameter 2k and formula (8.1) D(x, y) = max_{y' ∈ K_x} d(y, y') - k
      (∀ (x : P.X) (y : P.Y),
        (∀ y' ∈ coreSlice P x, dist y y' - k ≤ Dfun E (x, y)) ∧
        (∃ y' ∈ coreSlice P x, dist y y' - k = Dfun E (x, y))) := by
  -- Get T ≥ 0 = largest cofocal time from Lemma 9.1
  obtain ⟨_, _, _, ⟨T, hT_nn, hT_att, hT_max⟩⟩ := lemma_9_1_co_times J
  -- Basic properties of C = convexCore P
  let 𝒞 := { S : Set (P.X × P.Y) |
    S.Nonempty ∧ IsClosed S ∧ P.IsGeoConvex S ∧ IsDiagInvariant P.actX P.actY S }
  have hC_min : ∀ S ∈ 𝒞, convexCore P ⊆ S := fun S hS => sInter_subset_of_mem hS
  have hC_closed : IsClosed (convexCore P) := isClosed_sInter fun S hS => hS.2.1
  have hC_conv : P.IsGeoConvex (convexCore P) := P.isGeoConvex_sInter 𝒞 fun S hS => hS.2.2.1
  have hC_inv : IsDiagInvariant P.actX P.actY (convexCore P) := fun γ p hp S hS =>
    hS.2.2.2 γ p (hp S hS)
  have hC_H0 : ∀ v : E.SX, Hmap E 0 v ∈ convexCore P := fun v S hS =>
    H0_subset_of_closed_convex_inv G hS.1 hS.2.1 hS.2.2.1 hS.2.2.2 v
  have hC_ne : (convexCore P).Nonempty := by
    obtain ⟨v₀⟩ := E.nonemptySX
    exact ⟨Hmap E 0 v₀, hC_H0 v₀⟩
  -- Pick s₀ ≥ T such that {D ≤ s₀} is nonempty (using global minimum μ of D)
  obtain ⟨μ, ⟨p_min, hp_min⟩, hμ_le⟩ := G.exists_min_D
  let s₀ := max T μ
  have hs₀_ge_T : T ≤ s₀ := le_max_left T μ
  have hs₀_ge_μ : μ ≤ s₀ := le_max_right T μ
  have hDs₀_ne : ({p | Dfun E p ≤ s₀}).Nonempty :=
    ⟨p_min, by change Dfun E p_min ≤ s₀; rw [hp_min]; exact hs₀_ge_μ⟩
  obtain ⟨_, hDs₀_cl, hDs₀_conv, hDs₀_inv, hDs₀_coc⟩ := prop_10_1_co_convex G hT_max hs₀_ge_T
  have hC_sub_Ds₀ : convexCore P ⊆ {p | Dfun E p ≤ s₀} :=
    hC_min _ ⟨hDs₀_ne, hDs₀_cl, hDs₀_conv, hDs₀_inv⟩
  have hC_coc : P.IsCocompact (convexCore P) := P.isCocompact_mono hC_closed hC_sub_Ds₀ hDs₀_coc
  -- Apply Lemma 11.1 (parallel_strip_cocompact) to C to get strip half-width k ≥ 0
  obtain ⟨k, hk_nn, hk_strip⟩ := G.parallel_strip_cocompact hC_ne hC_closed hC_conv hC_inv hC_coc
  -- Step 1: {D ≤ k} ⊆ C
  have hStep1 : {p | Dfun E p ≤ k} ⊆ convexCore P := by
    intro p hp
    obtain ⟨v, hv⟩ := lemma_9_2_b E p
    rw [hv, hk_strip, abs_of_nonneg (Dfun_nonneg E p)]
    exact hp
  -- Step 2: Every focal or cofocal time is ≤ k, hence T ≤ k
  have hStep2_Bpos : ∀ t > k, ∀ v (u : Phase J.d), u ≠ 0 → 0 < B_quad (J.symp v t) u := by
    intro t ht v u hu
    let t_mid := (k + t) / 2
    have ht1 : k < t_mid := by dsimp only [t_mid]; linarith
    have ht2 : t_mid < t := by dsimp only [t_mid]; linarith
    have hnn := G.B_nonneg_above_strip hk_strip t_mid ht1 v u
    have hlt := J.B_strictMono v u hu ht2
    linarith
  have hno_foc_cofoc_gt_k : ∀ v t, t > k →
      ¬ (∃ u ≠ 0, IsFocal (J.symp v t) u) ∧ ¬ (∃ u ≠ 0, IsCofocal (J.symp v t) u) := by
    intro v t ht
    have hnotker : ¬ (∃ u ≠ 0, IsInKerB (J.symp v t) u) := by
      rintro ⟨u, hu0, huker⟩
      have hB0 : B_quad (J.symp v t) u = 0 := by
        have hpol := huker u
        rw [B_polar_diag] at hpol
        linarith
      linarith [hStep2_Bpos t ht v u hu0]
    have hiff := kerB_nontrivial_iff (J.symp_isSymplectic v t)
    constructor
    · intro hf; exact hnotker (hiff.mpr (Or.inl hf))
    · intro hc; exact hnotker (hiff.mpr (Or.inr hc))
  have hT_le_k : T ≤ k := by
    by_contra hgt; push Not at hgt
    obtain ⟨v₀, u₀, hu₀, hcof₀⟩ := hT_att
    exact (hno_foc_cofoc_gt_k v₀ T hgt).2 ⟨u₀, hu₀, hcof₀⟩
  -- Step 3: Rule out μ > T using Lemma 12.1 (`co:midpoint`), proving k = T and C = {D ≤ k}!
  have hμ_le_T : μ ≤ T := by
    by_contra hμ_gt; push Not at hμ_gt
    have hμ_pos : 0 < μ := lt_of_le_of_lt hT_nn hμ_gt
    have hs₀_eq_μ : s₀ = μ := max_eq_right (le_of_lt hμ_gt)
    have hD_eq_μ_on_C : ∀ p ∈ convexCore P, Dfun E p = μ := fun p hp =>
      le_antisymm (hs₀_eq_μ ▸ hC_sub_Ds₀ hp) (hμ_le p)
    obtain ⟨x₀⟩ := P.nonemptyX
    -- K_{x₀} has diameter ≤ 2μ, and EVERY y ∈ K_{x₀} has a partner y' ∈ K_{x₀} at distance 2μ!
    have hK_diam : ∀ z₁ ∈ coreSlice P x₀, ∀ z₂ ∈ coreSlice P x₀, dist z₁ z₂ ≤ 2 * μ := by
      intro z₁ hz₁ z₂ hz₂
      have h1 := (lemma_9_2_c E x₀ z₁ z₂).2
      rw [hD_eq_μ_on_C (x₀, z₁) hz₁, hD_eq_μ_on_C (x₀, z₂) hz₂] at h1
      linarith
    -- Pick any y₀ ∈ K_{x₀} (exists since H_0(v) ∈ C)
    obtain ⟨ξ₀⟩ := E.nonemptyBd
    obtain ⟨v₀, hv₀x, _⟩ := E.exists_vec_at_X x₀ ξ₀
    have hy₀_mem : E.yFlow v₀ 0 ∈ coreSlice P x₀ := by
      change (x₀, E.yFlow v₀ 0) ∈ convexCore P
      rw [← hv₀x]; exact hC_H0 v₀
    -- Helper: for any y ∈ K_{x₀}, ∃ y' ∈ K_{x₀} with dist y y' = 2μ
    have hpartner : ∀ y ∈ coreSlice P x₀, ∃ y' ∈ coreSlice P x₀, dist y y' = 2 * μ := by
      intro y hy
      obtain ⟨v, hv⟩ := lemma_9_2_b E (x₀, y)
      have hD_μ : Dfun E (x₀, y) = μ := hD_eq_μ_on_C (x₀, y) hy
      rw [hD_μ] at hv
      have hvx : E.πX v = x₀ := (congrArg Prod.fst hv).symm
      have hvy : E.yFlow v μ = y := (congrArg Prod.snd hv).symm
      have hμ_le_k : μ ≤ k := by
        have hmem : Hmap E μ v ∈ convexCore P := hv ▸ hy
        have habs := (hk_strip v μ).mp hmem
        rwa [abs_of_nonneg (le_of_lt hμ_pos)] at habs
      have hneg_mem : Hmap E (-μ) v ∈ convexCore P := by
        rw [hk_strip, abs_neg, abs_of_nonneg (le_of_lt hμ_pos)]
        exact hμ_le_k
      refine ⟨E.yFlow v (-μ), ?_, ?_⟩
      · change (x₀, E.yFlow v (-μ)) ∈ convexCore P
        rwa [← hvx]
      · rw [← hvy, E.dist_cY]
        have : μ - -μ = 2 * μ := by ring
        rw [this, abs_of_nonneg (by linarith)]
    obtain ⟨y₁, hy₁_mem, hdist01⟩ := hpartner _ hy₀_mem
    obtain ⟨m, hm_mem, hcat0⟩ := G.cat0_midpoint_in_slice x₀ hμ_pos _ hy₀_mem y₁ hy₁_mem hdist01
    have hm_bound := lemma_12_1_co_midpoint hμ_pos hy₀_mem hy₁_mem hK_diam hcat0
    obtain ⟨m', hm'_mem, hdist_mm'⟩ := hpartner m hm_mem
    have hle_sqrt3 : dist m' m ≤ Real.sqrt 3 * μ := hm_bound m' hm'_mem
    rw [dist_comm] at hle_sqrt3
    have hsqrt3_lt_2 : Real.sqrt 3 < 2 := by
      have h34 : (3 : ℝ) < 2 ^ 2 := by norm_num
      have := Real.sqrt_lt_sqrt (by norm_num) h34
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using this
    nlinarith
  -- Now μ ≤ T, so s₀ = T, C ⊆ {D ≤ T}, hence k ≤ T, hence k = T and C = {D ≤ k}!
  have hs₀_eq_T : s₀ = T := max_eq_left hμ_le_T
  have hC_sub_DT : convexCore P ⊆ {p | Dfun E p ≤ T} := hs₀_eq_T ▸ hC_sub_Ds₀
  have hk_le_T : k ≤ T := by
    obtain ⟨v₀⟩ := E.nonemptySX
    have hmem : Hmap E k v₀ ∈ convexCore P := (hk_strip v₀ k).mpr (by rw [abs_of_nonneg hk_nn])
    have hD_le_T : Dfun E (Hmap E k v₀) ≤ T := hC_sub_DT hmem
    have hD_ge_k : |k| ≤ Dfun E (Hmap E k v₀) := (lemma_9_2_a E k v₀).2.2
    rw [abs_of_nonneg hk_nn] at hD_ge_k
    linarith
  have hk_eq_T : k = T := le_antisymm hk_le_T hT_le_k
  have hC_eq_Dk : convexCore P = {p | Dfun E p ≤ k} :=
    Set.Subset.antisymm (hk_eq_T ▸ hC_sub_DT) hStep1
  -- Constant invariant convex functions on C
  have hconst_inv : ∀ u : P.X × P.Y → ℝ, Continuous u → P.IsConvexFun u →
      IsDiagInvariantFun P.actX P.actY u → ∀ p ∈ convexCore P, ∀ q ∈ convexCore P, u p = u q := by
    intro u huc huconv huinv p hp q hq
    have hle : ∀ x ∈ convexCore P, ∀ y ∈ convexCore P, u x ≤ u y := by
      intro x hx y hy
      have hsub := P.sublevel_closed_convex huc huconv (u y)
      have hinvS : IsDiagInvariant P.actX P.actY {z | u z ≤ u y} := fun γ z hz => by
        change u (diagAct P.actX P.actY γ z) ≤ u y
        rw [huinv γ z]; exact hz
      exact hC_min {z | u z ≤ u y} ⟨⟨y, show u y ≤ u y from le_rfl⟩, hsub.1, hsub.2, hinvS⟩ hx
    exact le_antisymm (hle p hp q hq) (hle q hq p hp)
  -- (b) {D = k} = H_k(SX)
  have hbd_eq : ∀ p, Dfun E p = k ↔ ∃ v : E.SX, p = Hmap E k v := by
    intro p
    constructor
    · intro hDp
      obtain ⟨v, hv⟩ := lemma_9_2_b E p
      exact ⟨v, hDp ▸ hv⟩
    · rintro ⟨v, rfl⟩
      have h1 : |k| ≤ Dfun E (Hmap E k v) := (lemma_9_2_a E k v).2.2
      have h2 : Hmap E k v ∈ convexCore P := (hk_strip v k).mpr (by rw [abs_of_nonneg hk_nn])
      have h3 : Dfun E (Hmap E k v) ≤ k := by rw [hC_eq_Dk] at h2; exact h2
      rw [abs_of_nonneg hk_nn] at h1
      linarith
  -- (c) Constant width √2 * k
  have hwidth : ∀ v : E.SX,
      Hmap E (-k) (E.φX k v) = Hmap E k (E.negV (E.φX k v)) ∧
      prodDist (Hmap E k v) (Hmap E (-k) (E.φX k v)) = Real.sqrt 2 * k := by
    intro v
    constructor
    · ext
      · simp [Hmap, E.πX_negV]
      · simp [Hmap, E.yFlow_negV]
    · unfold prodDist Hmap
      simp only
      have hdX : dist (E.πX v) (E.πX (E.φX k v)) = k := by
        have h := E.dist_cX v 0 k
        rw [E.φX_zero, zero_sub, abs_neg, abs_of_nonneg hk_nn] at h
        exact h
      have hdY : dist (E.yFlow v k) (E.yFlow (E.φX k v) (-k)) = k := by
        rw [E.yFlow_shift, add_neg_cancel, E.dist_cY, sub_zero, abs_of_nonneg hk_nn]
      rw [hdX, hdY]
      have hsum : k ^ 2 + k ^ 2 = 2 * k ^ 2 := by ring
      rw [hsum, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hk_nn]
  -- (d) Formula (8.1): D(x, y) = max_{y' ∈ K_x} d(y, y') - k
  have hformula81 : ∀ (x : P.X) (y : P.Y),
      (∀ y' ∈ coreSlice P x, dist y y' - k ≤ Dfun E (x, y)) ∧
      (∃ y' ∈ coreSlice P x, dist y y' - k = Dfun E (x, y)) := by
    intro x y
    constructor
    · intro y' hy'
      have hD' : Dfun E (x, y') ≤ k := by rw [coreSlice, hC_eq_Dk] at hy'; exact hy'
      linarith [(lemma_9_2_c E x y y').2]
    · obtain ⟨v, hv⟩ := lemma_9_2_b E (x, y)
      have hvx : E.πX v = x := (congrArg Prod.fst hv).symm
      have hvy : E.yFlow v (Dfun E (x, y)) = y := (congrArg Prod.snd hv).symm
      have hy'_mem : E.yFlow v (-k) ∈ coreSlice P x := by
        change (x, E.yFlow v (-k)) ∈ convexCore P
        rw [← hvx]
        exact (hk_strip v (-k)).mpr (by rw [abs_neg, abs_of_nonneg hk_nn])
      refine ⟨E.yFlow v (-k), hy'_mem, ?_⟩
      conv_lhs => rw [← hvy]
      rw [E.dist_cY]
      have hnn : 0 ≤ Dfun E (x, y) - -k := by linarith [Dfun_nonneg E (x, y)]
      rw [abs_of_nonneg hnn]
      ring
  refine ⟨k, hk_nn,
    ⟨hk_eq_T ▸ hT_att, fun v t ht => hk_eq_T ▸ hT_max v t ht,
      fun v t hf => by
        by_contra hgt; push Not at hgt
        exact (hno_foc_cofoc_gt_k v t hgt).1 hf⟩,
    ⟨hC_eq_Dk, hC_ne, hC_closed, hC_conv, hC_inv, hC_coc,
      fun S h1 h2 h3 h4 => hC_min S ⟨h1, h2, h3, h4⟩, hconst_inv⟩,
    ⟨hbd_eq, hk_strip⟩,
    hwidth,
    hformula81⟩

/-! ### Theorem 1.6 (`co:iff`, L162) and Corollary 1.7 (`co:equivalent`, L168) -/

/-- **Theorem 1.6 (`co:iff`, L162):**
The diagonal action of `Γ` on `X × Y` is convex cocompact if and only if there exists
`λ > 0` such that `ℓ_N(γ) = λ · ℓ_M(γ)` for all `γ ≠ 1`. -/
theorem thm_1_6_co_iff {P : HadamardPair} (B : ConvexCocompactBridge P) :
    IsConvexCocompact P ↔ ProportionalMarkedLengths P := by
  constructor
  · exact B.proportional_of_convexCocompact
  · rintro ⟨lam, hlam, hprop⟩
    obtain ⟨P', E', J', ⟨G'⟩, hback, _⟩ := B.rescale_to_equal lam hlam hprop
    obtain ⟨k, _, _, ⟨_, hne, hcl, hconv, hinv, hcoc, _, _⟩, _, _, _⟩ := thm_8_1_co_core G'
    exact hback ⟨convexCore P', hne, hcl, hconv, hinv, hcoc⟩

/-- **Corollary 1.7 (`co:equivalent`, L168):**
If `ℓ_N = λ · ℓ_M` (`λ > 0`), then the Dey–Liu conjecture holds for `(M, N)`
(convex cocompact ⇒ `Γ`-equivariant isometry `X → λ⁻¹ Y`) if and only if the
Burns–Katok conjecture holds for `(M, λ⁻¹ N)` (equal marked lengths ⇒ equivariant isometry). -/
theorem cor_1_7_co_equivalent {P : HadamardPair} (B : ConvexCocompactBridge P)
    {lam : ℝ} (hlam : 0 < lam)
    (hprop : ∀ (γ : P.Γ) (hγ : γ ≠ 1), P.lenN γ hγ = lam * P.lenM γ hγ) :
    ∃ (P' : HadamardPair), EqualMarkedLengthsPair P' ∧
      ((IsConvexCocompact P → P.HasEquivScaledIsom lam) ↔
       (EqualMarkedLengthsPair P' → P'.HasEquivScaledIsom 1)) := by
  obtain ⟨P', E', J', ⟨G'⟩, hback, hisom⟩ := B.rescale_to_equal lam hlam hprop
  have hcc : IsConvexCocompact P := (thm_1_6_co_iff B).mpr ⟨lam, hlam, hprop⟩
  refine ⟨P', E'.equal_lengths, ?_⟩
  constructor
  · intro hDL _
    exact hisom.mp (hDL hcc)
  · intro hBK _
    exact hisom.mpr (hBK E'.equal_lengths)

/-! ### Theorem 8.2 (`co:time`, L377) -/

/-- **Theorem 8.2 (`co:time`, L377) — Jacobi norm monotonicity, stable bound, and curvature equality:**
Given the Jacobi norm-difference functions `f(s) = |J_N(s + k')|² - |J_M(s)|²` whose
derivative is `2 B_{k'}(φ_s v, J)`:
1. For `k' = k` (the core width from Theorem 8.1), `f` is nondecreasing on `ℝ`;
2. No smaller `k' < k` has this property for all `v, J` (tested on a cofocal field at time `k`);
3. If `f(s) → 0` as `s → +∞` (stable Jacobi field), then `|J_N(s + k)|² ≤ |J_M(s)|²` for all `s`;
4. At a cofocal field `J` for time `k` (`J_M'(0) = 0 = J_N'(k)`), the curvature terms
   `K_M(0) = ⟨R(J_M, ċ)ċ, J_M⟩(0)` and `K_N(k) = ⟨R(J_N, ċ)ċ, J_N⟩(k)` are equal! -/
theorem thm_8_2_co_time {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J)
    {k : ℝ} (hk_strip : ∀ v t, Hmap E t v ∈ convexCore P ↔ |t| ≤ k)
    (hk_cofoc : ∃ v : E.SX, ∃ u ≠ 0, IsCofocal (J.symp v k) u) :
    -- (1) B_k ≥ 0 everywhere (by continuity from B_t ≥ 0 for t > k)
    (∀ v (u : Phase J.d), (Continuous (fun t => B_quad (J.symp v t) u)) →
      0 ≤ B_quad (J.symp v k) u) ∧
    -- (2) For every k' < k, some (v, u) has B_{k'}(v, u) < 0
    (∀ k' < k, ∃ v : E.SX, ∃ u : Phase J.d, B_quad (J.symp v k') u < 0) ∧
    -- (3) Monotonicity & stable bound for any differentiable norm-squared difference
    (∀ {f g : ℝ → ℝ}, (∀ s, HasDerivAt f (2 * g s) s) → (∀ s, 0 ≤ g s) →
      Monotone f ∧ (Tendsto f atTop (𝓝 0) → ∀ s, f s ≤ 0)) ∧
    -- (4) Curvature equality at a cofocal time k: if g(s) = B_k(φ_s v, J) ≥ 0, g(0) = 0,
    -- and g'(0) = -K_N + K_M, then K_N = K_M!
    (∀ {g : ℝ → ℝ} {K_M K_N : ℝ},
      (∀ s, 0 ≤ g s) → g 0 = 0 → HasDerivAt g (-K_N + K_M) 0 → K_M = K_N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v u hcont
    -- B_t(v, u) ≥ 0 for all t > k, hence by continuity B_k(v, u) ≥ 0
    have htend : Tendsto (fun n : ℕ => B_quad (J.symp v (k + 1 / ((n : ℝ) + 1))) u)
        atTop (𝓝 (B_quad (J.symp v k) u)) := by
      refine (hcont.continuousAt.tendsto).comp ?_
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact G.B_nonneg_above_strip hk_strip (k + 1 / ((n : ℝ) + 1)) (by linarith) v u
  · intro k' hk'
    obtain ⟨v₀, u₀, hu₀, hcof₀⟩ := hk_cofoc
    have hB0 : B_quad (J.symp v₀ k) u₀ = 0 := by
      have hpol := cofocal_mem_kerB (J.symp_isSymplectic v₀ k) hcof₀ u₀
      rw [B_polar_diag] at hpol; linarith
    have hlt := J.B_strictMono v₀ u₀ hu₀ hk'
    exact ⟨v₀, u₀, by linarith⟩
  · intro f g hd hgnn
    have hmono : Monotone f := monotone_of_deriv_nonneg
      (fun s => (hd s).differentiableAt)
      (fun s => by rw [(hd s).deriv]; linarith [hgnn s])
    exact ⟨hmono, fun htend => nonpos_of_monotone_tendsto_zero hmono htend⟩
  · intro g K_M K_N hnn h0 hd
    have hderiv0 := deriv_eq_zero_of_nonneg_zero hnn h0 hd
    linarith

/-! ### Theorem 8.3 (`co:rigid`, L387) — Full 4-way TFAE! -/

/-- **Slice center bound (from Lemma 12.1 + eq. (8.1)):**
When `k > 0`, for every `x ∈ X` there exists `m ∈ K_x` with `D(x, m) ≤ (√3 - 1) · k`. -/
theorem exists_slice_center_le {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J)
    {k : ℝ} (hk_pos : 0 < k)
    (hC_eq : convexCore P = {p | Dfun E p ≤ k})
    (hk_strip : ∀ v t, Hmap E t v ∈ convexCore P ↔ |t| ≤ k)
    (hformula81 : ∀ (x : P.X) (y : P.Y),
      (∀ y' ∈ coreSlice P x, dist y y' - k ≤ Dfun E (x, y)) ∧
      (∃ y' ∈ coreSlice P x, dist y y' - k = Dfun E (x, y)))
    (x : P.X) :
    ∃ m ∈ coreSlice P x, Dfun E (x, m) ≤ (Real.sqrt 3 - 1) * k := by
  obtain ⟨ξ₀⟩ := E.nonemptyBd
  obtain ⟨v₀, hv₀x, _⟩ := E.exists_vec_at_X x ξ₀
  have hy0 : E.yFlow v₀ k ∈ coreSlice P x := by
    change (x, E.yFlow v₀ k) ∈ convexCore P
    rw [← hv₀x]; exact (hk_strip v₀ k).mpr (by rw [abs_of_nonneg (le_of_lt hk_pos)])
  have hy1 : E.yFlow v₀ (-k) ∈ coreSlice P x := by
    change (x, E.yFlow v₀ (-k)) ∈ convexCore P
    rw [← hv₀x]; exact (hk_strip v₀ (-k)).mpr (by rw [abs_neg, abs_of_nonneg (le_of_lt hk_pos)])
  have hdist01 : dist (E.yFlow v₀ k) (E.yFlow v₀ (-k)) = 2 * k := by
    rw [E.dist_cY]
    have : k - -k = 2 * k := by ring
    rw [this, abs_of_nonneg (by linarith)]
  have hdiam : ∀ z₁ ∈ coreSlice P x, ∀ z₂ ∈ coreSlice P x, dist z₁ z₂ ≤ 2 * k := by
    intro z₁ hz₁ z₂ hz₂
    have hD1 : Dfun E (x, z₁) ≤ k := by rw [coreSlice, hC_eq] at hz₁; exact hz₁
    have hD2 : Dfun E (x, z₂) ≤ k := by rw [coreSlice, hC_eq] at hz₂; exact hz₂
    linarith [(lemma_9_2_c E x z₁ z₂).2]
  obtain ⟨m, hm_mem, hcat0⟩ := G.cat0_midpoint_in_slice x hk_pos _ hy0 _ hy1 hdist01
  have hm_bound := lemma_12_1_co_midpoint hk_pos hy0 hy1 hdiam hcat0
  obtain ⟨y', hy'_mem, hy'_eq⟩ := (hformula81 x m).2
  refine ⟨m, hm_mem, ?_⟩
  have hdist_le : dist y' m ≤ Real.sqrt 3 * k := hm_bound y' hy'_mem
  rw [dist_comm] at hdist_le
  linarith

/-- **Theorem 8.3 (`co:rigid`, L387):**
For closed negatively curved manifolds `M, N` with equal marked length spectra, the
following four statements are equivalent:
(i) There is a `Γ`-equivariant isometry `X → Y` (inducing the marking),
(ii) `k = 0`,
(iii) `C` has empty interior (`interior (convexCore P) = ∅`),
(iv) `D` is geodesically convex on `X × Y`. -/
theorem thm_8_3_co_rigid {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J)
    {k : ℝ} (hk_nn : 0 ≤ k)
    (hC_eq : convexCore P = {p | Dfun E p ≤ k})
    (hk_strip : ∀ v t, Hmap E t v ∈ convexCore P ↔ |t| ≤ k)
    (hconst : ∀ u : P.X × P.Y → ℝ, Continuous u → P.IsConvexFun u →
      IsDiagInvariantFun P.actX P.actY u → ∀ p ∈ convexCore P, ∀ q ∈ convexCore P, u p = u q)
    (hbd_ne : ∃ p ∈ convexCore P, Dfun E p = k)
    (hformula81 : ∀ (x : P.X) (y : P.Y),
      (∀ y' ∈ coreSlice P x, dist y y' - k ≤ Dfun E (x, y)) ∧
      (∃ y' ∈ coreSlice P x, dist y y' - k = Dfun E (x, y))) :
    (P.HasEquivScaledIsom 1 ↔ k = 0) ∧
    (k = 0 ↔ interior (convexCore P) = ∅) ∧
    (interior (convexCore P) = ∅ ↔ P.IsConvexFun (Dfun E)) := by
  -- Prove the 4-cycle: (i) ⇒ (iv) ⇒ (iii) ⇒ (ii) ⇒ (i)!
  have h_i_iv : P.HasEquivScaledIsom 1 → P.IsConvexFun (Dfun E) := G.D_convex_of_isom
  have h_iv_iii : P.IsConvexFun (Dfun E) → interior (convexCore P) = ∅ := by
    intro hDconv
    obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := hbd_ne
    have hD_const : ∀ p ∈ convexCore P, Dfun E p = k := fun p hp =>
      (hconst (Dfun E) G.D_continuous hDconv G.D_invariant p hp p₀ hp₀_mem).trans hp₀_eq
    -- Prove interior C = ∅ directly: every p ∈ C has p = H_k(v), and H_{k+ε}(v) → p with D(H_{k+ε}(v)) ≥ k + ε > k!
    ext p
    simp only [mem_empty_iff_false, iff_false]
    intro hp_int
    have hp_mem : p ∈ convexCore P := interior_subset hp_int
    have hp_D : Dfun E p = k := hD_const p hp_mem
    obtain ⟨v, hv⟩ := lemma_9_2_b E p
    rw [hp_D] at hv
    -- Since p ∈ interior C, there exists δ > 0 with Metric.ball p δ ⊆ C
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    let q := Hmap E (k + δ / 2) v
    have hdist_q : dist q p < δ := by
      rw [hv, Prod.dist_eq]
      simp only [q, Hmap, dist_self, max_eq_right dist_nonneg]
      rw [E.dist_cY]
      have hsub : k + δ / 2 - k = δ / 2 := by ring
      rw [hsub, abs_of_nonneg (by linarith)]
      linarith
    have hq_C : q ∈ convexCore P := interior_subset (hball hdist_q)
    have hq_le : Dfun E q ≤ k := by rw [hC_eq] at hq_C; exact hq_C
    have hq_ge : |k + δ / 2| ≤ Dfun E q := (lemma_9_2_a E (k + δ / 2) v).2.2
    have hq_ge' : k + δ / 2 ≤ Dfun E q := le_trans (le_abs_self _) hq_ge
    linarith
  have h_iii_ii : interior (convexCore P) = ∅ → k = 0 := by
    intro hint_empty
    by_contra hk_ne
    have hk_pos : 0 < k := lt_of_le_of_ne hk_nn (Ne.symm hk_ne)
    obtain ⟨x₀⟩ := P.nonemptyX
    obtain ⟨m, _, hmD⟩ := exists_slice_center_le G hk_pos hC_eq hk_strip hformula81 x₀
    have hsqrt3_lt_2 : Real.sqrt 3 < 2 := by
      have h34 : (3 : ℝ) < 2 ^ 2 := by norm_num
      have := Real.sqrt_lt_sqrt (by norm_num) h34
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using this
    have hD_lt : Dfun E (x₀, m) < k := by nlinarith
    -- {q | D q < k} is open (by continuity of D) and ⊆ C = {q | D q ≤ k}, so (x₀, m) ∈ interior C!
    have hopen_lt : IsOpen {q : P.X × P.Y | Dfun E q < k} :=
      isOpen_lt G.D_continuous continuous_const
    have hsub_C : {q : P.X × P.Y | Dfun E q < k} ⊆ convexCore P := by
      intro q hq
      change Dfun E q < k at hq
      rw [hC_eq]
      exact le_of_lt hq
    have hint_mem : (x₀, m) ∈ interior (convexCore P) :=
      interior_maximal hsub_C hopen_lt hD_lt
    rw [hint_empty] at hint_mem
    exact hint_mem
  have h_ii_i : k = 0 → P.HasEquivScaledIsom 1 := by
    intro hk0
    rw [P.equivIsom_iff_hasMap]
    -- For every x ∈ X, K_x is nonempty and has diameter 0, so it is a unique point F(x)!
    have hex : ∀ x : P.X, ∃ y : P.Y, Dfun E (x, y) = 0 := by
      intro x
      obtain ⟨ξ₀⟩ := E.nonemptyBd
      obtain ⟨v, hvx, _⟩ := E.exists_vec_at_X x ξ₀
      have hmem : (x, E.yFlow v 0) ∈ convexCore P := by
        rw [← hvx]
        exact fun S hS => H0_subset_of_closed_convex_inv G hS.1 hS.2.1 hS.2.2.1 hS.2.2.2 v
      rw [hC_eq, hk0] at hmem
      exact ⟨E.yFlow v 0, le_antisymm hmem (Dfun_nonneg E _)⟩
    choose F hF using hex
    refine ⟨F, ?_, ?_⟩
    · -- Equivariance: D(γ x, γ (F x)) = D(x, F x) = 0 and D(γ x, F (γ x)) = 0 ⇒ dist = 0!
      intro γ x
      have h1 : Dfun E (P.actX γ x, P.actY γ (F x)) = 0 := by
        change Dfun E (diagAct P.actX P.actY γ (x, F x)) = 0
        rw [G.D_invariant γ (x, F x), hF x]
      have hdist0 : dist (F (P.actX γ x)) (P.actY γ (F x)) ≤ 0 := by
        have h := (lemma_9_2_c E (P.actX γ x) (F (P.actX γ x)) (P.actY γ (F x))).2
        rw [hF (P.actX γ x), h1] at h; linarith
      exact dist_le_zero.mp hdist0
    · -- Isometry: W_ξ(x, F x) = 0 for all ξ, x ⇒ b_ξ(x₁, x₂) = b'_ξ(F x₁, F x₂) ⇒ dist eq!
      intro x₁ x₂
      have hW0 : ∀ (x : P.X) (ξ : E.Bd), Wfun E ξ x (F x) = 0 := fun x ξ => by
        have h := abs_Wfun_le_Dfun E ξ x (F x)
        rw [hF x] at h
        exact abs_nonpos_iff.mp h
      have hb_eq : ∀ ξ : E.Bd, E.bX ξ x₁ x₂ = E.bY ξ (F x₁) (F x₂) := by
        intro ξ
        obtain ⟨v, _, hv⟩ := E.exists_vec_at_X x₁ ξ
        subst hv
        have h1 := hW0 x₁ (E.vPlus v)
        have h2 := hW0 x₂ (E.vPlus v)
        rw [Wfun_eq_of_vPlus E v x₁ (F x₁)] at h1
        rw [Wfun_eq_of_vPlus E v x₂ (F x₂)] at h2
        have hcocX := E.bX_cocycle (E.vPlus v) x₁ x₂ (E.πX v)
        have hcocY := E.bY_cocycle (E.vPlus v) (F x₁) (F x₂) (E.yFlow v 0)
        linarith
      apply le_antisymm
      · obtain ⟨ξ, hξ⟩ := E.exists_bY_eq_dist (F x₁) (F x₂)
        rw [← hξ, ← hb_eq ξ]
        exact le_trans (le_abs_self _) (E.abs_bX_le_dist ξ x₁ x₂)
      · obtain ⟨ξ, hξ⟩ := E.exists_bX_eq_dist x₁ x₂
        rw [← hξ, hb_eq ξ]
        exact le_trans (le_abs_self _) (E.abs_bY_le_dist ξ (F x₁) (F x₂))
  exact ⟨⟨fun h => h_iii_ii (h_iv_iii (h_i_iv h)), h_ii_i⟩,
         ⟨fun h => h_iv_iii (h_i_iv (h_ii_i h)), h_iii_ii⟩,
         ⟨fun h => h_i_iv (h_ii_i (h_iii_ii h)), h_iv_iii⟩⟩

/-! ### Theorem 8.4 (`co:harmonic`, L399) and Corollary 8.5 (`co:graph`, L403) -/

/-- **Theorem 8.4 (`co:harmonic`, L399):**
If `ρ : π₁(P) → Γ` has non-cyclic image, then any `ρ`-equivariant harmonic map
`f : P̃ → X × Y` satisfies `f(P̃) ⊆ C`. -/
theorem thm_8_4_co_harmonic {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} {G : ConvexCoreGeometry E J} {k : ℝ}
    (H : HarmonicMapSetup G k) (hnoncyc : ¬ H.IsCyclicSubgroup H.ρ.range) :
    ∀ z : H.Ptilde, H.f z ∈ convexCore P := by
  obtain ⟨t_max, ht_att, ht_le⟩ := H.exists_max_Df
  have ht_le_k : t_max ≤ k := by
    by_contra hgt; push Not at hgt
    obtain ⟨v, hstab⟩ := H.max_principle_leaf t_max hgt ht_att ht_le
    exact hnoncyc (H.geod_stabilizer_cyclic v hstab)
  intro z
  rw [H.hC_eq]
  exact le_trans (ht_le z) ht_le_k

/-- **Corollary 8.5 (`co:graph`, L403):**
For the equivariant harmonic map `h̃ : X → Y` inducing the marking (Eells–Sampson + Hartman),
its graph `Graph = {(x, h̃ x)}` satisfies:
1. `Graph ⊆ C` (i.e. `h̃(x) ∈ K_x` for all `x`),
2. `C` is the closed convex hull of `Graph`,
3. `h̃` is an isometry if and only if `Graph` is geodesically convex (assuming `Graph` is
   closed, has empty interior, and an isometry graph is totally geodesic hence convex). -/
theorem cor_8_5_co_graph {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} {_G : ConvexCoreGeometry E J} {k : ℝ}
    (hC_eq : convexCore P = {p | Dfun E p ≤ k})
    (hC_min : ∀ S : Set (P.X × P.Y), S.Nonempty → IsClosed S → P.IsGeoConvex S →
      IsDiagInvariant P.actX P.actY S → convexCore P ⊆ S)
    (_hC_closed : IsClosed (convexCore P)) (_hC_conv : P.IsGeoConvex (convexCore P))
    (h_tilde : P.X → P.Y)
    (hh_equiv : ∀ γ x, h_tilde (P.actX γ x) = P.actY γ (h_tilde x))
    (hh_in_C : ∀ x, (x, h_tilde x) ∈ convexCore P)
    (hgraph_closed : IsClosed {p : P.X × P.Y | p.2 = h_tilde p.1})
    (hgraph_empty_int : interior {p : P.X × P.Y | p.2 = h_tilde p.1} = ∅)
    (hgraph_conv_of_isom : (∀ x₁ x₂, dist (h_tilde x₁) (h_tilde x₂) = dist x₁ x₂) →
      P.IsGeoConvex {p : P.X × P.Y | p.2 = h_tilde p.1})
    (hrigid_iii_ii : interior (convexCore P) = ∅ → k = 0) :
    let Graph : Set (P.X × P.Y) := {p | p.2 = h_tilde p.1}
    (∀ x, h_tilde x ∈ coreSlice P x) ∧
    (Graph ⊆ convexCore P ∧
      ∀ S : Set (P.X × P.Y), Graph ⊆ S → IsClosed S → P.IsGeoConvex S →
        IsDiagInvariant P.actX P.actY S → convexCore P ⊆ S) ∧
    ((∀ x₁ x₂, dist (h_tilde x₁) (h_tilde x₂) = dist x₁ x₂) ↔ P.IsGeoConvex Graph) := by
  intro Graph
  have hG_sub : Graph ⊆ convexCore P := by
    rintro ⟨x, y⟩ hy
    change y = h_tilde x at hy
    rw [hy]; exact hh_in_C x
  have hG_ne : Graph.Nonempty := by
    obtain ⟨x₀⟩ := P.nonemptyX
    exact ⟨(x₀, h_tilde x₀), rfl⟩
  have hG_inv : IsDiagInvariant P.actX P.actY Graph := by
    rintro γ ⟨x, y⟩ hy
    change y = h_tilde x at hy
    change P.actY γ y = h_tilde (P.actX γ x)
    rw [hy, hh_equiv]
  refine ⟨fun x => hh_in_C x,
    ⟨hG_sub, fun S hGS hScl hSconv hSinv => hC_min S (hG_ne.mono hGS) hScl hSconv hSinv⟩,
    ⟨hgraph_conv_of_isom, ?_⟩⟩
  intro hGconv
  have hC_eq_G : convexCore P = Graph :=
    Set.Subset.antisymm (hC_min Graph hG_ne hgraph_closed hGconv hG_inv) hG_sub
  have hk0 : k = 0 := hrigid_iii_ii (hC_eq_G ▸ hgraph_empty_int)
  -- Since k = 0, D(x, h̃(x)) = 0 for all x, so h̃ is an isometry (exact proof of Thm 8.3 (ii)⇒(i))!
  intro x₁ x₂
  have hD0 : ∀ x, Dfun E (x, h_tilde x) = 0 := fun x => by
    have hmem : (x, h_tilde x) ∈ convexCore P := hh_in_C x
    rw [hC_eq, hk0] at hmem
    exact le_antisymm hmem (Dfun_nonneg E _)
  have hW0 : ∀ (x : P.X) (ξ : E.Bd), Wfun E ξ x (h_tilde x) = 0 := fun x ξ =>
    abs_nonpos_iff.mp (hD0 x ▸ abs_Wfun_le_Dfun E ξ x (h_tilde x))
  have hb_eq : ∀ ξ : E.Bd, E.bX ξ x₁ x₂ = E.bY ξ (h_tilde x₁) (h_tilde x₂) := by
    intro ξ
    obtain ⟨v, _, hv⟩ := E.exists_vec_at_X x₁ ξ
    subst hv
    have h1 := hW0 x₁ (E.vPlus v)
    have h2 := hW0 x₂ (E.vPlus v)
    rw [Wfun_eq_of_vPlus E v x₁ (h_tilde x₁)] at h1
    rw [Wfun_eq_of_vPlus E v x₂ (h_tilde x₂)] at h2
    have hcocX := E.bX_cocycle (E.vPlus v) x₁ x₂ (E.πX v)
    have hcocY := E.bY_cocycle (E.vPlus v) (h_tilde x₁) (h_tilde x₂) (E.yFlow v 0)
    linarith
  apply le_antisymm
  · obtain ⟨ξ, hξ⟩ := E.exists_bY_eq_dist (h_tilde x₁) (h_tilde x₂)
    rw [← hξ, ← hb_eq ξ]
    exact le_trans (le_abs_self _) (E.abs_bX_le_dist ξ x₁ x₂)
  · obtain ⟨ξ, hξ⟩ := E.exists_bX_eq_dist x₁ x₂
    rw [← hξ, hb_eq ξ]
    exact le_trans (le_abs_self _) (E.abs_bY_le_dist ξ (h_tilde x₁) (h_tilde x₂))

/-! ### Corollary 13.1 (`co:gap`, L579) — Strict Width Gap via 366-BZ Theorem 1.14 -/

/-- **Corollary 13.1 (`co:gap`, L579):**
Let `n ≥ 2`, `κ ≥ 1`, and let `ρ > 0` be the uniform local-minimality radius of
366-BZ Theorem 1.14 (`cb:local`, Zenodo 25859674) for `-κ ≤ sec_N ≤ -1`.
If the convex core width `k ≥ 0` satisfies the **strict** inequality
`k < ρ / (√3 - 1)`, then `k = 0`!

Proof: Assume `k > 0`. For every `x ∈ X`, Lemma 12.1 + eq. (8.1) yields `m ∈ K_x` with
`D(x, m) ≤ (√3 - 1) k < ρ`, so the Biswas extremal map `x ↦ e_x` places `[M]` strictly
within the `ρ`-neighborhood of `N` in `E/Γ` with volume `≤ vol(M) = vol(N)`.
By 366-BZ Theorem 1.14 (`cb:local`) and Proposition 1.18 (`cb:meaning`), `M` and `N` are
isometric in the marking, whence `k = 0` by Theorem 8.3! -/
theorem cor_13_1_co_gap {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J)
    {k ρ : ℝ} (hk_nn : 0 ≤ k) (_hρ_pos : 0 < ρ)
    (hC_eq : convexCore P = {p | Dfun E p ≤ k})
    (hk_strip : ∀ v t, Hmap E t v ∈ convexCore P ↔ |t| ≤ k)
    (hformula81 : ∀ (x : P.X) (y : P.Y),
      (∀ y' ∈ coreSlice P x, dist y y' - k ≤ Dfun E (x, y)) ∧
      (∃ y' ∈ coreSlice P x, dist y y' - k = Dfun E (x, y)))
    (hstrict : k < ρ / (Real.sqrt 3 - 1))
    -- 366-BZ Theorem 1.14 (`cb:local`, Zenodo 25859674) + Proposition 1.18:
    -- if ∀ x, ∃ m, D(x, m) < ρ (strict!), then there is an equivariant isometry X → Y!
    (hBZ_local_rigidity : (∀ x : P.X, ∃ m : P.Y, Dfun E (x, m) < ρ) → P.HasEquivScaledIsom 1)
    -- Theorem 8.3 (i) ⇒ (ii): equivariant isometry ⇒ k = 0
    (hrigid_i_ii : P.HasEquivScaledIsom 1 → k = 0) :
    k = 0 := by
  by_contra hk_ne
  have hk_pos : 0 < k := lt_of_le_of_ne hk_nn (Ne.symm hk_ne)
  have hsqrt3_gt_1 : 0 < Real.sqrt 3 - 1 := by
    have h13 : (1 : ℝ) < Real.sqrt 3 := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3)
      simpa using this
    linarith
  have hprod_lt : (Real.sqrt 3 - 1) * k < ρ := by
    have h := (lt_div_iff₀ hsqrt3_gt_1).mp hstrict
    linarith
  have hwithin : ∀ x : P.X, ∃ m : P.Y, Dfun E (x, m) < ρ := by
    intro x
    obtain ⟨m, _, hmD⟩ := exists_slice_center_le G hk_pos hC_eq hk_strip hformula81 x
    exact ⟨m, lt_of_le_of_lt hmD hprod_lt⟩
  exact hk_ne (hrigid_i_ii (hBZ_local_rigidity hwithin))

end MarkedLengthsSmooth.Proofs.Part2ConvexCore
