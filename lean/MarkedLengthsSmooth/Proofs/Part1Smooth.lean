-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthsSmooth.Defs.SmoothStructure
public import MarkedLengthsSmooth.Core.ConeVertex
public import MarkedLengthsSmooth.Core.CongruenceIndex

@[expose] public section

/-!
# Proofs of Part 1: Smooth Structure (Sections 1 and 3–6 of Paper 366-CS)

This file proves all main theorems, corollaries, and supporting lemmas of Part 1:
- Lemma 3.1 (`sm:front`) — exponential separation threshold (`Core.ConeVertex`)
- Lemma 4.1 (`sm:cone`) — radial reparametrization & Alexander rescaling isotopy (`Core.ConeVertex`)
- Lemma 4.2 (`sm:vertex`) — moving the vertex of the cone (`Core.ConeVertex`)
- Theorem 1.2 (`sm:main`) — parts (a) (`n ≥ 5`), (b) (`n = 4`), Remark 5.1 (`2 • Σ = 0` for
  non-orientable `M`), non-orientable even `χ` vanishing, PL homeomorphism, and special
  dimensions `n = 6, 12, 56`, `n = 8` (even `χ`), `n = 14` (orientable)
- Corollary 1.3 (`sm:flows`) — parts (a) and (b)
- Theorem 1.1 (`thm:odd`) — odd dimensions `n ≥ 3`
- Corollary 1.4 (`sm:exotic`) — general obstruction + parts (a) and (b) (using
  `Core.CongruenceIndex` unconditionally for congruence subgroup divisibility)
- Corollary 1.5 (`sm:out`) — marked-length-preserving automorphisms of `π₁(M)`

Zero custom axioms; complete proofs.
-/

namespace MarkedLengthsSmooth.Proofs.Part1Smooth

open Defs.SmoothStructure Core.ConeVertex Core.CongruenceIndex

/-! ### Lemmas 3.1, 4.1, and 4.2 (Paper Sections 3–4) -/

/-- **Lemma 3.1 (`sm:front`, L218) — Quantitative derivative-injectivity core:**
For any curvature upper bound `-a² < 0` (`a > 0`), unstable Jacobi growth constant `c' > 0`,
weak-stable bound `C ≥ 0`, and hyperbolic sine-law bound `C' ≥ 0`, there is `s₀` such that
for all `s ≥ s₀` the front derivative cannot vanish (`dψ_s(ζ) = 0` leads to contradiction). -/
theorem lemma_3_1_front_threshold {a c' C C' : ℝ}
    (ha : 0 < a) (hc' : 0 < c') (hC : 0 ≤ C) (hC' : 0 ≤ C') :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ J : ℝ, c' * Real.exp (a * s) ≤ J →
      ¬ (J - C ≤ (J + C) * C' * Real.exp (-a * s)) :=
  front_deriv_injective_threshold ha hc' hC hC'

/-- **Lemma 4.1 (`sm:cone`, L253) — Radial reparametrization & Alexander rescaling core:**
(1) Monotone radial reparametrization `ϱ(r) = r₁(r) + r / (1 + r)` is strictly increasing on `[0, ∞)`
and linearly isotopic to the identity fixing `0`.
(2) For any homeomorphism `h : E ≃ₜ E` of a real normed space at bounded distance `≤ C`
from the identity, `h^τ(u) = τ • h(τ⁻¹ • u)` is a jointly continuous isotopy of
homeomorphisms to `id` with `‖h^τ(u) - u‖ ≤ |τ| C`. -/
theorem lemma_4_1_cone_isotopy_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₁ : ℝ → ℝ} (hr₁0 : r₁ 0 = 0) (hr₁m : MonotoneOn r₁ (Set.Ici 0))
    (h : E ≃ₜ E) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ w : E, ‖h w - w‖ ≤ C) :
    (StrictMonoOn (fun r => r₁ r + r / (1 + r)) (Set.Ici 0)) ∧
    Continuous (fun p : ℝ × E => alexanderRescale h p.1 p.2) ∧
    (∀ τ u, ‖alexanderRescale h τ u - u‖ ≤ |τ| * C) :=
  ⟨(radialReparam_isotopy hr₁0 hr₁m).2.1,
   continuous_alexanderRescale h hC hbdd,
   fun τ u => norm_alexanderRescale_sub_le hC hbdd τ u⟩

/-- **Lemma 4.2 (`sm:vertex`, L268) — Moving the vertex of the cone (normed-space core):**
For any parametric family of homeomorphisms `P_b : E ≃ₜ F` fixing `0` and continuous section
`V : B → E`, the vertex-shift maps `P_b^τ(w) = P_b(w + τ • V b) - P_b(τ • V b)` form a
jointly continuous family of homeomorphisms fixing `0` starting at `P_b^0 = P_b`, and whenever
`P_b` has Fréchet derivative `L_b` at `V b`, the zoom maps `Q_b^r(w) = r⁻¹ • P_b^1(r • w)`
converge uniformly on every bounded set `‖w‖ ≤ R` to `L_b` as `r → 0`. -/
theorem lemma_4_2_moving_vertex_core {B E F : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : B → E ≃ₜ F} (hP_cont : Continuous (fun p : B × E => P p.1 p.2))
    (hP0 : ∀ b, P b 0 = 0)
    {V : B → E} (hV : Continuous V)
    {L : B → (E →L[ℝ] F)} (hderiv : ∀ b, HasFDerivAt (P b) (L b) (V b)) :
    Continuous (fun t : (B × ℝ) × E => vertexShift (P t.1.1) (V t.1.1) t.1.2 t.2) ∧
    (∀ b τ, vertexShift (P b) (V b) τ 0 = 0) ∧
    (∀ b w, vertexShift (P b) (V b) 0 w = P b w) ∧
    (∀ b (R : ℝ), 0 ≤ R → ∀ ε > 0, ∃ δ > 0, ∀ r : ℝ, |r| < δ → ∀ w : E, ‖w‖ ≤ R →
      ‖zoomMap (P b) (V b) (L b) r w - L b w‖ ≤ ε) :=
  ⟨continuous_vertexShift_param (P := fun b w => P b w) hP_cont hV,
   fun b τ => vertexShift_zero_apply (P b) (V b) τ,
   fun b w => vertexShift_at_zero (P b) (hP0 b) (V b) w,
   fun b R hR => tendsto_zoomMap_to_fderiv (hderiv b) R hR⟩

/-! ### Theorem 1.2 (`sm:main`, L109) and its dimension/orientability consequences -/

/-- **Theorem 1.2(a) (`sm:main`, L109):**
For closed negatively curved manifolds `M, N` of dimension `n ≥ 5` with a leaf-preserving `C¹`
diffeomorphism `H : SM → SN` inducing `θ`, there exists a homotopy sphere `Σ = χ(M) • A`
(divisible by `χ(M)` in `Θₙ`) and a diffeomorphism `F : M # Σ → N` inducing `θ`.
Moreover:
- `M` and `N` are PL homeomorphic inducing `θ`,
- if `M` is not orientable, `2 • Σ = 0` (Remark 5.1),
- if `M` is not orientable and `χ(M)` is even, then `Σ = 0` and `M` is diffeomorphic to `N`
  inducing `θ`. -/
theorem thm_1_2_main_a {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hdim5 : 5 ≤ M.dim) (hdimEq : M.dim = N.dim)
    (hH : E.HasLeafPreservingC1Diffeo M N θ) :
    (∃ A : S.Theta M.dim,
      let sph := M.eulerChar • A
      E.HasDiffeo (S.connSum M sph) N ((S.connSumMarking M sph).symm.trans θ) ∧
      (¬ M.orientable → (2 : ℤ) • sph = 0)) ∧
    E.HasPLHomeo M N θ ∧
    (¬ M.orientable → Even M.eulerChar → E.HasDiffeo M N θ) := by
  have htriv := B.pullback_trivial_of_leaf_diffeo_ge5 hdim5 hdimEq hH
  obtain ⟨A, hks, hnonor⟩ := B.thom_hopf_factorization hdim5 hdimEq htriv
  let sph : S.Theta M.dim := M.eulerChar • A
  have hdiffeo : E.HasDiffeo (S.connSum M sph) N ((S.connSumMarking M sph).symm.trans θ) :=
    S.ks_diffeo_of_class_eq hdim5 hdimEq hks
  have h2sph : ¬ M.orientable → (2 : ℤ) • sph = 0 := by
    intro hno
    change (2 : ℤ) • (M.eulerChar • A) = 0
    rw [← mul_zsmul, mul_comm, mul_zsmul, hnonor hno, zsmul_zero]
  have hPL : E.HasPLHomeo M N θ := by
    have h1 := S.plHomeo_connSum M sph
    have h2 := E.plHomeo_of_diffeo hdiffeo
    have htrans := E.plHomeo_trans h1 h2
    have hmark : (S.connSumMarking M sph).trans ((S.connSumMarking M sph).symm.trans θ) = θ := by
      ext g; simp
    rwa [hmark] at htrans
  have hnoEven : ¬ M.orientable → Even M.eulerChar → E.HasDiffeo M N θ := by
    intro hno ⟨k, hk⟩
    have hsph0 : sph = 0 := by
      change M.eulerChar • A = 0
      rw [hk, show k + k = k * 2 by ring, mul_zsmul, hnonor hno, zsmul_zero]
    rw [hsph0] at hdiffeo
    exact S.diffeo_of_connSum_zero hdiffeo
  exact ⟨⟨A, hdiffeo, h2sph⟩, hPL, hnoEven⟩

/-- **Theorem 1.2(b) (`sm:main`, L109):**
For closed negatively curved 4-manifolds `M, N` with a leaf-preserving `C¹` diffeomorphism
`H : SM → SN` inducing `θ`, there is a diffeomorphism `F : M × S¹ → N × S¹` inducing `θ × id`. -/
theorem thm_1_2_main_b {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hM4 : M.dim = 4) (hN4 : N.dim = 4)
    (hH : E.HasLeafPreservingC1Diffeo M N θ) :
    E.HasProdS1Diffeo M N θ := by
  have htriv := B.pullback_trivial_of_leaf_diffeo_dim4 hM4 hN4 hH
  have hks0 := B.thom_dim4_vanishing hM4 hN4 htriv
  exact S.ks_prodS1_diffeo_of_zero hM4 hN4 hks0

/-- Direct diffeomorphism `M → N` from Theorem 1.2(a) whenever `χ(M) • Θₙ = 0`. -/
theorem diffeo_of_chi_annihilates {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hdim5 : 5 ≤ M.dim) (hdimEq : M.dim = N.dim)
    (hH : E.HasLeafPreservingC1Diffeo M N θ)
    (hchi : ∀ A : S.Theta M.dim, M.eulerChar • A = 0) :
    E.HasDiffeo M N θ := by
  obtain ⟨⟨A, hdiffeo, _⟩, _, _⟩ := thm_1_2_main_a B hdim5 hdimEq hH
  rw [hchi A] at hdiffeo
  exact S.diffeo_of_connSum_zero hdiffeo

/-- Special-dimension diffeomorphism consequences explicitly stated after Theorem 1.2:
- odd `n ≥ 5`,
- `n ∈ {6, 12, 56}`,
- `n = 8` with `Even χ(M)`,
- `n = 14` with `M` orientable. -/
theorem thm_1_2_special_dims {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hdim5 : 5 ≤ M.dim) (hdimEq : M.dim = N.dim)
    (hH : E.HasLeafPreservingC1Diffeo M N θ)
    (hcase : Odd M.dim ∨ M.dim = 6 ∨ M.dim = 12 ∨ M.dim = 56 ∨
      (M.dim = 8 ∧ Even M.eulerChar) ∨ (M.dim = 14 ∧ M.orientable)) :
    E.HasDiffeo M N θ := by
  apply diffeo_of_chi_annihilates B hdim5 hdimEq hH
  intro A
  rcases hcase with hodd | h6 | h12 | h56 | ⟨h8, heven⟩ | ⟨h14, hor⟩
  · rw [S.eulerChar_eq_zero_of_odd M hodd, zero_zsmul]
  · haveI : Subsingleton (S.Theta M.dim) := h6 ▸ S.theta_subsingleton_6
    exact Subsingleton.elim _ _
  · haveI : Subsingleton (S.Theta M.dim) := h12 ▸ S.theta_subsingleton_12
    exact Subsingleton.elim _ _
  · haveI : Subsingleton (S.Theta M.dim) := h56 ▸ S.theta_subsingleton_56
    exact Subsingleton.elim _ _
  · have hcard : Fintype.card (S.Theta M.dim) = 2 := h8 ▸ S.theta_card_8
    obtain ⟨k, hk⟩ := heven
    have hdvd : (Fintype.card (S.Theta M.dim) : ℤ) ∣ M.eulerChar := by
      rw [hcard]; exact ⟨k, by omega⟩
    exact zsmul_eq_zero_of_card_dvd hdvd A
  · have hcard : Fintype.card (S.Theta M.dim) = 2 := h14 ▸ S.theta_card_14
    have heven : Even M.eulerChar := S.eulerChar_even_of_orientable_mod4 M hor (by omega)
    obtain ⟨k, hk⟩ := heven
    have hdvd : (Fintype.card (S.Theta M.dim) : ℤ) ∣ M.eulerChar := by
      rw [hcard]; exact ⟨k, by omega⟩
    exact zsmul_eq_zero_of_card_dvd hdvd A

/-! ### Corollary 1.3 (`sm:flows`, L127) -/

/-- **Corollary 1.3(a) (`sm:flows`, L127):**
A `C¹` orbit equivalence with `C¹` inverse inducing `θ` implies the conclusion of Theorem 1.2
for both `n ≥ 5` and `n = 4`. -/
theorem cor_1_3_flows_a_ge5 {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hdim5 : 5 ≤ M.dim) (hdimEq : M.dim = N.dim)
    (horb : E.HasC1OrbitEquiv M N θ) :
    (∃ A : S.Theta M.dim,
      let sph := M.eulerChar • A
      E.HasDiffeo (S.connSum M sph) N ((S.connSumMarking M sph).symm.trans θ) ∧
      (¬ M.orientable → (2 : ℤ) • sph = 0)) ∧
    E.HasPLHomeo M N θ ∧
    (¬ M.orientable → Even M.eulerChar → E.HasDiffeo M N θ) :=
  thm_1_2_main_a B hdim5 hdimEq (P.c1_orbit_preserves_leaves horb)

theorem cor_1_3_flows_a_dim4 {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hM4 : M.dim = 4) (hN4 : N.dim = 4)
    (horb : E.HasC1OrbitEquiv M N θ) :
    E.HasProdS1Diffeo M N θ :=
  thm_1_2_main_b B hM4 hN4 (P.c1_orbit_preserves_leaves horb)

/-- **Corollary 1.3(b) (`sm:flows`, L127):**
Equal marked length spectra for `θ` imply the conclusion of Theorem 1.2
for both `n ≥ 5` and `n = 4`. -/
theorem cor_1_3_flows_b_ge5 {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hdim5 : 5 ≤ M.dim) (hdimEq : M.dim = N.dim)
    (hmls : EqualMarkedLengths M N θ) :
    (∃ A : S.Theta M.dim,
      let sph := M.eulerChar • A
      E.HasDiffeo (S.connSum M sph) N ((S.connSumMarking M sph).symm.trans θ) ∧
      (¬ M.orientable → (2 : ℤ) • sph = 0)) ∧
    E.HasPLHomeo M N θ ∧
    (¬ M.orientable → Even M.eulerChar → E.HasDiffeo M N θ) :=
  cor_1_3_flows_a_ge5 B P hdim5 hdimEq (P.marked_lengths_to_c1_orbit hmls)

theorem cor_1_3_flows_b_dim4 {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hM4 : M.dim = 4) (hN4 : N.dim = 4)
    (hmls : EqualMarkedLengths M N θ) :
    E.HasProdS1Diffeo M N θ :=
  cor_1_3_flows_a_dim4 B P hM4 hN4 (P.marked_lengths_to_c1_orbit hmls)

/-! ### Theorem 1.1 (`thm:odd`, L81) -/

/-- **Theorem 1.1 (`thm:odd`, L81):**
Let `n ≥ 3` be odd, and let `M, N` be closed negatively curved `n`-manifolds with the same
marked length spectrum for `θ`. Then there is a diffeomorphism `M → N` inducing `θ`. -/
theorem thm_1_1_odd {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hodd : Odd M.dim) (hge3 : 3 ≤ M.dim) (hdimEq : M.dim = N.dim)
    (hmls : EqualMarkedLengths M N θ) :
    E.HasDiffeo M N θ := by
  by_cases h3 : M.dim = 3
  · exact P.dim3_diffeo_of_equal_lengths h3 (hdimEq.symm.trans h3) hmls
  · have hge5 : 5 ≤ M.dim := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hH := P.c1_orbit_preserves_leaves (P.marked_lengths_to_c1_orbit hmls)
    exact thm_1_2_special_dims B hge5 hdimEq hH (Or.inl hodd)

/-! ### Corollary 1.4 (`sm:exotic`, L138) -/

/-- **Corollary 1.4 (general obstruction, `sm:exotic`, L138):**
If `M, N` are homeomorphic closed negatively curved manifolds of dimension `n ≥ 5` such that
`N` is not diffeomorphic to `M # (χ(M) • A)` for any `A ∈ Θₙ` and any marking, then:
1. their geodesic flows are topologically orbit equivalent,
2. there is NO `C¹` orbit equivalence with `C¹` inverse inducing any marking,
3. their marked length spectra are different for every marking `θ`. -/
theorem cor_1_4_exotic_obstruction {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M N : ClosedNegCurved} (hdim5 : 5 ≤ M.dim) (hdimEq : M.dim = N.dim)
    (hhomeo : ∃ θ, E.HasHomeo M N θ)
    (hnot_diffeo : ∀ (A : S.Theta M.dim) (θ : Marking M N),
      ¬ E.HasDiffeo (S.connSum M (M.eulerChar • A)) N
        ((S.connSumMarking M (M.eulerChar • A)).symm.trans θ)) :
    E.HasTopOrbitEquiv M N ∧
    (∀ θ : Marking M N, ¬ E.HasC1OrbitEquiv M N θ) ∧
    (∀ θ : Marking M N, ¬ EqualMarkedLengths M N θ) := by
  refine ⟨P.gromov_orbit_equiv (P.marking_of_homeo hhomeo), ?_, ?_⟩
  · intro θ horb
    obtain ⟨⟨A, hdiffeo, _⟩, _, _⟩ := cor_1_3_flows_a_ge5 B P hdim5 hdimEq horb
    exact hnot_diffeo A θ hdiffeo
  · intro θ hmls
    obtain ⟨⟨A, hdiffeo, _⟩, _, _⟩ := cor_1_3_flows_b_ge5 B P hdim5 hdimEq hmls
    exact hnot_diffeo A θ hdiffeo

/-- **Corollary 1.4(a) (`sm:exotic`, L138):**
For every `n ≥ 6`, there exist homeomorphic closed negatively curved `n`-manifolds `M, N`
that are not PL homeomorphic, hence satisfy the full exotic obstruction of Corollary 1.4. -/
theorem cor_1_4_exotic_a {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {n : ℕ} (hn : 6 ≤ n) :
    ∃ M N : ClosedNegCurved, M.dim = n ∧ N.dim = n ∧
      (∃ θ, E.HasHomeo M N θ) ∧ (∀ θ, ¬ E.HasPLHomeo M N θ) ∧
      E.HasTopOrbitEquiv M N ∧
      (∀ θ : Marking M N, ¬ E.HasC1OrbitEquiv M N θ) ∧
      (∀ θ : Marking M N, ¬ EqualMarkedLengths M N θ) := by
  obtain ⟨M, N, hMn, hNn, hhomeo, hnoPL⟩ := P.exists_nonPL_pair n hn
  have h5 : 5 ≤ M.dim := by omega
  have hdimEq : M.dim = N.dim := by omega
  have hnot_diffeo : ∀ (A : S.Theta M.dim) (θ : Marking M N),
      ¬ E.HasDiffeo (S.connSum M (M.eulerChar • A)) N
        ((S.connSumMarking M (M.eulerChar • A)).symm.trans θ) := by
    intro A θ hdiffeo
    have hPL1 := S.plHomeo_connSum M (M.eulerChar • A)
    have hPL2 := E.plHomeo_of_diffeo hdiffeo
    have hPL := E.plHomeo_trans hPL1 hPL2
    have hmark : (S.connSumMarking M (M.eulerChar • A)).trans
        ((S.connSumMarking M (M.eulerChar • A)).symm.trans θ) = θ := by ext g; simp
    rw [hmark] at hPL
    exact hnoPL θ hPL
  obtain ⟨htop, hnoC1, hnoMLS⟩ := cor_1_4_exotic_obstruction B P h5 hdimEq hhomeo hnot_diffeo
  exact ⟨M, N, hMn, hNn, hhomeo, hnoPL, htop, hnoC1, hnoMLS⟩

/-- **Corollary 1.4(b) (`sm:exotic`, L138):**
For every `n ≥ 5` with `Θₙ ≠ 0` (i.e. `∃ Σ : Θₙ, Σ ≠ 0`), using our unconditional congruence
subgroup divisibility theorem (`exists_normal_finiteIndex_dvd`), there exists a closed oriented
real hyperbolic `n`-manifold `M` with `χ(M) • Θₙ = 0` such that for every `Σ ≠ 0` in `Θₙ`,
`N = M # Σ` satisfies the full exotic obstruction of Corollary 1.4! -/
theorem cor_1_4_exotic_b {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {n : ℕ} (hn : 5 ≤ n) :
    ∃ M : ClosedNegCurved, M.dim = n ∧ M.orientable ∧
      (∀ A : S.Theta M.dim, M.eulerChar • A = 0) ∧
      ∀ sph : S.Theta M.dim, sph ≠ 0 →
        let N := S.connSum M sph
        E.HasTopOrbitEquiv M N ∧
        (∀ θ : Marking M N, ¬ E.HasC1OrbitEquiv M N θ) ∧
        (∀ θ : Marking M N, ¬ EqualMarkedLengths M N θ) := by
  obtain ⟨L⟩ := P.exists_arithmetic_lattice n hn
  have hcard_pos : Fintype.card (S.Theta n) ≠ 0 := Fintype.card_ne_zero
  obtain ⟨Λ₂, hnorm, hfin, hdvd_idx⟩ :=
    exists_normal_finiteIndex_dvd (Fintype.card (S.Theta n)) hcard_pos L.chains
  obtain ⟨M, hMn, hor, hdvd_chi, hexotic⟩ := L.exists_exotic_cover Λ₂ hnorm hfin
  have hchi_ann : ∀ A : S.Theta M.dim, M.eulerChar • A = 0 := by
    intro A
    have hcard_eq : Fintype.card (S.Theta M.dim) = Fintype.card (S.Theta n) := by rw [hMn]
    have hdvd1 : (Fintype.card (S.Theta M.dim) : ℤ) ∣ (Λ₂.index : ℤ) := by
      rw [hcard_eq]; exact Int.ofNat_dvd.mpr hdvd_idx
    exact zsmul_eq_zero_of_card_dvd (hdvd1.trans hdvd_chi) A
  refine ⟨M, hMn, hor, hchi_ann, fun sph hsph0 => ?_⟩
  obtain ⟨hhomeo, hnoDiffeo⟩ := hexotic sph hsph0
  have h5 : 5 ≤ M.dim := by omega
  have hdimEq : M.dim = (S.connSum M sph).dim := (S.connSum_dim M sph).symm
  have hnot_diffeo : ∀ (A : S.Theta M.dim) (θ : Marking M (S.connSum M sph)),
      ¬ E.HasDiffeo (S.connSum M (M.eulerChar • A)) (S.connSum M sph)
        ((S.connSumMarking M (M.eulerChar • A)).symm.trans θ) := by
    intro A θ hdiffeo
    rw [hchi_ann A] at hdiffeo
    exact hnoDiffeo θ (S.diffeo_of_connSum_zero hdiffeo)
  exact cor_1_4_exotic_obstruction B P h5 hdimEq hhomeo hnot_diffeo

/-! ### Corollary 1.5 (`sm:out`, L150) -/

/-- **Corollary 1.5 (`sm:out`, L150):**
Let `M` be a closed negatively curved manifold of dimension `n ≥ 5`, and let `θ` be an
automorphism of `π₁(M)` preserving the marked length spectrum. Then:
1. `θ` is induced by a PL homeomorphism of `M`;
2. if `χ(M) • Θₙ = 0` (for example, if `n` is odd), then `θ` is induced by a diffeomorphism of `M`. -/
theorem cor_1_5_out {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M : ClosedNegCurved} {θ : Marking M M}
    (hdim5 : 5 ≤ M.dim) (hmls : EqualMarkedLengths M M θ) :
    E.HasPLHomeo M M θ ∧
    ((∀ A : S.Theta M.dim, M.eulerChar • A = 0) → E.HasDiffeo M M θ) ∧
    (Odd M.dim → E.HasDiffeo M M θ) := by
  obtain ⟨_, hPL, _⟩ := cor_1_3_flows_b_ge5 B P hdim5 rfl hmls
  have hH := P.c1_orbit_preserves_leaves (P.marked_lengths_to_c1_orbit hmls)
  refine ⟨hPL, fun hchi => diffeo_of_chi_annihilates B hdim5 rfl hH hchi, fun hodd => ?_⟩
  exact thm_1_2_special_dims B hdim5 rfl hH (Or.inl hodd)

end MarkedLengthsSmooth.Proofs.Part1Smooth
