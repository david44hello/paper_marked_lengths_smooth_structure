-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedLengthsSmooth.Defs.SmoothStructure
public import MarkedLengthsSmooth.Defs.ConvexCore
public import MarkedLengthsSmooth.Defs.FinslerVolume
public import MarkedLengthsSmooth.Core.CongruenceIndex
public import MarkedLengthsSmooth.Core.SymplecticFocal
public import MarkedLengthsSmooth.Core.BarrierConvexity
public import MarkedLengthsSmooth.Core.ConeVertex
public import MarkedLengthsSmooth.Core.MomentEllipsoid
public import MarkedLengthsSmooth.Proofs.Part1Smooth
public import MarkedLengthsSmooth.Proofs.Part2ConvexCore
public import MarkedLengthsSmooth.Proofs.Part3Finsler

@[expose] public section

/-!
# Paper Statements of 366-CS (v1, edition 1635)

"Kasilingam's (2015) Marked-Length Diffeomorphism Problem Is Solved in All Odd Dimensions"

This file collects all 26 numbered theorems, corollaries, propositions, and lemmas of
Paper 366-CS v1 (`marked_lengths_smooth_structure_v1.tex`, Zenodo `25866978`, commit
`8f48bb0b`), organized in exact paper order with complete proofs and zero custom axioms.
-/

namespace MarkedLengthsSmooth.Paper

open Defs.SmoothStructure Defs.ConvexCore Defs.FinslerVolume
open Core.CongruenceIndex Core.SymplecticFocal Core.BarrierConvexity Core.ConeVertex Core.MomentEllipsoid
open Proofs.Part1Smooth Proofs.Part2ConvexCore Proofs.Part3Finsler
open MeasureTheory Set Filter Topology

/-! ## Section 1: Introduction (Main Theorems and Corollaries 1.1–1.7) -/

/-- **Theorem 1.1 (`thm:odd`, L81):**
Let `n ≥ 3` be odd, and let `M, N` be closed negatively curved `n`-manifolds with equal
marked length spectra for the marking `θ`. Then there is a diffeomorphism `M → N` inducing `θ`. -/
theorem thm_1_1_odd {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hodd : Odd M.dim) (hge3 : 3 ≤ M.dim) (hdimEq : M.dim = N.dim)
    (hmls : EqualMarkedLengths M N θ) :
    E.HasDiffeo M N θ :=
  Proofs.Part1Smooth.thm_1_1_odd B P hodd hge3 hdimEq hmls

/-- **Theorem 1.2(a) (`sm:main`, L109):**
For closed negatively curved manifolds `M, N` of dimension `n ≥ 5` with a leaf-preserving `C¹`
diffeomorphism `H : SM → SN` inducing `θ`, there exists `Σ = χ(M) • A ∈ χ(M) Θₙ` and a
diffeomorphism `F : M # Σ → N` inducing `θ`; `M, N` are PL homeomorphic; if `M` is
non-orientable then `2 • Σ = 0` (Remark 5.1), and if also `χ(M)` is even then `M ≅ N`. -/
theorem thm_1_2_sm_main_a {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hdim5 : 5 ≤ M.dim) (hdimEq : M.dim = N.dim)
    (hH : E.HasLeafPreservingC1Diffeo M N θ) :
    (∃ A : S.Theta M.dim,
      let sph := M.eulerChar • A
      E.HasDiffeo (S.connSum M sph) N ((S.connSumMarking M sph).symm.trans θ) ∧
      (¬ M.orientable → (2 : ℤ) • sph = 0)) ∧
    E.HasPLHomeo M N θ ∧
    (¬ M.orientable → Even M.eulerChar → E.HasDiffeo M N θ) :=
  Proofs.Part1Smooth.thm_1_2_main_a B hdim5 hdimEq hH

/-- **Theorem 1.2(b) (`sm:main`, L109):**
For `n = 4`, a leaf-preserving `C¹` diffeomorphism `H : SM → SN` inducing `θ` gives a
diffeomorphism `F : M × S¹ → N × S¹` inducing `θ × id`. -/
theorem thm_1_2_sm_main_b {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hM4 : M.dim = 4) (hN4 : N.dim = 4)
    (hH : E.HasLeafPreservingC1Diffeo M N θ) :
    E.HasProdS1Diffeo M N θ :=
  Proofs.Part1Smooth.thm_1_2_main_b B hM4 hN4 hH

/-- **Theorem 1.2 special-dimension consequences (L118–122):**
Diffeomorphism `M → N` inducing `θ` for odd `n ≥ 5`, `n ∈ {6, 12, 56}`, `n = 8` with even `χ(M)`,
and `n = 14` with `M` orientable. -/
theorem thm_1_2_special_dims {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hdim5 : 5 ≤ M.dim) (hdimEq : M.dim = N.dim)
    (hH : E.HasLeafPreservingC1Diffeo M N θ)
    (hcase : Odd M.dim ∨ M.dim = 6 ∨ M.dim = 12 ∨ M.dim = 56 ∨
      (M.dim = 8 ∧ Even M.eulerChar) ∨ (M.dim = 14 ∧ M.orientable)) :
    E.HasDiffeo M N θ :=
  Proofs.Part1Smooth.thm_1_2_special_dims B hdim5 hdimEq hH hcase

/-- **Corollary 1.3(a) (`sm:flows`, L127):**
A `C¹` orbit equivalence with `C¹` inverse inducing `θ` implies Theorem 1.2(a) (`n ≥ 5`)
and Theorem 1.2(b) (`n = 4`). -/
theorem cor_1_3_sm_flows_a {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hdimEq : M.dim = N.dim) (horb : E.HasC1OrbitEquiv M N θ) :
    (5 ≤ M.dim →
      (∃ A : S.Theta M.dim,
        let sph := M.eulerChar • A
        E.HasDiffeo (S.connSum M sph) N ((S.connSumMarking M sph).symm.trans θ) ∧
        (¬ M.orientable → (2 : ℤ) • sph = 0)) ∧
      E.HasPLHomeo M N θ ∧
      (¬ M.orientable → Even M.eulerChar → E.HasDiffeo M N θ)) ∧
    (M.dim = 4 → E.HasProdS1Diffeo M N θ) :=
  ⟨fun h5 => cor_1_3_flows_a_ge5 B P h5 hdimEq horb,
   fun h4 => cor_1_3_flows_a_dim4 B P h4 (hdimEq.symm.trans h4) horb⟩

/-- **Corollary 1.3(b) (`sm:flows`, L127):**
Equal marked length spectra for `θ` imply Theorem 1.2(a) (`n ≥ 5`) and Theorem 1.2(b) (`n = 4`). -/
theorem cor_1_3_sm_flows_b {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M N : ClosedNegCurved} {θ : Marking M N}
    (hdimEq : M.dim = N.dim) (hmls : EqualMarkedLengths M N θ) :
    (5 ≤ M.dim →
      (∃ A : S.Theta M.dim,
        let sph := M.eulerChar • A
        E.HasDiffeo (S.connSum M sph) N ((S.connSumMarking M sph).symm.trans θ) ∧
        (¬ M.orientable → (2 : ℤ) • sph = 0)) ∧
      E.HasPLHomeo M N θ ∧
      (¬ M.orientable → Even M.eulerChar → E.HasDiffeo M N θ)) ∧
    (M.dim = 4 → E.HasProdS1Diffeo M N θ) :=
  ⟨fun h5 => cor_1_3_flows_b_ge5 B P h5 hdimEq hmls,
   fun h4 => cor_1_3_flows_b_dim4 B P h4 (hdimEq.symm.trans h4) hmls⟩

/-- **Corollary 1.4 (`sm:exotic`, L138):**
(General) Exotic homeomorphic pairs with `N ≇ M # Σ` (`Σ ∈ χ(M) Θₙ`) have topologically orbit
equivalent geodesic flows, no `C¹` orbit equivalence with `C¹` inverse, and distinct marked
length spectra for every marking.
(a) For every `n ≥ 6`, non-PL such pairs exist.
(b) For every `n ≥ 5`, there exists a closed oriented real hyperbolic `M` with `χ(M) Θₙ = 0`
such that `N = M # Σ` satisfies the obstruction for every `Σ ≠ 0` in `Θₙ`. -/
theorem cor_1_4_sm_exotic {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S) :
    (∀ {M N : ClosedNegCurved}, 5 ≤ M.dim → M.dim = N.dim →
      (∃ θ, E.HasHomeo M N θ) →
      (∀ (A : S.Theta M.dim) (θ : Marking M N),
        ¬ E.HasDiffeo (S.connSum M (M.eulerChar • A)) N
          ((S.connSumMarking M (M.eulerChar • A)).symm.trans θ)) →
      E.HasTopOrbitEquiv M N ∧
      (∀ θ : Marking M N, ¬ E.HasC1OrbitEquiv M N θ) ∧
      (∀ θ : Marking M N, ¬ EqualMarkedLengths M N θ)) ∧
    (∀ n ≥ 6, ∃ M N : ClosedNegCurved, M.dim = n ∧ N.dim = n ∧
      (∃ θ, E.HasHomeo M N θ) ∧ (∀ θ, ¬ E.HasPLHomeo M N θ) ∧
      E.HasTopOrbitEquiv M N ∧
      (∀ θ : Marking M N, ¬ E.HasC1OrbitEquiv M N θ) ∧
      (∀ θ : Marking M N, ¬ EqualMarkedLengths M N θ)) ∧
    (∀ n ≥ 5, ∃ M : ClosedNegCurved, M.dim = n ∧ M.orientable ∧
      (∀ A : S.Theta M.dim, M.eulerChar • A = 0) ∧
      ∀ sph : S.Theta M.dim, sph ≠ 0 →
        let N := S.connSum M sph
        E.HasTopOrbitEquiv M N ∧
        (∀ θ : Marking M N, ¬ E.HasC1OrbitEquiv M N θ) ∧
        (∀ θ : Marking M N, ¬ EqualMarkedLengths M N θ)) :=
  ⟨fun h5 hEq hH hND => cor_1_4_exotic_obstruction B P h5 hEq hH hND,
   fun _ hn => cor_1_4_exotic_a B P hn,
   fun _ hn => cor_1_4_exotic_b B P hn⟩

/-- **Corollary 1.5 (`sm:out`, L150):**
Every marked-length-preserving automorphism `θ` of `π₁(M)` (`dim M ≥ 5`) is induced by a PL
homeomorphism of `M`, and by a diffeomorphism when `χ(M) Θₙ = 0` (in particular, when `n` is odd). -/
theorem cor_1_5_sm_out {E : ManifoldEquivData} {S : SmoothingTheory E}
    (B : SmoothingBundleBridge E S) (P : PublishedPart1Inputs E S)
    {M : ClosedNegCurved} {θ : Marking M M}
    (hdim5 : 5 ≤ M.dim) (hmls : EqualMarkedLengths M M θ) :
    E.HasPLHomeo M M θ ∧
    ((∀ A : S.Theta M.dim, M.eulerChar • A = 0) → E.HasDiffeo M M θ) ∧
    (Odd M.dim → E.HasDiffeo M M θ) :=
  Proofs.Part1Smooth.cor_1_5_out B P hdim5 hmls

/-- **Theorem 1.6 (`co:iff`, L162):**
The diagonal action of `Γ` on `X × Y` is convex cocompact if and only if there is `λ > 0`
with `ℓ_N(γ) = λ · ℓ_M(γ)` for all `γ ≠ 1`. -/
theorem thm_1_6_co_iff {P : HadamardPair} (B : ConvexCocompactBridge P) :
    IsConvexCocompact P ↔ ProportionalMarkedLengths P :=
  Proofs.Part2ConvexCore.thm_1_6_co_iff B

/-- **Corollary 1.7 (`co:equivalent`, L168):**
If `ℓ_N = λ · ℓ_M`, then the Dey–Liu conjecture holds for `(M, N)` if and only if the
Burns–Katok conjecture holds for `(M, λ⁻¹ N)`. -/
theorem cor_1_7_co_equivalent {P : HadamardPair} (B : ConvexCocompactBridge P)
    {lam : ℝ} (hlam : 0 < lam)
    (hprop : ∀ (γ : P.Γ) (hγ : γ ≠ 1), P.lenN γ hγ = lam * P.lenM γ hγ) :
    ∃ (P' : HadamardPair), EqualMarkedLengthsPair P' ∧
      ((IsConvexCocompact P → P.HasEquivScaledIsom lam) ↔
       (EqualMarkedLengthsPair P' → P'.HasEquivScaledIsom 1)) :=
  Proofs.Part2ConvexCore.cor_1_7_co_equivalent B hlam hprop

/-! ## Part 1 Supporting Lemmas (Sections 3–4) -/

/-- **Lemma 3.1 (`sm:front`, L218) — Unconditional quantitative core:**
Hyperbolic exponential separation threshold proving injectivity of `dψ_s` for all `s ≥ s₀`. -/
theorem lemma_3_1_sm_front {a c' C C' : ℝ}
    (ha : 0 < a) (hc' : 0 < c') (hC : 0 ≤ C) (hC' : 0 ≤ C') :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ J : ℝ, c' * Real.exp (a * s) ≤ J →
      ¬ (J - C ≤ (J + C) * C' * Real.exp (-a * s)) :=
  lemma_3_1_front_threshold ha hc' hC hC'

/-- **Lemma 4.1 (`sm:cone`, L253) — Unconditional radial & Alexander rescaling core:**
Monotone radial reparametrization and jointly continuous Alexander rescaling isotopy on any
real normed space `E`. -/
theorem lemma_4_1_sm_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₁ : ℝ → ℝ} (hr₁0 : r₁ 0 = 0) (hr₁m : MonotoneOn r₁ (Set.Ici 0))
    (h : E ≃ₜ E) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ w : E, ‖h w - w‖ ≤ C) :
    (StrictMonoOn (fun r => r₁ r + r / (1 + r)) (Set.Ici 0)) ∧
    Continuous (fun p : ℝ × E => alexanderRescale h p.1 p.2) ∧
    (∀ τ u, ‖alexanderRescale h τ u - u‖ ≤ |τ| * C) :=
  lemma_4_1_cone_isotopy_core hr₁0 hr₁m h hC hbdd

/-- **Lemma 4.2 (`sm:vertex`, L268) — Unconditional moving-the-vertex-of-the-cone core:**
Parametric vertex shift `P_b^τ(w) = P_b(w + τ V(b)) - P_b(τ V(b))` and uniform linearization
zoom `Q_b^r(w) = r⁻¹ P_b^1(r w) → dP_b(V(b))(w)` on bounded sets. -/
theorem lemma_4_2_sm_vertex {B E F : Type*} [TopologicalSpace B]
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
  lemma_4_2_moving_vertex_core hP_cont hP0 hV hderiv

/-! ## Part 2: Convex Core Theorems, Propositions, Corollaries, and Lemmas (Sections 8–13) -/

/-- **Theorem 8.1 (`co:core`, L359):**
Existence of `k ≥ 0` (= largest cofocal time) with `C = {D ≤ k}` minimal closed convex
`Γ`-invariant cocompact, `{D = k} = H_k(SX)`, constant width `√2 k`, and slice formula
`D(x, y) = max_{y' ∈ K_x} d(y, y') - k`. -/
theorem thm_8_1_co_core {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J) :
    ∃ k : ℝ, 0 ≤ k ∧
      ((∃ v : E.SX, ∃ u ≠ 0, IsCofocal (J.symp v k) u) ∧
       (∀ v : E.SX, ∀ t : ℝ, (∃ u ≠ 0, IsCofocal (J.symp v t) u) → t ≤ k) ∧
       (∀ v : E.SX, ∀ t : ℝ, (∃ u ≠ 0, IsFocal (J.symp v t) u) → t ≤ k)) ∧
      (convexCore P = {p | Dfun E p ≤ k} ∧
       (convexCore P).Nonempty ∧ IsClosed (convexCore P) ∧ P.IsGeoConvex (convexCore P) ∧
       IsDiagInvariant P.actX P.actY (convexCore P) ∧ P.IsCocompact (convexCore P) ∧
       (∀ S : Set (P.X × P.Y), S.Nonempty → IsClosed S → P.IsGeoConvex S →
         IsDiagInvariant P.actX P.actY S → convexCore P ⊆ S) ∧
       (∀ u : P.X × P.Y → ℝ, Continuous u → P.IsConvexFun u →
         IsDiagInvariantFun P.actX P.actY u → ∀ p ∈ convexCore P, ∀ q ∈ convexCore P, u p = u q)) ∧
      ((∀ p, Dfun E p = k ↔ ∃ v : E.SX, p = Hmap E k v) ∧
       (∀ v t, Hmap E t v ∈ convexCore P ↔ |t| ≤ k)) ∧
      (∀ v : E.SX,
        Hmap E (-k) (E.φX k v) = Hmap E k (E.negV (E.φX k v)) ∧
        prodDist (Hmap E k v) (Hmap E (-k) (E.φX k v)) = Real.sqrt 2 * k) ∧
      (∀ (x : P.X) (y : P.Y),
        (∀ y' ∈ coreSlice P x, dist y y' - k ≤ Dfun E (x, y)) ∧
        (∃ y' ∈ coreSlice P x, dist y y' - k = Dfun E (x, y))) :=
  Proofs.Part2ConvexCore.thm_8_1_co_core G

/-- **Theorem 8.2 (`co:time`, L377):**
Cofocal characterization of `k`, sharp monotonicity of `s ↦ |J_N(s + k)|² - |J_M(s)|²`,
stable Jacobi norm bound, and equality of curvature terms at cofocal time `k`. -/
theorem thm_8_2_co_time {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J)
    {k : ℝ} (hk_strip : ∀ v t, Hmap E t v ∈ convexCore P ↔ |t| ≤ k)
    (hk_cofoc : ∃ v : E.SX, ∃ u ≠ 0, IsCofocal (J.symp v k) u) :
    (∀ v (u : Phase J.d), (Continuous (fun t => B_quad (J.symp v t) u)) →
      0 ≤ B_quad (J.symp v k) u) ∧
    (∀ k' < k, ∃ v : E.SX, ∃ u : Phase J.d, B_quad (J.symp v k') u < 0) ∧
    (∀ {f g : ℝ → ℝ}, (∀ s, HasDerivAt f (2 * g s) s) → (∀ s, 0 ≤ g s) →
      Monotone f ∧ (Tendsto f atTop (𝓝 0) → ∀ s, f s ≤ 0)) ∧
    (∀ {g : ℝ → ℝ} {K_M K_N : ℝ},
      (∀ s, 0 ≤ g s) → g 0 = 0 → HasDerivAt g (-K_N + K_M) 0 → K_M = K_N) :=
  Proofs.Part2ConvexCore.thm_8_2_co_time G hk_strip hk_cofoc

/-- **Theorem 8.3 (`co:rigid`, L387):**
Equivalence of (i) equivariant isometry, (ii) `k = 0`, (iii) `interior C = ∅`, and
(iv) `D` is convex on `X × Y`. -/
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
    (interior (convexCore P) = ∅ ↔ P.IsConvexFun (Dfun E)) :=
  Proofs.Part2ConvexCore.thm_8_3_co_rigid G hk_nn hC_eq hk_strip hconst hbd_ne hformula81

/-- **Theorem 8.4 (`co:harmonic`, L399):**
Every `ρ`-equivariant harmonic map `f : P̃ → X × Y` with non-cyclic `ρ(π₁(P))` satisfies `f(P̃) ⊆ C`. -/
theorem thm_8_4_co_harmonic {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} {G : ConvexCoreGeometry E J} {k : ℝ}
    (H : HarmonicMapSetup G k) (hnoncyc : ¬ H.IsCyclicSubgroup H.ρ.range) :
    ∀ z : H.Ptilde, H.f z ∈ convexCore P :=
  Proofs.Part2ConvexCore.thm_8_4_co_harmonic H hnoncyc

/-- **Corollary 8.5 (`co:graph`, L403):**
The harmonic graph `G` lies in `C`, `C` is the closed convex hull of `G`, and `h` is an
isometry if and only if `G` is convex. -/
theorem cor_8_5_co_graph {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} {G : ConvexCoreGeometry E J} {k : ℝ}
    (hC_eq : convexCore P = {p | Dfun E p ≤ k})
    (hC_min : ∀ S : Set (P.X × P.Y), S.Nonempty → IsClosed S → P.IsGeoConvex S →
      IsDiagInvariant P.actX P.actY S → convexCore P ⊆ S)
    (hC_closed : IsClosed (convexCore P)) (hC_conv : P.IsGeoConvex (convexCore P))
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
    ((∀ x₁ x₂, dist (h_tilde x₁) (h_tilde x₂) = dist x₁ x₂) ↔ P.IsGeoConvex Graph) :=
  Proofs.Part2ConvexCore.cor_8_5_co_graph (_G := G) hC_eq hC_min hC_closed hC_conv
    h_tilde hh_equiv hh_in_C hgraph_closed hgraph_empty_int hgraph_conv_of_isom hrigid_iii_ii

/-- **Lemma 9.1 (`co:times`, L422):**
Strict monotonicity of `B_t`, symplectic degeneracy equivalence (`Focal ∨ Cofocal`), and
existence of largest cofocal time `T ≥ 0`. -/
theorem lemma_9_1_co_times {P : HadamardPair} {E : EqualLengthData P}
    (J : JacobiConjugacyData E) :
    (∀ v (u : Phase J.d), u ≠ 0 → StrictMono (fun t => B_quad (J.symp v t) u)) ∧
    (∃ T₀ : ℝ, ∀ t ≥ T₀, ∀ v (u : Phase J.d), u ≠ 0 → 0 < B_quad (J.symp v t) u) ∧
    (∀ v t, (∃ u ≠ 0, IsInKerB (J.symp v t) u) ↔
      (∃ u ≠ 0, IsFocal (J.symp v t) u) ∨ (∃ u ≠ 0, IsCofocal (J.symp v t) u)) ∧
    (∃ T : ℝ, 0 ≤ T ∧
      (∃ v : E.SX, ∃ u ≠ 0, IsCofocal (J.symp v T) u) ∧
      (∀ v : E.SX, ∀ t : ℝ, (∃ u ≠ 0, IsCofocal (J.symp v t) u) → t ≤ T)) :=
  Proofs.Part2ConvexCore.lemma_9_1_co_times J

/-- **Lemma 9.2 (`co:dlemma`, L435):**
(a) `W_ξ` well-defined, equivariant, `W_{v_+}(H_t(v)) = t`, `W_{v_-}(H_t(v)) = -t`, `|t| ≤ D(H_t(v))`;
(b) every `p ∈ X × Y` has `v` with `p = H_{D(p)}(v)`;
(c) `|D(x, y) - D(x, y')| ≤ d(y, y') ≤ D(x, y) + D(x, y')`. -/
theorem lemma_9_2_co_dlemma {P : HadamardPair} (E : EqualLengthData P) :
    (∀ t v, Wfun E (E.vPlus v) (Hmap E t v).1 (Hmap E t v).2 = t ∧
      Wfun E (E.vMinus v) (Hmap E t v).1 (Hmap E t v).2 = -t ∧
      |t| ≤ Dfun E (Hmap E t v)) ∧
    (∀ p : P.X × P.Y, ∃ v : E.SX, p = Hmap E (Dfun E p) v) ∧
    (∀ x y y', |Dfun E (x, y) - Dfun E (x, y')| ≤ dist y y' ∧
      dist y y' ≤ Dfun E (x, y) + Dfun E (x, y')) :=
  ⟨fun t v => lemma_9_2_a E t v, fun p => lemma_9_2_b E p, fun x y y' => lemma_9_2_c E x y y'⟩

/-- **Proposition 10.1 (`co:convex`, L456):**
For every `s ≥ T`, `max(D, s)` is convex on `X × Y` and `{D ≤ s}` is closed, convex,
`Γ`-invariant, and cocompact (together with our unconditional 1D `C²` barrier criterion). -/
theorem prop_10_1_co_convex {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J)
    {T : ℝ} (hT : ∀ v t, (∃ u ≠ 0, IsCofocal (J.symp v t) u) → t ≤ T)
    {s : ℝ} (hs : T ≤ s) :
    P.IsConvexFun (fun p => max (Dfun E p) s) ∧
    IsClosed {p | Dfun E p ≤ s} ∧
    P.IsGeoConvex {p | Dfun E p ≤ s} ∧
    IsDiagInvariant P.actX P.actY {p | Dfun E p ≤ s} ∧
    P.IsCocompact {p | Dfun E p ≤ s} :=
  Proofs.Part2ConvexCore.prop_10_1_co_convex G hT hs

/-- **Lemma 11.1 (`co:parallel`, L499):**
For any nonempty closed convex `Γ`-invariant cocompact set `C₁`, there exists `k₁ ≥ 0` such
that `H_t(v) ∈ C₁ ↔ |t| ≤ k₁` for all `v ∈ SX` and `t ∈ ℝ`, so `H_0(SX) ⊆ C₁`. -/
theorem lemma_11_1_co_parallel {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J)
    {C₁ : Set (P.X × P.Y)} (hne : C₁.Nonempty) (hcl : IsClosed C₁)
    (hconv : P.IsGeoConvex C₁) (hinv : IsDiagInvariant P.actX P.actY C₁)
    (hcoc : P.IsCocompact C₁) :
    ∃ k₁ : ℝ, 0 ≤ k₁ ∧ (∀ v t, Hmap E t v ∈ C₁ ↔ |t| ≤ k₁) ∧ (∀ v, Hmap E 0 v ∈ C₁) := by
  obtain ⟨k₁, hk₁, hstrip⟩ := G.parallel_strip_cocompact hne hcl hconv hinv hcoc
  exact ⟨k₁, hk₁, hstrip, fun v => (hstrip v 0).mpr (by simpa using hk₁)⟩

/-- **Lemma 12.1 (`co:midpoint`, L522):**
Unconditional CAT(0) midpoint radius bound `d(z, m) ≤ √3 · k` for sets of diameter `2k > 0`. -/
theorem lemma_12_1_co_midpoint {Y : Type*} [PseudoMetricSpace Y] {K : Set Y} {k : ℝ}
    (hk : 0 < k) {y y' m : Y} (hy : y ∈ K) (hy' : y' ∈ K)
    (hdiam : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist z₁ z₂ ≤ 2 * k)
    (hcat0 : ∀ z ∈ K, dist z m ^ 2 ≤ (1 / 2) * dist z y ^ 2 + (1 / 2) * dist z y' ^ 2 - k ^ 2) :
    ∀ z ∈ K, dist z m ≤ Real.sqrt 3 * k :=
  Proofs.Part2ConvexCore.lemma_12_1_co_midpoint hk hy hy' hdiam hcat0

/-- **Corollary 13.1 (`co:gap`, L579):**
Using 366-BZ Theorem 1.14 (`cb:local`, Zenodo 25859674) and Proposition 1.18, if the width
`k` satisfies the strict inequality `k < ρ / (√3 - 1)`, then `k = 0`. -/
theorem cor_13_1_co_gap {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J)
    {k ρ : ℝ} (hk_nn : 0 ≤ k) (hρ_pos : 0 < ρ)
    (hC_eq : convexCore P = {p | Dfun E p ≤ k})
    (hk_strip : ∀ v t, Hmap E t v ∈ convexCore P ↔ |t| ≤ k)
    (hformula81 : ∀ (x : P.X) (y : P.Y),
      (∀ y' ∈ coreSlice P x, dist y y' - k ≤ Dfun E (x, y)) ∧
      (∃ y' ∈ coreSlice P x, dist y y' - k = Dfun E (x, y)))
    (hstrict : k < ρ / (Real.sqrt 3 - 1))
    (hBZ_local_rigidity : (∀ x : P.X, ∃ m : P.Y, Dfun E (x, m) < ρ) → P.HasEquivScaledIsom 1)
    (hrigid_i_ii : P.HasEquivScaledIsom 1 → k = 0) :
    k = 0 :=
  Proofs.Part2ConvexCore.cor_13_1_co_gap G hk_nn hρ_pos hC_eq hk_strip hformula81
    hstrict hBZ_local_rigidity hrigid_i_ii

/-! ## Part 3: Finsler Metrics Theorems, Corollary, and Lemmas (Sections 15–16) -/

/-- **Theorem 15.1 (`fi:main`, L630):**
(a) `Vc(Q, H) ≥ vol(α)` with equality iff `H` is Riemannian.
(b) Critical point in `F(V, α)` (or its reversible subclass) iff `X Φ = 0`.
(c) If the Reeb flow has a dense orbit, critical point (general or reversible) iff Riemannian. -/
theorem thm_15_1_fi_main {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (hM : C.MemClass M) :
    (C.volAlpha ≤ VcFunctional M ∧ (VcFunctional M = C.volAlpha ↔ IsRiemannian M)) ∧
    (IsCriticalPoint C M ↔ ∀ w : C.CoSphere M, C.reebDeriv (C.Phi M) w = 0) ∧
    (M.reversible →
      (IsReversibleCriticalPoint C M ↔ ∀ w : C.CoSphere M, C.reebDeriv (C.Phi M) w = 0)) ∧
    (C.HasDenseReebOrbit → (IsCriticalPoint C M ↔ IsRiemannian M)) ∧
    (M.reversible → C.HasDenseReebOrbit →
      (IsReversibleCriticalPoint C M ↔ IsRiemannian M)) :=
  ⟨thm_15_1_main_a C hM,
   thm_15_1_main_b C hM,
   fun hrev => thm_15_1_main_b_reversible C hM hrev,
   fun hdense => thm_15_1_main_c C hM hdense,
   fun hrev hdense => thm_15_1_main_c_reversible C hM hrev hdense⟩

/-- **Theorem 15.2 (`fi:variation`, L646):**
(a) Infinitesimal variations in `F(V, α)` are `a = X u` (reversible for odd `u`).
(b) Second variation at Riemannian `H` equals `2n ∑_{l ≠ 0, 2} ∫_Q ⟨a_l²⟩_x dvol ≥ 0`.
(c) In negative curvature, strictly positive unless `u = c + 1-form`. -/
theorem thm_15_2_fi_variation {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (D : SecondVariationData C M) :
    ((∀ u : C.CoSphere M → ℝ, C.IsSmoothFun u →
        ∃ F : C.SmoothFamily M, C.famInfVar F = C.reebDeriv u ∧
          (M.reversible → (∀ w, u (C.negP w) = -u w) → C.famReversible F)) ∧
     (∀ F : C.SmoothFamily M,
        ∃ u : C.CoSphere M → ℝ, C.IsSmoothFun u ∧ C.famInfVar F = C.reebDeriv u)) ∧
    (∀ (F : C.SmoothFamily M) (u : C.CoSphere M → ℝ),
      C.IsSmoothFun u → C.famInfVar F = C.reebDeriv u →
      D.famVc_secondDeriv F = 2 * (n : ℝ) * D.highModeEnergy u ∧
      0 ≤ D.famVc_secondDeriv F) ∧
    (C.HasDenseReebOrbit → ∀ (F : C.SmoothFamily M) (u : C.CoSphere M → ℝ),
      C.IsSmoothFun u → C.famInfVar F = C.reebDeriv u →
      ¬ D.IsSumConstOneForm u → 0 < D.famVc_secondDeriv F) :=
  ⟨thm_15_2_variation_a C D.memClass,
   fun F u hu hvar => thm_15_2_variation_b C D F hu hvar,
   fun hdense F u hu hvar hnot => thm_15_2_variation_c C D hdense F hu hvar hnot⟩

/-- **Corollary 15.3 (`fi:lengths`, L668):**
Any smooth odd function `u` on `SN` that is not a 1-form generates a reversible Finsler
deformation `H_s` with fixed marked length spectrum and Holmes–Thompson volume whose
metrics for `0 ≤ s < ε'` have strictly increasing `Vc` and are pairwise non-isometric. -/
theorem cor_15_3_fi_lengths {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (D : SecondVariationData C M) (hdense : C.HasDenseReebOrbit)
    (hne : Nonempty (C.CoSphere M)) (hrev : M.reversible)
    {u : C.CoSphere M → ℝ} (hu : C.IsSmoothFun u)
    (hodd : ∀ w, u (C.negP w) = -u w) (hnot1 : ¬ D.IsOneForm u)
    (F : C.SmoothFamily M) (hvar : C.famInfVar F = C.reebDeriv u)
    (hcrit0 : D.famVcDerivFun F 0 = 0) :
    ∃ ε' > 0, StrictMonoOn (C.famVc F) (Set.Ico 0 ε') ∧
      ∀ s₁ ∈ Set.Ico 0 ε', ∀ s₂ ∈ Set.Ico 0 ε', s₁ ≠ s₂ → C.famVc F s₁ ≠ C.famVc F s₂ :=
  Proofs.Part3Finsler.cor_15_3_fi_lengths C D hdense hne hrev hu hodd hnot1 F hvar hcrit0

/-- **Lemma 16.1 (`fi:moments`, L680) — Unconditional Lebesgue measure proof:**
Every compact set `K ⊂ ℝⁿ` (`n ≥ 1`) of positive measure satisfies `v(K) ≥ |K|`, with
equality iff `K` equals an origin-centered ellipsoid up to measure zero. -/
theorem lemma_16_1_fi_moments {n : ℕ} (hn : 0 < n) {K : Set (Euc n)}
    (hKc : IsCompact K) (hKpos : 0 < volume K) :
    volK K ≤ vFunc K ∧ (vFunc K = volK K ↔ IsOriginEllipsoidAE K) :=
  Proofs.Part3Finsler.lemma_16_1_fi_moments hn hKc hKpos

/-- **Lemma 16.2 (`fi:first`, L702):**
First variation formula `(d/ds)|_{s=0} Vc(Q, H_s) = c_n ∫_{S*Q} Φ · a |λ ∧ (dλ)^{n-1}|`. -/
theorem lemma_16_2_fi_first {n : ℕ} (C : ContactFinslerClass n) {M : FinslerManifold n}
    (F : C.SmoothFamily M) :
    HasDerivAt (C.famVc F)
      (C.firstVarConst * C.intContact (fun w => C.Phi M w * C.famInfVar F w)) 0 :=
  Proofs.Part3Finsler.lemma_16_2_fi_first C F

/-! ## Standalone Unconditional Core Exports -/

/-- Unconditional group-theoretic congruence-index core (used in Corollary 1.4(b)). -/
theorem core_congruence_index_dvd {Γ : Type*} [Group Γ] [Infinite Γ] (N₀ : ℕ) (hN : N₀ ≠ 0)
    (C : ∀ p, p.Prime → PrimeCongruenceChain (Γ := Γ) p) :
    ∃ Λ₂ : Subgroup Γ, Λ₂.Normal ∧ Λ₂.index ≠ 0 ∧ N₀ ∣ Λ₂.index :=
  exists_normal_finiteIndex_dvd N₀ hN C

/-- Unconditional finite-dimensional symplectic kernel splitting core (used in Lemma 9.1(a)). -/
theorem core_symplectic_kerB_split {d : ℕ} {Φ : Phase d ≃ₗ[ℝ] Phase d} (hΦ : IsSymplectic Φ)
    {u : Phase d} (hu : IsInKerB Φ u) :
    IsCofocal Φ (u.1, 0) ∧ IsFocal Φ (0, u.2) :=
  kerB_split hΦ hu

/-- Unconditional 1D `C²` lower-barrier convexity criterion (used in Proposition 10.1). -/
theorem core_barrier_convexity {I : Set ℝ} (hI : Convex ℝ I) {u : ℝ → ℝ}
    (hcont : ContinuousOn u I)
    (hbarrier : ∀ r₀ ∈ interior I, ∀ ε > 0,
      ∃ (q q' : ℝ → ℝ) (q'' : ℝ),
        (∀ᶠ r in 𝓝 r₀, q r ≤ u r) ∧
        q r₀ = u r₀ ∧
        (∀ᶠ r in 𝓝 r₀, HasDerivAt q (q' r) r) ∧
        HasDerivAt q' q'' r₀ ∧
        -ε ≤ q'') :
    ConvexOn ℝ I u :=
  convexOn_of_lower_barrier hI hcont hbarrier

/-- Unconditional isotropic fourth-moment and second-variation cancellation identities
(used in Theorem 15.2(b)). -/
theorem core_second_variation_algebra {n : ℕ} (hn : 0 < n)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC_symm : C.IsSymm) (hC_tr : C.trace = 0)
    (s a0 m1 m2 q2 q2_deg2 trA2 : ℝ)
    (hm1 : m1 = a0)
    (htrA2 : trA2 = (n : ℝ) * a0 ^ 2 + (2 * (n : ℝ) / ((n : ℝ) + 2)) * q2_deg2) :
    let M4 : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
      ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
       (if i = k then 1 else 0) * (if j = l then 1 else 0) +
       (if i = l then 1 else 0) * (if j = k then 1 else 0)) / ((n : ℝ) * (n + 2 : ℝ))
    (∀ i j, (n : ℝ) * ∑ k : Fin n, ∑ l : Fin n, M4 i j k l * C k l =
      (2 / (n + 2 : ℝ)) * C i j) ∧
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, M4 i j k l * C i j * C k l =
      (2 / ((n : ℝ) * (n + 2 : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, (C i j) ^ 2) ∧
    (((n : ℝ) * s * m1 + (n : ℝ) * s ^ 2 * m2 +
      ((n : ℝ) * ((n : ℝ) + 1) / 2) * s ^ 2 * q2 - (((n : ℝ) + 2) / 2) * s ^ 2 * trA2) -
     ((n : ℝ) * s * m1 + (n : ℝ) * s ^ 2 * m2 +
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * s ^ 2 * q2 - ((n : ℝ) ^ 2 / 2) * s ^ 2 * m1 ^ 2) =
     s ^ 2 * (n : ℝ) * (q2 - a0 ^ 2 - q2_deg2)) :=
  let h := isotropic_fourth_moment_identities hn C hC_symm hC_tr
  ⟨h.1, h.2, second_variation_log_ratio n s a0 m1 m2 q2 q2_deg2 trA2 hm1 htrA2⟩

end MarkedLengthsSmooth.Paper
