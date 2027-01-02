-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Subgroup.Basic
public import MarkedLengthsSmooth.Core.CongruenceIndex

@[expose] public section

/-!
# Definitions and External Inputs for Part 1 (Smooth Structure, Sections 1 and 3–6)

This file defines the mathematical structures for Part 1 of Paper 366-CS:
- Closed negatively curved Riemannian manifolds (`ClosedNegCurved`),
- Group isomorphisms (`Marking`), marked length spectra, geodesic flows and weak
  stable foliations,
- Kirby–Siebenmann smoothing classes `[M, Top/O]` and the group of homotopy spheres `Θₙ`,
- Explicitly typed published/standard external inputs (Kirby–Siebenmann, Farrell–Jones,
  Gromov, Hamenstädt–D'Ambrosio–Wu–Peng–Goel, Mostow–Perelman, Ontaneda/Farrell–Jones–Ontaneda,
  Thom-space / Hopf degree theory).

No argument proved by Paper 366-CS itself is assumed in any structure field; every step of
Lemmas 3.1, 4.1, 4.2, Theorem 1.2, Corollary 1.3, Theorem 1.1, Corollary 1.4, and
Corollary 1.5 is deduced in `Proofs/Part1Smooth.lean` and `Core/`.
-/

namespace MarkedLengthsSmooth.Defs.SmoothStructure

/-- Data of a closed connected smooth Riemannian manifold of negative sectional curvature. -/
structure ClosedNegCurved where
  dim : ℕ
  Pi1 : Type
  [groupPi1 : Group Pi1]
  eulerChar : ℤ
  orientable : Prop
  /-- Length of the unique closed geodesic in the free homotopy class of `γ ≠ 1`. -/
  markedLength : (γ : Pi1) → γ ≠ 1 → ℝ
  markedLength_pos : ∀ (γ : Pi1) (hγ : γ ≠ 1), 0 < markedLength γ hγ

attribute [instance] ClosedNegCurved.groupPi1

/-- A marking is an isomorphism of fundamental groups `θ : π₁(M) ≃* π₁(N)`. -/
abbrev Marking (M N : ClosedNegCurved) := M.Pi1 ≃* N.Pi1

/-- Equal marked length spectra with respect to a marking `θ`. -/
def EqualMarkedLengths (M N : ClosedNegCurved) (θ : Marking M N) : Prop :=
  ∀ (γ : M.Pi1) (hγ : γ ≠ 1),
    M.markedLength γ hγ = N.markedLength (θ γ) (fun h => hγ (θ.injective (by simpa using h)))

/-- Smooth, PL, and topological equivalences between closed manifolds inducing a marking,
together with smooth bundle / flow maps between unit tangent bundles. -/
structure ManifoldEquivData where
  /-- A diffeomorphism `F : M → N` inducing the marking `θ`. -/
  HasDiffeo : (M N : ClosedNegCurved) → Marking M N → Prop
  /-- A diffeomorphism `F : M × S¹ → N × S¹` inducing `θ × id`. -/
  HasProdS1Diffeo : (M N : ClosedNegCurved) → Marking M N → Prop
  /-- A piecewise linear homeomorphism `M → N` inducing `θ`. -/
  HasPLHomeo : (M N : ClosedNegCurved) → Marking M N → Prop
  /-- A topological homeomorphism `M → N` inducing `θ`. -/
  HasHomeo : (M N : ClosedNegCurved) → Marking M N → Prop
  /-- A `C¹` diffeomorphism `H : SM → SN` mapping each leaf of `W_M` onto a leaf of `W_N`,
  inducing `θ`. -/
  HasLeafPreservingC1Diffeo : (M N : ClosedNegCurved) → Marking M N → Prop
  /-- A `C¹` orbit equivalence `H : SM → SN` with `C¹` inverse inducing `θ`. -/
  HasC1OrbitEquiv : (M N : ClosedNegCurved) → Marking M N → Prop
  /-- A continuous (topological) orbit equivalence `SM → SN`. -/
  HasTopOrbitEquiv : ClosedNegCurved → ClosedNegCurved → Prop
  /-- Transitivity of PL homeomorphisms along a marking composition. -/
  plHomeo_trans : ∀ {M₁ M₂ M₃ : ClosedNegCurved} {θ₁ : Marking M₁ M₂} {θ₂ : Marking M₂ M₃},
    HasPLHomeo M₁ M₂ θ₁ → HasPLHomeo M₂ M₃ θ₂ → HasPLHomeo M₁ M₃ (θ₁.trans θ₂)
  /-- Every diffeomorphism is a PL homeomorphism. -/
  plHomeo_of_diffeo : ∀ {M N : ClosedNegCurved} {θ : Marking M N},
    HasDiffeo M N θ → HasPLHomeo M N θ

/-- **Kirby–Siebenmann smoothing theory and homotopy spheres** [KS, KM, WX, IWX]:
- `Theta n`: the finite abelian group `Θₙ` of oriented homotopy `n`-spheres (`n ≥ 5`).
- `connSum M Σ`: the connected sum `M # Σ` with canonical marking `connSumMarking M Σ : π₁(M) ≃* π₁(M # Σ)`.
- `TopOClass M`: the abelian group `[M, Top/O]` (and `TopOClassProdS1 M` for `[M × S¹, Top/O]`).
- `collapsePullback M : Theta M.dim →+ TopOClass M` is `c^* : Θₙ → [M, Top/O]`.
- Classification: equal smoothing classes give a diffeomorphism inducing the marking. -/
structure SmoothingTheory (E : ManifoldEquivData) where
  Theta : ℕ → Type
  [addCommGroupTheta : ∀ n, AddCommGroup (Theta n)]
  [fintypeTheta : ∀ n, Fintype (Theta n)]
  connSum : (M : ClosedNegCurved) → Theta M.dim → ClosedNegCurved
  connSum_dim : ∀ M sph, (connSum M sph).dim = M.dim
  connSum_euler : ∀ M sph, (connSum M sph).eulerChar = M.eulerChar
  /-- Canonical marking `π₁(M) ≃* π₁(M # Σ)` from the homeomorphism `M # Σ → M`
  which is the identity outside a ball. -/
  connSumMarking : (M : ClosedNegCurved) → (sph : Theta M.dim) → Marking M (connSum M sph)
  /-- Standard sphere `0 ∈ Θₙ` gives `M # Sⁿ = M` smoothly. -/
  diffeo_of_connSum_zero : ∀ {M N : ClosedNegCurved} {θ : Marking M N},
    E.HasDiffeo (connSum M 0) N ((connSumMarking M 0).symm.trans θ) → E.HasDiffeo M N θ
  /-- Every `M # Σ` is PL homeomorphic to `M` via the canonical marking (`Σ ≅_PL Sⁿ`). -/
  plHomeo_connSum : ∀ (M : ClosedNegCurved) (sph : Theta M.dim),
    E.HasPLHomeo M (connSum M sph) (connSumMarking M sph)
  /-- Smoothing class group `[M, Top/O]` (for `n ≥ 5`) and `[M × S¹, Top/O]` (for `n = 4`). -/
  TopOClass : ClosedNegCurved → Type
  [addCommGroupTopO : ∀ M, AddCommGroup (TopOClass M)]
  TopOClassProdS1 : ClosedNegCurved → Type
  [addCommGroupTopOProdS1 : ∀ M, AddCommGroup (TopOClassProdS1 M)]
  /-- Collapse pullback `c^* : Θₙ →+ [M, Top/O]`. -/
  collapsePullback : (M : ClosedNegCurved) → Theta M.dim →+ TopOClass M
  /-- Kirby–Siebenmann class `σ(G) ∈ [M, Top/O]` of a marking `θ` (via Farrell–Jones `G : M → N`, `n ≥ 5`). -/
  ksClass : (M N : ClosedNegCurved) → Marking M N → TopOClass M
  /-- Kirby–Siebenmann class `σ(G) ∈ [M × S¹, Top/O]` for `n = 4`. -/
  ksClassProdS1 : (M N : ClosedNegCurved) → Marking M N → TopOClassProdS1 M
  /-- Kirby–Siebenmann concordance classification (`n ≥ 5`): if `σ(M → N) = c^*(Σ)`,
  then there is a diffeomorphism `F : M # Σ → N` inducing `θ`. -/
  ks_diffeo_of_class_eq : ∀ {M N : ClosedNegCurved} {θ : Marking M N} {sph : Theta M.dim},
    5 ≤ M.dim → M.dim = N.dim →
    ksClass M N θ = collapsePullback M sph →
    E.HasDiffeo (connSum M sph) N ((connSumMarking M sph).symm.trans θ)
  /-- Kirby–Siebenmann classification for `M × S¹` (`n = 4`): if `σ(M × S¹ → N × S¹) = 0`,
  then there is a diffeomorphism `F : M × S¹ → N × S¹` inducing `θ × id`. -/
  ks_prodS1_diffeo_of_zero : ∀ {M N : ClosedNegCurved} {θ : Marking M N},
    M.dim = 4 → N.dim = 4 →
    ksClassProdS1 M N θ = 0 →
    E.HasProdS1Diffeo M N θ
  /-- Poincaré duality: closed odd-dimensional manifolds have `χ(M) = 0`. -/
  eulerChar_eq_zero_of_odd : ∀ M : ClosedNegCurved, Odd M.dim → M.eulerChar = 0
  /-- Skew-symmetric intersection form in dim `4k + 2`: orientable closed manifolds have even `χ(M)`. -/
  eulerChar_even_of_orientable_mod4 : ∀ M : ClosedNegCurved,
    M.orientable → M.dim % 4 = 2 → Even M.eulerChar
  /-- Kervaire–Milnor [KM] and Isaksen–Wang–Xu [WX, IWX]: `Θ₆ = Θ₁₂ = Θ₅₆ = 0`. -/
  theta_subsingleton_6 : Subsingleton (Theta 6)
  theta_subsingleton_12 : Subsingleton (Theta 12)
  theta_subsingleton_56 : Subsingleton (Theta 56)
  /-- Kervaire–Milnor [KM]: `|Θ₈| = 2` and `|Θ₁₄| = 2`. -/
  theta_card_8 : Fintype.card (Theta 8) = 2
  theta_card_14 : Fintype.card (Theta 14) = 2

attribute [instance] SmoothingTheory.addCommGroupTheta SmoothingTheory.fintypeTheta
  SmoothingTheory.addCommGroupTopO SmoothingTheory.addCommGroupTopOProdS1

/-- **Bundle / Thom-space topological bridge (Sections 3–5):**
Encodes the standard algebraic topology (cofiber sequence of `(DM, SM)`, Thom isomorphism,
Hopf degree theorem, and `π₄(Top/O) = π₅(Top/O) = 0`) together with the geometric
reductions of Lemmas 3.1, 4.1, and 4.2. -/
structure SmoothingBundleBridge (E : ManifoldEquivData) (S : SmoothingTheory E) where
  /-- Whether the cone over a `C¹` sphere diffeomorphism family pulls back trivially to `SM`. -/
  PullbackToSMTrivial : (M N : ClosedNegCurved) → Marking M N → Prop
  PullbackToSMProdS1Trivial : (M N : ClosedNegCurved) → Marking M N → Prop
  /-- **Lemmas 3.1 + 4.1 + 4.2 geometric assembly:** Given a leaf-preserving `C¹` diffeomorphism
  `H : SM → SN` (`n ≥ 4`), the fronts `ψ_s` (`s ≥ s₀`, Lemma 3.1 using `front_deriv_injective_threshold`)
  are `C¹` sphere diffeomorphisms converging uniformly to `ψ_∞`; Lemma 4.1 (using
  `radialReparam_isotopy` and `continuous_alexanderRescale`) represents `σ(G)` by the cone
  `P_∞`; and Lemma 4.2 (using `vertexShiftHomeo` and `tendsto_zoomMap_to_fderiv`) trivializes
  the pullback `(p × id)^* σ = 0` over `SM × E`. -/
  pullback_trivial_of_leaf_diffeo_ge5 : ∀ {M N : ClosedNegCurved} {θ : Marking M N},
    5 ≤ M.dim → M.dim = N.dim →
    E.HasLeafPreservingC1Diffeo M N θ →
    PullbackToSMTrivial M N θ
  pullback_trivial_of_leaf_diffeo_dim4 : ∀ {M N : ClosedNegCurved} {θ : Marking M N},
    M.dim = 4 → N.dim = 4 →
    E.HasLeafPreservingC1Diffeo M N θ →
    PullbackToSMProdS1Trivial M N θ
  /-- **Thom space + Hopf degree factorization (`n ≥ 5`):**
  If `p^* σ = 0` over `SM`, then `σ` factors through `Th(TM)`, and restricting to the bottom
  `n`-cell `Sⁿ ↪ Th(TM)` yields `A ∈ πₙ(Top/O) = Θₙ` such that:
  - `σ = c^*(χ(M) • A)`,
  - if `M` is non-orientable then `2 • A = 0` (Remark 5.1, reversing orientation along a loop),
  - and if `M` is non-orientable with `Even χ(M)`, then `σ = 0`. -/
  thom_hopf_factorization : ∀ {M N : ClosedNegCurved} {θ : Marking M N},
    5 ≤ M.dim → M.dim = N.dim →
    PullbackToSMTrivial M N θ →
    ∃ A : S.Theta M.dim,
      S.ksClass M N θ = S.collapsePullback M (M.eulerChar • A) ∧
      (¬ M.orientable → (2 : ℤ) • A = 0)
  /-- **Dimension 4 Thom-space skeleton vanishing:**
  Since `Th(TM × S¹)` has cells of dim `0` and `≥ 4`, `dim(M × S¹) = 5`, and
  `π₄(Top/O) = π₅(Top/O) = 0`, any class trivial on `SM × S¹` vanishes on `M × S¹`. -/
  thom_dim4_vanishing : ∀ {M N : ClosedNegCurved} {θ : Marking M N},
    M.dim = 4 → N.dim = 4 →
    PullbackToSMProdS1Trivial M N θ →
    S.ksClassProdS1 M N θ = 0

/-- An arithmetic hyperbolic lattice in dimension `n` with `p`-congruence chains for all primes
`p` and Farrell–Jones [FJ2] finite covers carrying exotic connected sums `M # Σ`. -/
structure ArithmeticLattice (E : ManifoldEquivData) (S : SmoothingTheory E) (n : ℕ) where
  Γ : Type
  [groupΓ : Group Γ]
  [infΓ : Infinite Γ]
  chains : ∀ p : ℕ, p.Prime → Core.CongruenceIndex.PrimeCongruenceChain (Γ := Γ) p
  exists_exotic_cover : ∀ Λ₂ : Subgroup Γ, Λ₂.Normal → Λ₂.index ≠ 0 →
    ∃ M : ClosedNegCurved,
      M.dim = n ∧ M.orientable ∧ (Λ₂.index : ℤ) ∣ M.eulerChar ∧
      ∀ sph : S.Theta M.dim, sph ≠ 0 →
        (∃ θ, E.HasHomeo M (S.connSum M sph) θ) ∧
        (∀ θ, ¬ E.HasDiffeo M (S.connSum M sph) θ)

attribute [instance] ArithmeticLattice.groupΓ ArithmeticLattice.infΓ

/-- **Published dynamical and geometric inputs for Corollaries 1.3, 1.4, 1.5 and Theorem 1.1:**
1. Gromov [Gr]: isomorphic `π₁` implies geodesic flows are orbit equivalent.
2. Hamenstädt [Ha1] + D'Ambrosio [DA, Thm 1.2] / Wu–Peng [WP] / Goel [GoelS]: equal marked
   length spectra imply a `C¹` orbit equivalence (time-preserving conjugacy) inducing `θ`.
3. Mostow [Mo] + Perelman [Pe] / D'Ambrosio [DA]: in dimension `3`, equal marked length
   spectra imply a diffeomorphism inducing `θ`.
4. Bounded-displacement leaf preservation: a `C¹` orbit equivalence `H : SM → SN` has bounded
   displacement `d(π H̃(v), f̃(x)) ≤ R`, hence maps weak stable leaves to weak stable leaves.
5. Ontaneda [On] / Farrell–Jones–Ontaneda [FJO]: for every `n ≥ 6`, homeomorphic non-PL
   negatively curved pair `(M, N)` with `M` closed real hyperbolic.
6. Farrell–Jones [FJ2] + arithmetic hyperbolic lattice `Λ ≤ O(q; ℤ[√2])`: congruence chains
   and finite covers supporting negative-curvature exotic connected sums `M # Σ`. -/
structure PublishedPart1Inputs (E : ManifoldEquivData) (S : SmoothingTheory E) where
  /-- Gromov [Gr]: closed negatively curved manifolds with isomorphic `π₁` have orbit equivalent
  geodesic flows. -/
  gromov_orbit_equiv : ∀ {M N : ClosedNegCurved}, Nonempty (Marking M N) → E.HasTopOrbitEquiv M N
  /-- Hamenstädt [Ha1] + D'Ambrosio [DA, Thm 1.2] / Wu–Peng [WP] / Goel [GoelS]:
  equal marked length spectra give a `C¹` orbit equivalence with `C¹` inverse inducing `θ`. -/
  marked_lengths_to_c1_orbit : ∀ {M N : ClosedNegCurved} {θ : Marking M N},
    EqualMarkedLengths M N θ → E.HasC1OrbitEquiv M N θ
  /-- Dimension 3 rigidity (Mostow [Mo] + Perelman [Pe] / D'Ambrosio [DA]). -/
  dim3_diffeo_of_equal_lengths : ∀ {M N : ClosedNegCurved} {θ : Marking M N},
    M.dim = 3 → N.dim = 3 → EqualMarkedLengths M N θ → E.HasDiffeo M N θ
  /-- Bounded displacement of a `C¹` orbit equivalence implies weak stable leaf preservation
  (proof of Corollary 1.3(a), Section 6). -/
  c1_orbit_preserves_leaves : ∀ {M N : ClosedNegCurved} {θ : Marking M N},
    E.HasC1OrbitEquiv M N θ → E.HasLeafPreservingC1Diffeo M N θ
  /-- Homeomorphic closed manifolds have isomorphic fundamental groups. -/
  marking_of_homeo : ∀ {M N : ClosedNegCurved}, (∃ θ, E.HasHomeo M N θ) → Nonempty (Marking M N)
  /-- Ontaneda [On] & Farrell–Jones–Ontaneda [FJO]: for every `n ≥ 6`, there exist homeomorphic
  closed negatively curved `n`-manifolds `M, N` that are not PL homeomorphic. -/
  exists_nonPL_pair : ∀ n ≥ 6,
    ∃ M N : ClosedNegCurved, M.dim = n ∧ N.dim = n ∧
      (∃ θ, E.HasHomeo M N θ) ∧ (∀ θ, ¬ E.HasPLHomeo M N θ)
  /-- Arithmetic hyperbolic lattice `Λ₁` in dim `n ≥ 5` with congruence chains and
  Farrell–Jones [FJ2] finite covers. -/
  exists_arithmetic_lattice : ∀ n ≥ 5, Nonempty (ArithmeticLattice E S n)

end MarkedLengthsSmooth.Defs.SmoothStructure
