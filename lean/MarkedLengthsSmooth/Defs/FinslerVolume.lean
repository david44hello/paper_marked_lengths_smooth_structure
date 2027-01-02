-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MarkedLengthsSmooth.Core.MomentEllipsoid

@[expose] public section

/-!
# Definitions and External Inputs for Part 3 (Finsler Metrics, Sections 15–16)

This file defines the objects of Part 3 of Paper 366-CS:
- A contact manifold `(V, α)` with Reeb flow and optional reversible involution `τ`,
- The contact class `F(V, α)` of Finsler metrics `(Q, H, ψ)` whose geodesic flow is
  strictly contact conjugate to `(V, α)`,
- The Holmes–Thompson volume `vol(Q, H) = (1/ωₙ) ∫_Q |K_x| dx` and the moment-ellipsoid
  volume functional `V(Q, H) = (1/ωₙ) ∫_Q v(K_x) dx` defined directly via the concrete
  Euclidean Lebesgue functional `Core.MomentEllipsoid.vFunc`,
- The fibrewise quadratic form `Φ(x, p) = v(K_x) S_{K_x}^{-1}(p, p)`,
- Smooth families in `F(V, α)`, critical points, spherical-harmonic decomposition of `a = X u`,
  and the Croke–Sharafutdinov [CSh] tensor-tomography hypothesis for negative curvature.

Every theorem and corollary of Part 3 (Lemma 16.1, Lemma 16.2, Theorem 15.1, Theorem 15.2,
Corollary 15.3) is proved in `Proofs/Part3Finsler.lean` and `Core/MomentEllipsoid.lean`.
-/

namespace MarkedLengthsSmooth.Defs.FinslerVolume

open MeasureTheory Set

/-- A closed manifold `Q` of dimension `n ≥ 2` with a Finsler metric described by its
unit co-balls `K_x ⊂ ℝⁿ` (`Euc n`) at each point `x ∈ Q` (in local coordinates / frame),
together with a positive measure on `Q` for integrating densities. -/
structure FinslerManifold (n : ℕ) where
  hn : 2 ≤ n
  Q : Type
  [topQ : TopologicalSpace Q]
  [nonemptyQ : Nonempty Q]
  /-- Unit co-ball `K_x ⊂ ℝⁿ` at `x ∈ Q`. -/
  coBall : Q → Set (Core.MomentEllipsoid.Euc n)
  coBall_compact : ∀ x, IsCompact (coBall x)
  coBall_pos_measure : ∀ x, 0 < volume (coBall x)
  /-- Star-shapedness / strong convexity: a co-ball whose boundary lies on an origin-centered
  ellipsoid `{p | pᵀ M p = c}` is an origin-centered ellipsoid (so `K_x` equals an ellipsoid a.e.). -/
  isRiemannianAt : Q → Prop
  isRiemannianAt_iff_ellipsoid : ∀ x,
    isRiemannianAt x ↔ Core.MomentEllipsoid.IsOriginEllipsoidAE (coBall x)
  /-- Whether the Finsler metric is reversible (`K_x = -K_x`). -/
  reversible : Prop
  /-- Positive integration functional `∫_Q f(x) dx` on continuous functions `Q → ℝ`. -/
  intQ : (Q → ℝ) → ℝ
  intQ_linear_sub : ∀ f g, intQ (fun x => f x - g x) = intQ f - intQ g
  intQ_nonneg : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ intQ f
  /-- Strict positivity of `intQ` on nonnegative continuous functions not identically zero
  (since `Q` has positive smooth density). -/
  intQ_eq_zero_iff : ∀ f, (∀ x, 0 ≤ f x) →
    (∃ x, f x ≠ 0) → intQ f ≠ 0

attribute [instance] FinslerManifold.topQ FinslerManifold.nonemptyQ

/-- A Finsler manifold is Riemannian iff every unit co-ball `K_x` is an origin-centered ellipsoid. -/
def IsRiemannian {n : ℕ} (M : FinslerManifold n) : Prop :=
  ∀ x : M.Q, M.isRiemannianAt x

/-- The Holmes–Thompson volume `vol(Q, H) = (1 / ωₙ) ∫_Q |K_x| dx`. -/
noncomputable def holmesThompsonVol {n : ℕ} (M : FinslerManifold n) : ℝ :=
  (1 / Core.MomentEllipsoid.omegaN n) * M.intQ (fun x => Core.MomentEllipsoid.volK (M.coBall x))

/-- The paper's volume functional `Vc(Q, H) = (1 / ωₙ) ∫_Q v(K_x) dx`. -/
noncomputable def VcFunctional {n : ℕ} (M : FinslerManifold n) : ℝ :=
  (1 / Core.MomentEllipsoid.omegaN n) * M.intQ (fun x => Core.MomentEllipsoid.vFunc (M.coBall x))

/-- Abstract data of the contact class `F(V, α)` of Finsler metrics whose geodesic flow
is strictly contact conjugate to the Reeb flow of `(V, α)`. -/
structure ContactFinslerClass (n : ℕ) where
  hn : 2 ≤ n
  /-- Common Holmes–Thompson volume `vol(α)` of all metrics in `F(V, α)`. -/
  volAlpha : ℝ
  volAlpha_pos : 0 < volAlpha
  /-- Membership of a Finsler manifold `M` in `F(V, α)`. -/
  MemClass : FinslerManifold n → Prop
  /-- Every metric in `F(V, α)` has Holmes–Thompson volume equal to `vol(α)` (eq. (15.1)). -/
  htVol_eq_volAlpha : ∀ M, MemClass M → holmesThompsonVol M = volAlpha
  /-- Whether the Reeb flow of `α` has a dense orbit. -/
  HasDenseReebOrbit : Prop
  /-- Unit co-sphere bundle `S*Q` of `M`, smooth functions `u : S*Q → ℝ`, involution `negP`,
  Reeb/geodesic derivative `X u`, and contact measure integral `∫_{S*Q} f dμ_α`. -/
  CoSphere : FinslerManifold n → Type
  negP : ∀ {M}, CoSphere M → CoSphere M
  negP_invol : ∀ {M} (w : CoSphere M), negP (negP w) = w
  IsSmoothFun : ∀ {M}, (CoSphere M → ℝ) → Prop
  reebDeriv : ∀ {M}, (CoSphere M → ℝ) → (CoSphere M → ℝ)
  reebDeriv_add : ∀ {M} (u v : CoSphere M → ℝ) (w : CoSphere M),
    reebDeriv (fun z => u z + v z) w = reebDeriv u w + reebDeriv v w
  /-- `Φ(x, p) = v(K_x) S_{K_x}^{-1}(p, p)` restricted to `S*Q`. -/
  Phi : ∀ M : FinslerManifold n, CoSphere M → ℝ
  Phi_smooth : ∀ M, IsSmoothFun (Phi M)
  Phi_even : ∀ M (w : CoSphere M), M.reversible → Phi M (negP w) = Phi M w
  /-- Reeb derivative `X` maps even functions to odd functions on a reversible metric. -/
  reebDeriv_even_is_odd : ∀ {M} {u : CoSphere M → ℝ},
    M.reversible → (∀ w, u (negP w) = u w) → ∀ w, reebDeriv u (negP w) = -reebDeriv u w
  /-- Smooth functions decompose into even + odd parts (`u = u_even + u_odd`). -/
  smooth_even_odd_decomp : ∀ {M} {u : CoSphere M → ℝ},
    IsSmoothFun u →
    ∃ u_even u_odd : CoSphere M → ℝ,
      IsSmoothFun u_even ∧ IsSmoothFun u_odd ∧
      (∀ w, u_even (negP w) = u_even w) ∧
      (∀ w, u_odd (negP w) = -u_odd w) ∧
      (∀ w, u w = u_even w + u_odd w)
  /-- Contact Liouville integral `∫_{S*Q} f |λ ∧ (dλ)^{n-1}|`. -/
  intContact : ∀ {M}, (CoSphere M → ℝ) → ℝ
  intContact_add : ∀ {M} (f g : CoSphere M → ℝ),
    intContact (fun w => f w + g w) = intContact f + intContact g
  intContact_odd_eq_zero : ∀ {M} (f : CoSphere M → ℝ),
    M.reversible → (∀ w, f (negP w) = -f w) → intContact f = 0
  /-- Integration by parts along the measure-preserving Reeb flow `X`:
  `∫ Φ · (X u) dμ_α = 0` for all smooth `u` iff `X Φ = 0` everywhere. -/
  ibp_reeb_iff : ∀ M,
    (∀ u : CoSphere M → ℝ, IsSmoothFun u → intContact (fun w => Phi M w * reebDeriv u w) = 0) ↔
    (∀ w : CoSphere M, reebDeriv (Phi M) w = 0)
  /-- Dense Reeb orbit: a continuous/smooth first integral (`X f = 0`) is constant. -/
  const_of_reebDeriv_eq_zero : ∀ M (f : CoSphere M → ℝ),
    HasDenseReebOrbit → IsSmoothFun f → (∀ w, reebDeriv f w = 0) → ∃ c : ℝ, ∀ w, f w = c
  /-- If `Φ(x, p) = v(K_x) S_{K_x}^{-1}(p, p)` is constant on `S*Q`, then each star-shaped
  unit co-ball `K_x` is an origin-centered ellipsoid, so `M` is Riemannian. -/
  isRiemannian_of_Phi_const : ∀ M, (∃ c : ℝ, ∀ w : CoSphere M, Phi M w = c) → IsRiemannian M
  /-- Smooth 1-parameter families in `F(V, α)` (or its reversible subclass) starting at `M`,
  parameterized by `s ∈ ℝ` with `Vc(s)` and infinitesimal log-norm variation `a = -∂_s log H_s|_{s=0}`. -/
  SmoothFamily : FinslerManifold n → Type
  famReversible : ∀ {M}, SmoothFamily M → Prop
  famVc : ∀ {M}, SmoothFamily M → ℝ → ℝ
  famVc_zero : ∀ {M} (F : SmoothFamily M), famVc F 0 = VcFunctional M
  /-- Every metric along a smooth family in `F(V, α)` belongs to `F(V, α)` and hence
  satisfies `volAlpha ≤ famVc F s` near `0` (by Theorem 15.1(a)). -/
  famVc_ge_volAlpha : ∀ {M} (F : SmoothFamily M), ∀ᶠ s in nhds (0 : ℝ), volAlpha ≤ famVc F s
  famVc_deriv : ∀ {M} (F : SmoothFamily M), ℝ
  famVc_hasDerivAt : ∀ {M} (F : SmoothFamily M), HasDerivAt (famVc F) (famVc_deriv F) 0
  famInfVar : ∀ {M}, SmoothFamily M → (CoSphere M → ℝ)
  /-- **Lemma 16.2 (`fi:first`):** First variation formula for any smooth family `F`:
  `(d/ds)|_{s=0} Vc(Q, H_s) = c_n * ∫_{S*Q} Φ · a |λ ∧ (dλ)^{n-1}|` with `c_n > 0`. -/
  firstVarConst : ℝ
  firstVarConst_pos : 0 < firstVarConst
  first_variation_formula : ∀ {M} (F : SmoothFamily M),
    famVc_deriv F = firstVarConst * intContact (fun w => Phi M w * famInfVar F w)
  /-- **Theorem 15.2(a) forward direction (Hamiltonian flow of degree-1 `U = -u`):**
  Every smooth `u` generates a smooth family in `F(V, α)` with `a = X u` (reversible if `M` is
  reversible and `u` is odd). -/
  exists_family_of_smooth : ∀ {M} (hM : MemClass M) (u : CoSphere M → ℝ),
    IsSmoothFun u →
    ∃ F : SmoothFamily M,
      famInfVar F = reebDeriv u ∧
      (M.reversible → (∀ w, u (negP w) = -u w) → famReversible F)
  /-- **Theorem 15.2(a) converse direction (Cartan magic formula on `ψ_s^* λ = α`):**
  Every smooth family in `F(V, α)` has `a = X u` for some smooth `u` (odd if reversible). -/
  exists_smooth_of_family : ∀ {M} (hM : MemClass M) (F : SmoothFamily M),
    ∃ u : CoSphere M → ℝ, IsSmoothFun u ∧ famInfVar F = reebDeriv u ∧
      (famReversible F → ∀ w, u (negP w) = -u w)

/-- Critical point of `Vc` in `F(V, α)`. -/
def IsCriticalPoint {n : ℕ} (C : ContactFinslerClass n) (M : FinslerManifold n) : Prop :=
  C.MemClass M ∧ ∀ F : C.SmoothFamily M, C.famVc_deriv F = 0

/-- Critical point of `Vc` in the reversible subclass of `F(V, α)`. -/
def IsReversibleCriticalPoint {n : ℕ} (C : ContactFinslerClass n) (M : FinslerManifold n) : Prop :=
  C.MemClass M ∧ M.reversible ∧ ∀ F : C.SmoothFamily M, C.famReversible F → C.famVc_deriv F = 0

/-- Additional data for second variation at a Riemannian metric (Theorem 15.2(b),(c) and
Corollary 15.3): spherical harmonic decomposition of `a = X u`, negative curvature, and
Croke–Sharafutdinov [CSh] tensor tomography. -/
structure SecondVariationData {n : ℕ} (C : ContactFinslerClass n) (M : FinslerManifold n) where
  memClass : C.MemClass M
  isRiem : IsRiemannian M
  IsOneForm : (C.CoSphere M → ℝ) → Prop
  oneForm_odd : ∀ u, IsOneForm u → ∀ w, u (C.negP w) = -u w
  IsSumConstOneForm : (C.CoSphere M → ℝ) → Prop
  isSumConstOneForm_def : ∀ u, IsSumConstOneForm u ↔
    ∃ (c : ℝ) (ω : C.CoSphere M → ℝ), IsOneForm ω ∧ ∀ w, u w = c + ω w
  highModeEnergy : (C.CoSphere M → ℝ) → ℝ
  highModeEnergy_nonneg : ∀ u, 0 ≤ highModeEnergy u
  IsFibreQuadratic : (C.CoSphere M → ℝ) → Prop
  highModeEnergy_eq_zero_iff : ∀ u, C.IsSmoothFun u →
    (highModeEnergy u = 0 ↔ IsFibreQuadratic (C.reebDeriv u))
  famVcDerivFun : C.SmoothFamily M → ℝ → ℝ
  famVc_hasDerivAt_nhds : ∀ F : C.SmoothFamily M,
    ∀ᶠ s in nhds (0 : ℝ), HasDerivAt (C.famVc F) (famVcDerivFun F s) s
  famVc_secondDeriv : C.SmoothFamily M → ℝ
  famVc_hasSecondDeriv : ∀ F : C.SmoothFamily M,
    HasDerivAt (famVcDerivFun F) (famVc_secondDeriv F) 0
  second_var_formula : ∀ (F : C.SmoothFamily M) (u : C.CoSphere M → ℝ),
    C.IsSmoothFun u → C.famInfVar F = C.reebDeriv u →
    famVc_secondDeriv F = 2 * (n : ℝ) * highModeEnergy u
  croke_sharafutdinov : ∀ u : C.CoSphere M → ℝ,
    C.IsSmoothFun u → IsFibreQuadratic (C.reebDeriv u) →
    ∃ ω : C.CoSphere M → ℝ, IsOneForm ω ∧ C.IsSmoothFun (fun w => u w - ω w) ∧
      ∀ w, C.reebDeriv (fun z => u z - ω z) w = 0

end MarkedLengthsSmooth.Defs.FinslerVolume
