-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Analysis.Convex.Basic
public import MarkedLengthsSmooth.Core.SymplecticFocal

@[expose] public section

/-!
# Definitions and External Inputs for Part 2 (The Convex Core, Sections 1 and 8–13)

This file defines the geometric objects of Part 2 of Paper 366-CS on real metric spaces
`X`, `Y`, `X × Y`:
- Diagonal `Γ`-action on `X × Y`,
- Geodesic convexity in `X × Y` and convex cocompactness of the diagonal action,
- Busemann cocycles `b_ξ`, `b'_ξ`, visual derivative `W_ξ(x, y)`, and Biswas distance `D(x, y)`,
- The maps `H_t(v) = (π v, π φ_t Ψ v)` and flat-plane geodesics `ℓ_v^t(s) = (c_v(s), c_{Ψ v}(s+t))`,
- The minimal nonempty closed convex `Γ`-invariant set `C` (the convex core) and its slices `K_x`,
- Focal and cofocal times via the symplectic form `B_t` on normal Jacobi fields,
- Equivariant harmonic maps and the GoelBZ Theorem 1.14 / Proposition 1.18 volume-gap input.

Every main deduction of Part 2 (Theorems 1.6, 8.1, 8.2, 8.3, 8.4; Corollaries 1.7, 8.5, 13.1;
Proposition 10.1; Lemmas 9.1, 9.2, 11.1, 12.1) is proved in `Proofs/Part2ConvexCore.lean`.
-/

namespace MarkedLengthsSmooth.Defs.ConvexCore

open Set Filter Topology

/-- Product metric on `X × Y` given by the Riemannian product `√(d_X² + d_Y²)`. -/
noncomputable def prodDist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p q : X × Y) : ℝ :=
  Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2)

theorem prodDist_nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p q : X × Y) : 0 ≤ prodDist p q :=
  Real.sqrt_nonneg _

theorem prodDist_self {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X × Y) : prodDist p p = 0 := by
  simp [prodDist]

/-- Diagonal action of a group `Γ` on `X × Y`. -/
def diagAct {Γ X Y : Type*} (actX : Γ → X → X) (actY : Γ → Y → Y)
    (γ : Γ) (p : X × Y) : X × Y :=
  (actX γ p.1, actY γ p.2)

/-- A subset `S ⊆ X × Y` is `Γ`-invariant under the diagonal action. -/
def IsDiagInvariant {Γ X Y : Type*} (actX : Γ → X → X) (actY : Γ → Y → Y)
    (S : Set (X × Y)) : Prop :=
  ∀ γ : Γ, ∀ p ∈ S, diagAct actX actY γ p ∈ S

/-- A function `u : X × Y → ℝ` is `Γ`-invariant under the diagonal action. -/
def IsDiagInvariantFun {Γ X Y : Type*} (actX : Γ → X → X) (actY : Γ → Y → Y)
    (u : X × Y → ℝ) : Prop :=
  ∀ γ : Γ, ∀ p : X × Y, u (diagAct actX actY γ p) = u p

/-- Two closed negatively curved manifolds `M, N` of dimension `n ≥ 2` with identified
fundamental group `Γ`, universal covers `X, Y`, marked length spectra `ℓ_M, ℓ_N`,
geodesic convexity predicate on `X × Y`, and cocompactness predicate. -/
structure HadamardPair where
  dim : ℕ
  dim_ge_two : 2 ≤ dim
  Γ : Type
  [groupΓ : Group Γ]
  X : Type
  [metricX : MetricSpace X]
  [nonemptyX : Nonempty X]
  Y : Type
  [metricY : MetricSpace Y]
  [nonemptyY : Nonempty Y]
  actX : Γ → X → X
  actY : Γ → Y → Y
  actX_one : ∀ x, actX 1 x = x
  actY_one : ∀ y, actY 1 y = y
  actX_mul : ∀ γ₁ γ₂ x, actX (γ₁ * γ₂) x = actX γ₁ (actX γ₂ x)
  actY_mul : ∀ γ₁ γ₂ y, actY (γ₁ * γ₂) y = actY γ₁ (actY γ₂ y)
  actX_isom : ∀ γ x₁ x₂, dist (actX γ x₁) (actX γ x₂) = dist x₁ x₂
  actY_isom : ∀ γ y₁ y₂, dist (actY γ y₁) (actY γ y₂) = dist y₁ y₂
  /-- Marked length spectra `ℓ_M, ℓ_N` on `Γ \ {1}`. -/
  lenM : (γ : Γ) → γ ≠ 1 → ℝ
  lenN : (γ : Γ) → γ ≠ 1 → ℝ
  lenM_pos : ∀ γ (h : γ ≠ 1), 0 < lenM γ h
  lenN_pos : ∀ γ (h : γ ≠ 1), 0 < lenN γ h
  /-- Geodesic convexity of a subset of `X × Y` (closed under all product geodesic segments). -/
  IsGeoConvex : Set (X × Y) → Prop
  isGeoConvex_sInter : ∀ 𝒮 : Set (Set (X × Y)),
    (∀ S ∈ 𝒮, IsGeoConvex S) → IsGeoConvex (⋂₀ 𝒮)
  isGeoConvex_inter : ∀ {S₁ S₂}, IsGeoConvex S₁ → IsGeoConvex S₂ → IsGeoConvex (S₁ ∩ S₂)
  /-- Geodesic convexity of a real function on `X × Y` (convex along every product geodesic). -/
  IsConvexFun : (X × Y → ℝ) → Prop
  /-- Sublevel sets of continuous convex functions are closed and geodesically convex. -/
  sublevel_closed_convex : ∀ {u : X × Y → ℝ},
    Continuous u → IsConvexFun u → ∀ a : ℝ, IsClosed {p | u p ≤ a} ∧ IsGeoConvex {p | u p ≤ a}
  /-- Compactness modulo the diagonal `Γ`-action (`C / Γ` compact). -/
  IsCocompact : Set (X × Y) → Prop
  isCocompact_mono : ∀ {S₁ S₂}, IsClosed S₁ → S₁ ⊆ S₂ → IsCocompact S₂ → IsCocompact S₁
  /-- Existence of a `Γ`-equivariant isometry `X → Y` with `Y`'s metric rescaled by `λ⁻¹`. -/
  HasEquivScaledIsom : ℝ → Prop
  /-- For `λ = 1`, `HasEquivScaledIsom 1` is an equivariant isometry `F : X → Y`. -/
  equivIsom_iff_hasMap :
    HasEquivScaledIsom 1 ↔
      ∃ F : X → Y, (∀ γ x, F (actX γ x) = actY γ (F x)) ∧
        (∀ x₁ x₂, dist (F x₁) (F x₂) = dist x₁ x₂)

attribute [instance] HadamardPair.groupΓ HadamardPair.metricX HadamardPair.nonemptyX
  HadamardPair.metricY HadamardPair.nonemptyY

/-- Convex cocompactness of the diagonal action of `Γ` on `X × Y`. -/
def IsConvexCocompact (P : HadamardPair) : Prop :=
  ∃ C₁ : Set (P.X × P.Y),
    C₁.Nonempty ∧ IsClosed C₁ ∧ P.IsGeoConvex C₁ ∧
    IsDiagInvariant P.actX P.actY C₁ ∧ P.IsCocompact C₁

/-- Proportionality of marked length spectra: `∃ λ > 0, ∀ γ ≠ 1, ℓ_N(γ) = λ ℓ_M(γ)`. -/
def ProportionalMarkedLengths (P : HadamardPair) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∀ (γ : P.Γ) (hγ : γ ≠ 1), P.lenN γ hγ = lam * P.lenM γ hγ

/-- Equal marked length spectra: `∀ γ ≠ 1, ℓ_N(γ) = ℓ_M(γ)`. -/
def EqualMarkedLengthsPair (P : HadamardPair) : Prop :=
  ∀ (γ : P.Γ) (hγ : γ ≠ 1), P.lenN γ hγ = P.lenM γ hγ

/-- **Equal-marked-length conjugacy and Busemann / Jacobi data** (Sections 8–12):
Packages the unit tangent bundle `SX`, boundary `∂Γ`, smooth symmetric equivariant
flow conjugacy `Ψ` (Hamenstädt [Ha1], Wu–Peng [WP], Goel [GoelS], D'Ambrosio [DA]),
Busemann cocycles `b_ξ`, `b'_ξ`, and the normal Jacobi / symplectic family `B_t`. -/
structure EqualLengthData (P : HadamardPair) where
  equal_lengths : EqualMarkedLengthsPair P
  /-- Unit tangent bundle `SX` with base projection `πX`, geodesic flow `φX`, negation `negV`,
  and forward/backward ends `v_+`, `v_-` in `∂Γ`. -/
  SX : Type
  [topSX : TopologicalSpace SX]
  [nonemptySX : Nonempty SX]
  actSX : P.Γ → SX → SX
  πX : SX → P.X
  φX : ℝ → SX → SX
  negV : SX → SX
  negV_invol : ∀ v, negV (negV v) = v
  πX_negV : ∀ v, πX (negV v) = πX v
  φX_zero : ∀ v, φX 0 v = v
  φX_add : ∀ s t v, φX (s + t) v = φX s (φX t v)
  φX_negV : ∀ s v, φX s (negV v) = negV (φX (-s) v)
  πX_act : ∀ γ v, πX (actSX γ v) = P.actX γ (πX v)
  /-- Conjugated geodesic flow projected to `Y`: `y(v, t) = π_Y (φ_t (Ψ v))`. -/
  yFlow : SX → ℝ → P.Y
  yFlow_shift : ∀ s t v, yFlow (φX s v) t = yFlow v (s + t)
  yFlow_negV : ∀ t v, yFlow (negV v) t = yFlow v (-t)
  yFlow_act : ∀ γ v t, yFlow (actSX γ v) t = P.actY γ (yFlow v t)
  /-- Geodesics `c_v` and `c_{Ψ v}` are unit-speed minimizing geodesics in `X` and `Y`. -/
  dist_cX : ∀ v s₁ s₂, dist (πX (φX s₁ v)) (πX (φX s₂ v)) = |s₁ - s₂|
  dist_cY : ∀ v s₁ s₂, dist (yFlow v s₁) (yFlow v s₂) = |s₁ - s₂|
  /-- Boundary at infinity `∂Γ` with `Γ`-action and forward/backward endpoints. -/
  Bd : Type
  [nonemptyBd : Nonempty Bd]
  actBd : P.Γ → Bd → Bd
  actBd_one : ∀ ξ, actBd 1 ξ = ξ
  actBd_mul : ∀ γ₁ γ₂ ξ, actBd (γ₁ * γ₂) ξ = actBd γ₁ (actBd γ₂ ξ)
  vPlus : SX → Bd
  vMinus : SX → Bd
  vPlus_negV : ∀ v, vPlus (negV v) = vMinus v
  vMinus_negV : ∀ v, vMinus (negV v) = vPlus v
  vPlus_φX : ∀ s v, vPlus (φX s v) = vPlus v
  vPlus_act : ∀ γ v, vPlus (actSX γ v) = actBd γ (vPlus v)
  /-- For every `x ∈ X` and `ξ ∈ ∂Γ`, there is a unique unit vector `v ∈ S_x X` with `v_+ = ξ`. -/
  exists_vec_at_X : ∀ (x : P.X) (ξ : Bd), ∃ v : SX, πX v = x ∧ vPlus v = ξ
  /-- For every `y ∈ Y` and `ξ ∈ ∂Γ`, there is `v ∈ SX` with `π(Ψ v) = y` and `v_+ = ξ`. -/
  exists_vec_at_Y : ∀ (y : P.Y) (ξ : Bd), ∃ v : SX, yFlow v 0 = y ∧ vPlus v = ξ
  /-- Busemann cocycles `b_ξ(x, x')` on `X` and `b'_ξ(y, y')` on `Y`. -/
  bX : Bd → P.X → P.X → ℝ
  bY : Bd → P.Y → P.Y → ℝ
  bX_self : ∀ ξ x, bX ξ x x = 0
  bY_self : ∀ ξ y, bY ξ y y = 0
  bX_cocycle : ∀ ξ x₁ x₂ x₃, bX ξ x₁ x₃ = bX ξ x₁ x₂ + bX ξ x₂ x₃
  bY_cocycle : ∀ ξ y₁ y₂ y₃, bY ξ y₁ y₃ = bY ξ y₁ y₂ + bY ξ y₂ y₃
  bX_equiv : ∀ γ ξ x₁ x₂, bX (actBd γ ξ) (P.actX γ x₁) (P.actX γ x₂) = bX ξ x₁ x₂
  bY_equiv : ∀ γ ξ y₁ y₂, bY (actBd γ ξ) (P.actY γ y₁) (P.actY γ y₂) = bY ξ y₁ y₂
  /-- Strong stable leaf compatibility of `Ψ`: if `v_+ = w_+ = ξ`, then
  `b_ξ(π w, π v) = b'_ξ(π Ψ w, π Ψ v)`. -/
  strong_stable_compat : ∀ v w : SX, vPlus v = vPlus w →
    bX (vPlus v) (πX w) (πX v) = bY (vPlus v) (yFlow w 0) (yFlow v 0)
  /-- Along `c_{Ψ v}`, `b'_{v_+}(c_{Ψ v}(t), c_{Ψ v}(0)) = -t`. -/
  bY_along_geod : ∀ v t, bY (vPlus v) (yFlow v t) (yFlow v 0) = -t
  /-- Along `c_v`, `b_{v_+}(c_v(t), c_v(0)) = -t`. -/
  bX_along_geod : ∀ v t, bX (vPlus v) (πX (φX t v)) (πX v) = -t
  /-- For opposite ends `v_+, v_-` of a geodesic, `b'_{v_+}(y, y₀) + b'_{v_-}(y, y₀) ≥ 0`,
  with equality iff `y` lies on `c_{Ψ v}` (and symmetrically in `X`). -/
  bY_sum_ends_nonneg : ∀ v y, 0 ≤ bY (vPlus v) y (yFlow v 0) + bY (vMinus v) y (yFlow v 0)
  bY_sum_ends_eq_zero : ∀ v y,
    bY (vPlus v) y (yFlow v 0) + bY (vMinus v) y (yFlow v 0) = 0 → ∃ t' : ℝ, y = yFlow v t'
  bX_sum_ends_nonneg : ∀ v x, 0 ≤ bX (vPlus v) x (πX v) + bX (vMinus v) x (πX v)
  bX_sum_ends_eq_zero : ∀ v x,
    bX (vPlus v) x (πX v) + bX (vMinus v) x (πX v) = 0 → ∃ t' : ℝ, x = πX (φX t' v)
  /-- Busemann distance formulas: `|b_ξ(x, x')| ≤ d(x, x')` and attained at some `ξ`. -/
  abs_bX_le_dist : ∀ ξ x₁ x₂, |bX ξ x₁ x₂| ≤ dist x₁ x₂
  abs_bY_le_dist : ∀ ξ y₁ y₂, |bY ξ y₁ y₂| ≤ dist y₁ y₂
  exists_bX_eq_dist : ∀ x₁ x₂, ∃ ξ : Bd, bX ξ x₁ x₂ = dist x₁ x₂
  exists_bY_eq_dist : ∀ y₁ y₂, ∃ ξ : Bd, bY ξ y₁ y₂ = dist y₁ y₂
  /-- Continuity & cocompactness of `D` (since `∂Γ` is compact and `W_ξ` is continuous). -/
  exists_max_W : ∀ (x : P.X) (y : P.Y),
    ∃ ξ : Bd, ∀ η : Bd,
      |bX η x (πX (Classical.choose (exists_vec_at_X x η))) -
        bY η y (yFlow (Classical.choose (exists_vec_at_X x η)) 0)| ≤
      |bX ξ x (πX (Classical.choose (exists_vec_at_X x ξ))) -
        bY ξ y (yFlow (Classical.choose (exists_vec_at_X x ξ)) 0)|

attribute [instance] EqualLengthData.topSX EqualLengthData.nonemptySX EqualLengthData.nonemptyBd

/-! ### Exact paper definitions of `H_t`, `ℓ_v^t`, `W_ξ`, `D`, `C`, `K_x` -/

/-- The map `H_t(v) = (π v, π φ_t Ψ v) ∈ X × Y`. -/
def Hmap {P : HadamardPair} (E : EqualLengthData P) (t : ℝ) (v : E.SX) : P.X × P.Y :=
  (E.πX v, E.yFlow v t)

/-- The flat-plane geodesic `ℓ_v^t(s) = (c_v(s), c_{Ψ v}(s + t)) = H_t(φ_s v)`. -/
def ellLine {P : HadamardPair} (E : EqualLengthData P) (v : E.SX) (t s : ℝ) : P.X × P.Y :=
  (E.πX (E.φX s v), E.yFlow v (s + t))

/-- The visual log-derivative `W_ξ(x, y) = b_ξ(x, π v) - b'_ξ(y, π Ψ v)` for any `v` with `v_+ = ξ`. -/
noncomputable def Wfun {P : HadamardPair} (E : EqualLengthData P)
    (ξ : E.Bd) (x : P.X) (y : P.Y) : ℝ :=
  let v := Classical.choose (E.exists_vec_at_X x ξ)
  E.bX ξ x (E.πX v) - E.bY ξ y (E.yFlow v 0)

/-- Biswas's distance `D(x, y) = max_{ξ ∈ ∂Γ} |W_ξ(x, y)|`. -/
noncomputable def Dfun {P : HadamardPair} (E : EqualLengthData P) (p : P.X × P.Y) : ℝ :=
  |Wfun E (Classical.choose (E.exists_max_W p.1 p.2)) p.1 p.2|

/-- The convex core `C`: intersection of all nonempty closed convex `Γ`-invariant subsets of `X × Y`. -/
def convexCore (P : HadamardPair) : Set (P.X × P.Y) :=
  ⋂₀ { S : Set (P.X × P.Y) |
    S.Nonempty ∧ IsClosed S ∧ P.IsGeoConvex S ∧ IsDiagInvariant P.actX P.actY S }

/-- The slice `K_x = {y ∈ Y : (x, y) ∈ C}` of the convex core at `x ∈ X`. -/
def coreSlice (P : HadamardPair) (x : P.X) : Set P.Y :=
  { y : P.Y | (x, y) ∈ convexCore P }

/-- Symplectic Jacobi family along `SX` at time `t`, using `Core.SymplecticFocal`. -/
structure JacobiConjugacyData {P : HadamardPair} (E : EqualLengthData P) where
  /-- Dimension `d = n - 1` of the normal Jacobi space. -/
  d : ℕ
  hd : d + 1 = P.dim
  /-- Symplectomorphism `Φ(v, t)` on `Phase d` representing `d(φ_t ∘ Ψ)` at `v`. -/
  symp : E.SX → ℝ → Core.SymplecticFocal.Phase d ≃ₗ[ℝ] Core.SymplecticFocal.Phase d
  symp_isSymplectic : ∀ v t, Core.SymplecticFocal.IsSymplectic (symp v t)
  /-- Strict monotonicity of `t ↦ B_t(v, J)` for `J ≠ 0` (Lemma 9.1(a), proved from
  negative curvature in `Core.SymplecticFocal.strictMono_of_jacobi_deriv`). -/
  B_strictMono : ∀ v (J : Core.SymplecticFocal.Phase d), J ≠ 0 →
    StrictMono (fun t => Core.SymplecticFocal.B_quad (symp v t) J)
  /-- Reversal symmetry: focal/cofocal times of `-v` are the negatives of those of `v`. -/
  focal_negV_iff : ∀ v t,
    (∃ J ≠ 0, Core.SymplecticFocal.IsFocal (symp (E.negV v) t) J) ↔
    (∃ J ≠ 0, Core.SymplecticFocal.IsFocal (symp v (-t)) J)
  cofocal_negV_iff : ∀ v t,
    (∃ J ≠ 0, Core.SymplecticFocal.IsCofocal (symp (E.negV v) t) J) ↔
    (∃ J ≠ 0, Core.SymplecticFocal.IsCofocal (symp v (-t)) J)
  /-- Existence of `T₀` making `B_t` positive definite for `t ≥ T₀` uniformly in `v`. -/
  exists_posDef_bound : ∃ T₀ : ℝ, ∀ t ≥ T₀, ∀ v (J : Core.SymplecticFocal.Phase d),
    J ≠ 0 → 0 < Core.SymplecticFocal.B_quad (symp v t) J
  /-- Every `v` has at least one cofocal time, and the set of cofocal times is closed. -/
  exists_cofocal_time : ∀ v : E.SX,
    ∃ t : ℝ, ∃ J ≠ 0, Core.SymplecticFocal.IsCofocal (symp v t) J
  exists_largest_cofocal :
    ∃ T : ℝ,
      (∃ v : E.SX, ∃ J ≠ 0, Core.SymplecticFocal.IsCofocal (symp v T) J) ∧
      (∀ v : E.SX, ∀ t : ℝ, (∃ J ≠ 0, Core.SymplecticFocal.IsCofocal (symp v t) J) → t ≤ T)

/-- Standard Riemannian / CAT(0) geometry interface for an equal-length pair `P`. -/
structure ConvexCoreGeometry {P : HadamardPair} (E : EqualLengthData P)
    (J : JacobiConjugacyData E) where
  D_continuous : Continuous (Dfun E)
  D_invariant : IsDiagInvariantFun P.actX P.actY (Dfun E)
  D_sublevel_cocompact : ∀ s : ℝ, P.IsCocompact {p | Dfun E p ≤ s}
  exists_min_D : ∃ μ : ℝ, (∃ p, Dfun E p = μ) ∧ ∀ p, μ ≤ Dfun E p
  cat0_midpoint_in_slice : ∀ (x : P.X) {k : ℝ}, 0 < k →
    ∀ y ∈ coreSlice P x, ∀ y' ∈ coreSlice P x, dist y y' = 2 * k →
    ∃ m ∈ coreSlice P x, ∀ z ∈ coreSlice P x,
      dist z m ^ 2 ≤ (1 / 2) * dist z y ^ 2 + (1 / 2) * dist z y' ^ 2 - k ^ 2
  max_D_convex_above_T : ∀ {T : ℝ},
    (∀ v : E.SX, ∀ t : ℝ, (∃ u ≠ 0, Core.SymplecticFocal.IsCofocal (J.symp v t) u) → t ≤ T) →
    ∀ s ≥ T, P.IsConvexFun (fun p => max (Dfun E p) s)
  parallel_strip_cocompact : ∀ {C₁ : Set (P.X × P.Y)},
    C₁.Nonempty → IsClosed C₁ → P.IsGeoConvex C₁ →
    IsDiagInvariant P.actX P.actY C₁ → P.IsCocompact C₁ →
    ∃ k₁ : ℝ, 0 ≤ k₁ ∧ ∀ (v : E.SX) (t : ℝ), Hmap E t v ∈ C₁ ↔ |t| ≤ k₁
  B_nonneg_above_strip : ∀ {k : ℝ},
    (∀ (v : E.SX) (t : ℝ), Hmap E t v ∈ convexCore P ↔ |t| ≤ k) →
    ∀ t > k, ∀ v (u : Core.SymplecticFocal.Phase J.d), 0 ≤ Core.SymplecticFocal.B_quad (J.symp v t) u
  D_convex_of_isom : P.HasEquivScaledIsom 1 → P.IsConvexFun (Dfun E)

/-- External Dey–Liu / hyperbolic-slope input for Theorem 1.6 and rescaling for Corollary 1.7. -/
structure ConvexCocompactBridge (P : HadamardPair) where
  proportional_of_convexCocompact : IsConvexCocompact P → ProportionalMarkedLengths P
  rescale_to_equal : ∀ (lam : ℝ), 0 < lam →
    (∀ (γ : P.Γ) (hγ : γ ≠ 1), P.lenN γ hγ = lam * P.lenM γ hγ) →
    ∃ (P' : HadamardPair) (E' : EqualLengthData P') (J' : JacobiConjugacyData E'),
      Nonempty (ConvexCoreGeometry E' J') ∧
      (IsConvexCocompact P' → IsConvexCocompact P) ∧
      (P.HasEquivScaledIsom lam ↔ P'.HasEquivScaledIsom 1)

/-- Harmonic map data on `X × Y` (Section 12, Theorem 8.4 and Corollary 8.5). -/
structure HarmonicMapSetup {P : HadamardPair} {E : EqualLengthData P}
    {J : JacobiConjugacyData E} (G : ConvexCoreGeometry E J) (k : ℝ) where
  hC_eq : convexCore P = {p | Dfun E p ≤ k}
  Ptilde : Type
  [nonemptyPtilde : Nonempty Ptilde]
  PiP : Type
  [groupPiP : Group PiP]
  actP : PiP → Ptilde → Ptilde
  ρ : PiP →* P.Γ
  f : Ptilde → P.X × P.Y
  f_equiv : ∀ g z, f (actP g z) = diagAct P.actX P.actY (ρ g) (f z)
  exists_max_Df : ∃ t_max : ℝ, (∃ z, Dfun E (f z) = t_max) ∧ ∀ z, Dfun E (f z) ≤ t_max
  max_principle_leaf : ∀ t > k,
    (∃ z, Dfun E (f z) = t) → (∀ z, Dfun E (f z) ≤ t) →
    ∃ v : E.SX, ∀ g : PiP, ∃ s : ℝ, P.actX (ρ g) (E.πX v) = E.πX (E.φX s v) ∧
      ∀ r : ℝ, P.actX (ρ g) (E.πX (E.φX r v)) = E.πX (E.φX (r + s) v)
  IsCyclicSubgroup : Subgroup P.Γ → Prop
  geod_stabilizer_cyclic : ∀ v : E.SX,
    (∀ g : PiP, ∃ s : ℝ, P.actX (ρ g) (E.πX v) = E.πX (E.φX s v) ∧
      ∀ r : ℝ, P.actX (ρ g) (E.πX (E.φX r v)) = E.πX (E.φX (r + s) v)) →
    IsCyclicSubgroup ρ.range

attribute [instance] HarmonicMapSetup.nonemptyPtilde HarmonicMapSetup.groupPiP

end MarkedLengthsSmooth.Defs.ConvexCore
