# Guide to the Lean 4 Formalization (Paper 366-CS, Version 1)

The comments above the compared theorems name their hypotheses. All other comments in the library are short descriptions and do not always repeat every hypothesis. What is proved is the Lean statement below the comment.

## Reading order

1. **Unconditional Mathematical Cores (`MarkedLengthsSmooth/Core/`)** — Five completely self-contained modules proved directly from Lean's three standard axioms on concrete Mathlib types:
   - [CongruenceIndex.lean](MarkedLengthsSmooth/Core/CongruenceIndex.lean) — Group-theoretic congruence-subgroup `p`-power index divisibility (`exists_normal_finiteIndex_dvd`, `zsmul_eq_zero_of_card_dvd`) used in Corollary 1.4(b).
   - [SymplecticFocal.lean](MarkedLengthsSmooth/Core/SymplecticFocal.lean) — Finite-dimensional symplectic linear algebra on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`: canonical kernel decomposition `ker B_t = Cofocal ⊕ Focal` (`kerB_split`, `kerB_nontrivial_iff`) and strict monotonicity along negative-curvature Jacobi fields (`strictMono_of_jacobi_deriv`) used in Lemma 9.1.
   - [BarrierConvexity.lean](MarkedLengthsSmooth/Core/BarrierConvexity.lean) — Real-analysis and metric geometry cores: 1D `C²` lower-barrier convexity criterion (`convexOn_of_lower_barrier`, Proposition 10.1), CAT(0) midpoint radius bound `d(z, m) ≤ √3 k` (`cat0_midpoint_bound` + Euclidean witness `euclidean_cat0_midpoint`, Lemma 12.1), Theorem 8.2 calculus lemmas, and strict monotonicity on `[0, ε')` from `f'(0) = 0, f''(0) > 0` (`strictMonoOn_of_deriv_zero_second_deriv_pos`, Corollary 15.3).
   - [ConeVertex.lean](MarkedLengthsSmooth/Core/ConeVertex.lean) — Analytic engines of Part 1: Lemma 3.1 hyperbolic exponential separation threshold (`front_deriv_injective_threshold`), Lemma 4.1 monotone radial reparametrization (`radialReparam_isotopy`) and jointly continuous Alexander rescaling isotopy (`alexanderRescale`, `continuous_alexanderRescale`), and Lemma 4.2 moving-the-vertex-of-the-cone isotopies (`vertexShiftHomeo`, `continuous_vertexShift_param`, `zoomHomeo`, `tendsto_zoomMap_to_fderiv`).
   - [MomentEllipsoid.lean](MarkedLengthsSmooth/Core/MomentEllipsoid.lean) — Full Lebesgue-measure proof of Lemma 16.1 (`lemma_16_1_moments`) on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`): layer-cake radial ball second moment (`integral_norm_sq_ball`), bathtub rearrangement inequality (`bathtub_norm_sq`), positive definiteness of `S_K` (`momentMatrix_posDef`), spectral whitening (`exists_whitening_equiv`), affine equivariance (`vFunc_linear_image`), and equality iff origin-centered ellipsoid up to measure zero, plus the isotropic fourth-moment tensor contractions (`isotropic_fourth_moment_identities`) and exact second-variation cancellation identity (`second_variation_log_ratio`) for Theorem 15.2(b).
2. **Definitions and Typed External Inputs (`MarkedLengthsSmooth/Defs/`)**:
   - [SmoothStructure.lean](MarkedLengthsSmooth/Defs/SmoothStructure.lean) — Part 1 structures (`ClosedNegCurved`, `ManifoldEquivData`, `SmoothingTheory`, `SmoothingBundleBridge`, `ArithmeticLattice`, `PublishedPart1Inputs`).
   - [ConvexCore.lean](MarkedLengthsSmooth/Defs/ConvexCore.lean) — Part 2 structures (`HadamardPair`, `EqualLengthData`, `Hmap`, `ellLine`, `Wfun`, `Dfun`, `convexCore`, `coreSlice`, `JacobiConjugacyData`, `ConvexCoreGeometry`, `ConvexCocompactBridge`, `HarmonicMapSetup`).
   - [FinslerVolume.lean](MarkedLengthsSmooth/Defs/FinslerVolume.lean) — Part 3 structures (`FinslerManifold`, `holmesThompsonVol`, `VcFunctional`, `ContactFinslerClass`, `SecondVariationData`).
3. **Proof Modules (`MarkedLengthsSmooth/Proofs/`)**:
   - [Part1Smooth.lean](MarkedLengthsSmooth/Proofs/Part1Smooth.lean) — Proofs of Lemmas 3.1, 4.1, 4.2; Theorems 1.1, 1.2(a)–(b), special dimensions (`n = 6, 12, 56`, `n = 8` even `χ`, `n = 14` orientable), Remark 5.1; Corollaries 1.3(a)–(b), 1.4 (general, (a), (b)), and 1.5.
   - [Part2ConvexCore.lean](MarkedLengthsSmooth/Proofs/Part2ConvexCore.lean) — Proofs of Lemmas 9.1, 9.2 (directly from Busemann cocycles), 11.1, 12.1; Proposition 10.1; Theorems 1.6, 8.1(a)–(d), 8.2, 8.3 (4-way TFAE), 8.4; Corollaries 1.7, 8.5, and 13.1 (using the strict inequality `k < ρ / (√3 - 1)` with 366-BZ Theorem 1.14).
   - [Part3Finsler.lean](MarkedLengthsSmooth/Proofs/Part3Finsler.lean) — Proofs of Lemmas 16.1, 16.2; Theorems 15.1(a)–(c) (general and reversible classes), 15.2(a)–(c); Corollary 15.3.
4. **Paper Statements, Challenge, and Non-Vacuity Witnesses**:
   - [Paper/Statements.lean](MarkedLengthsSmooth/Paper/Statements.lean) — All 33 compared theorems (covering all 26 numbered statements of Paper 366-CS v1 plus 4 standalone unconditional core exports).
   - [Challenge.lean](Challenge.lean) — Exact mirrored statements importing only definitions and core types (zero proof modules), checked by Comparator.
   - [Witnesses/NonVacuity.lean](MarkedLengthsSmooth/Witnesses/NonVacuity.lean) — Concrete compiled non-vacuous witnesses across Parts 1, 2, and 3 (`witness_coneVertex`, `witness_congruenceSubgroup_trivial_inf`, `witness_symplecticFocal_dim2`, `witness_euclidean_midpoint`, `witness_unitBall_ellipsoid`, `witness_traceless_symm_2x2`, `witness_finsler_dim2_Vc_eq_htVol`).
   - [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [AUDIT.md](AUDIT.md) — Statement-by-statement map and axiom audit.

## External published and geometric inputs (typed hypotheses, zero custom axioms)

No custom Lean `axiom` declarations are used anywhere in the project. Where Paper 366-CS invokes published theorems of other authors or differential-topology/Riemannian-geometry foundations not yet formalized in Mathlib, those inputs are stated explicitly as typed fields in `Defs/`:

- **Part 1:** Kirby–Siebenmann smoothing theory `[KS]`, Kervaire–Milnor homotopy sphere groups `[KM]` and Isaksen–Wang–Xu `Θ₅₆ = 0` `[WX, IWX]`, Farrell–Jones topological rigidity & exotic hyperbolic covers `[FJ1, FJ2, FJ3]`, Gromov orbit equivalence `[Gr]`, Hamenstädt–D'Ambrosio–Wu–Peng–Goel `C¹`/smooth flow conjugacy `[Ha1, DA, WP, GoelS]`, Mostow–Perelman / D'Ambrosio 3D rigidity `[Mo, Pe, DA]`, Ontaneda / Farrell–Jones–Ontaneda non-PL negatively curved manifolds `[On, FJO]`, and standard Thom-space / Hopf degree factorization.
- **Part 2:** Dey–Liu convex-cocompact proportionality `[DL, Thm. 1.2]`, Hamenstädt / Wu–Peng / Goel / D'Ambrosio smooth symmetric conjugacy, Busemann cocycle & CAT(0) midpoint / parallel-line / harmonic-map maximum-principle interfaces, Eells–Sampson `[ES]` & Hartman `[Hart]` harmonic maps, and GoelBZ Theorem 1.14 (`cb:local`, Zenodo `25859674`) & Proposition 1.18 (`cb:meaning`).
- **Part 3:** Contact-Hamiltonian infinitesimal variation and integration-by-parts interface (`ContactFinslerClass`), spherical-harmonic second-variation bridge (`SecondVariationData`), and Croke–Sharafutdinov tensor tomography in negative curvature `[CSh]`.

## Verification summary

All checks passed on this exact source tree under Lean 4.37.1 (`leanprover/lean4:v4.37.1`):
- `lake build MarkedLengthsSmooth Challenge`: clean build of all Lean modules (0 errors, 0 `sorry` in `MarkedLengthsSmooth`).
- `lake env lean PrintAxioms.lean`: all 33 compared statements and 7 compiled witnesses depend only on Lean's three standard axioms.
- Comparator + `nanoda` (standalone and bundled): `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. All rights reserved.
