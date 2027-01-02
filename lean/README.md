<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

In this partial formalization, 33 Lean statements cover the 26 numbered results of version 1 of the paper plus 4 standalone unconditional core theorems (9 proved unconditionally from Lean's three standard axioms; 24 proved given typed hypotheses for cited external results and for manifold/geometric steps of this paper's own proof that are not proved in this repository, listed below; no custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs check in Lean's kernel. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_marked_lengths_smooth_structure/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Kasilingam's (2015) Marked-Length Diffeomorphism Problem Is Solved in All Odd Dimensions

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_marked_lengths_smooth_structure).

The 26 numbered results of version 1 of the paper—Theorems 1.1, 1.2, 1.6, 8.1, 8.2, 8.3, 8.4, 15.1, 15.2; Corollaries 1.3, 1.4, 1.5, 1.7, 8.5, 13.1, 15.3; Proposition 10.1; and Lemmas 3.1, 4.1, 4.2, 9.1, 9.2, 11.1, 12.1, 16.1, 16.2—plus 4 standalone unconditional core theorems are formalized across 33 compared Lean statements in [Statements.lean](MarkedLengthsSmooth/Paper/Statements.lean) (matched against [Challenge.lean](Challenge.lean) and listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv)). Of these 33 statements, 9 are proved unconditionally from Lean's three standard axioms on concrete Mathlib types, and 24 are proved from explicit typed hypotheses for cited external results and manifold/geometric steps of this paper's own proof that are not proved in this repository (listed openly below; no custom Lean axioms and no `sorry` in `MarkedLengthsSmooth`). See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a walkthrough of the proofs, unconditional cores, non-vacuity witnesses, and machine checks.

## Results covered

| Paper result | Lean declaration(s) | Status | Assumed inputs |
| --- | --- | --- | --- |
| Theorem 1.1 (`thm:odd`) | `thm_1_1_odd` | PROVED GIVEN | Part 1 published and manifold-bundle inputs (`SmoothingTheory`, `SmoothingBundleBridge`, `PublishedPart1Inputs`: `[KS, FJ1, FJ3, Ha1, DA, WP, GoelS, Mo, Pe]`). |
| Theorem 1.2(a), (b) & special dims (`sm:main`) | `thm_1_2_sm_main_a`, `thm_1_2_sm_main_b`, `thm_1_2_special_dims` | PROVED GIVEN | `SmoothingTheory`, `SmoothingBundleBridge` (`[KS, KM, WX, IWX, FJ1, FJ3]`, Thom/Hopf factorization; analytic cores of Lemmas 3.1, 4.1, 4.2 proved unconditionally). |
| Corollary 1.3(a), (b) (`sm:flows`) | `cor_1_3_sm_flows_a`, `cor_1_3_sm_flows_b` | PROVED GIVEN | Theorem 1.2 inputs + `[Ha1, DA, WP, GoelS]` and bounded-displacement leaf preservation. |
| Corollary 1.4 (`sm:exotic`) | `cor_1_4_sm_exotic` | PROVED GIVEN | Corollary 1.3 inputs + `[Gr, On, FJO, FJ2]` and arithmetic lattice congruence chains (`p`-power index divisibility proved unconditionally in `Core.CongruenceIndex`). |
| Corollary 1.5 (`sm:out`) | `cor_1_5_sm_out` | PROVED GIVEN | Corollary 1.3(b) inputs. |
| Theorem 1.6 (`co:iff`) | `thm_1_6_co_iff` | PROVED GIVEN | `ConvexCocompactBridge` (`[DL, Thm. 1.2]` and rescaling to equal lengths + `ConvexCoreGeometry`). |
| Corollary 1.7 (`co:equivalent`) | `cor_1_7_co_equivalent` | PROVED GIVEN | Theorem 1.6 inputs. |
| Lemma 3.1 (`sm:front`, quantitative core) | `lemma_3_1_sm_front` | PROVED | None (unconditional hyperbolic exponential separation threshold on `ℝ`). |
| Lemma 4.1 (`sm:cone`, analytic core) | `lemma_4_1_sm_cone` | PROVED | None (unconditional radial reparametrization & Alexander rescaling isotopy on any real normed space). |
| Lemma 4.2 (`sm:vertex`, analytic core) | `lemma_4_2_sm_vertex` | PROVED | None (unconditional moving-the-vertex shift & uniform bounded-set linearization zoom). |
| Theorem 8.1 (`co:core`) | `thm_8_1_co_core` | PROVED GIVEN | `EqualLengthData`, `JacobiConjugacyData`, `ConvexCoreGeometry` (`[Ha1, WP, GoelS, DA]`). |
| Theorem 8.2 (`co:time`) | `thm_8_2_co_time` | PROVED GIVEN | `EqualLengthData`, `JacobiConjugacyData`, `ConvexCoreGeometry` (calculus & symplectic steps proved unconditionally). |
| Theorem 8.3 (`co:rigid`) | `thm_8_3_co_rigid` | PROVED GIVEN | Theorem 8.1 inputs (`HadamardPair`, `EqualLengthData`, `ConvexCoreGeometry`). |
| Theorem 8.4 (`co:harmonic`) | `thm_8_4_co_harmonic` | PROVED GIVEN | `HarmonicMapSetup` (strong maximum principle on `{D > k}` and cyclic geodesic stabilizers). |
| Corollary 8.5 (`co:graph`) | `cor_8_5_co_graph` | PROVED GIVEN | Eells–Sampson `[ES]` / Hartman `[Hart]` harmonic map + Theorems 8.1 and 8.3. |
| Lemma 9.1 (`co:times`) | `lemma_9_1_co_times` | PROVED GIVEN | `JacobiConjugacyData` (symplectic kernel splitting `ker B_t = Cofocal ⊕ Focal` proved unconditionally in `Core.SymplecticFocal`). |
| Lemma 9.2 (`co:dlemma`) | `lemma_9_2_co_dlemma` | PROVED GIVEN | `EqualLengthData` Busemann cocycle properties (all three parts proved directly in Lean). |
| Proposition 10.1 (`co:convex`) | `prop_10_1_co_convex` | PROVED GIVEN | `ConvexCoreGeometry` local geodesic barrier (1D `C²` lower-barrier convexity criterion proved unconditionally in `Core.BarrierConvexity`). |
| Lemma 11.1 (`co:parallel`) | `lemma_11_1_co_parallel` | PROVED GIVEN | `ConvexCoreGeometry` parallel-line strip (`H_0(SX) ⊆ C_1` for general `C_1` proved directly from Proposition 10.1). |
| Lemma 12.1 (`co:midpoint`) | `lemma_12_1_co_midpoint` | PROVED | None (unconditional CAT(0) `√3 · k` midpoint radius bound + Euclidean witness). |
| Corollary 13.1 (`co:gap`) | `cor_13_1_co_gap` | PROVED GIVEN | GoelBZ Theorem 1.14 (`cb:local`, Zenodo `25859674`) & Proposition 1.18 + Lemma 12.1 + Theorems 8.1, 8.3 (uses strict inequality `k < ρ / (√3 - 1)`). |
| Theorem 15.1 (`fi:main`) | `thm_15_1_fi_main` | PROVED GIVEN | `ContactFinslerClass` contact-Hamiltonian/IBP interface (fibrewise Lemma 16.1 proved unconditionally on Lebesgue measure; both general and reversible classes proved). |
| Theorem 15.2 (`fi:variation`) | `thm_15_2_fi_variation` | PROVED GIVEN | `ContactFinslerClass`, `SecondVariationData`, Croke–Sharafutdinov `[CSh]` (spherical-harmonic 4-tensor & log-ratio cancellation proved unconditionally in `Core.MomentEllipsoid`). |
| Corollary 15.3 (`fi:lengths`) | `cor_15_3_fi_lengths` | PROVED GIVEN | Theorem 15.2(c) inputs (strict monotonicity from `f'(0) = 0, f''(0) > 0` proved unconditionally in `Core.BarrierConvexity`). |
| Lemma 16.1 (`fi:moments`) | `lemma_16_1_fi_moments` | PROVED | None (full unconditional Lebesgue-measure proof on `EuclideanSpace ℝ (Fin n)`, `n ≥ 1`, including equality iff ellipsoid a.e.). |
| Lemma 16.2 (`fi:first`) | `lemma_16_2_fi_first` | PROVED GIVEN | `ContactFinslerClass` first-variation interface. |
| Standalone Cores | `core_congruence_index_dvd`, `core_symplectic_kerB_split`, `core_barrier_convexity`, `core_second_variation_algebra` | PROVED | None (unconditional group theory, symplectic linear algebra, 1D `C²` barrier convexity, and spherical-harmonic 4-tensor algebra). |

## What is assumed (explicit typed hypotheses, zero custom axioms)

No custom Lean `axiom` declarations appear anywhere in this repository. External published theorems and manifold/geometric interface bridges are passed explicitly as typed hypotheses in `MarkedLengthsSmooth/Defs/` and are not proved in this repository:

- **Published external theorems (not proved in this repository):** Kirby–Siebenmann smoothing theory `[KS]`; Kervaire–Milnor `[KM]` and Isaksen–Wang–Xu `[WX, IWX]` homotopy sphere groups (`Θ₆ = Θ₁₂ = Θ₅₆ = 0`, `|Θ₈| = |Θ₁₄| = 2`); Farrell–Jones topological rigidity and exotic hyperbolic covers `[FJ1, FJ2, FJ3]`; Gromov orbit equivalence `[Gr]`; Hamenstädt `[Ha1]`, D'Ambrosio `[DA, Thm. 1.2]`, Wu–Peng `[WP]`, and Goel `[GoelS]` `C¹`/smooth flow conjugacy; Mostow `[Mo]` and Perelman `[Pe]` / D'Ambrosio `[DA]` 3D rigidity; Ontaneda `[On]` and Farrell–Jones–Ontaneda `[FJO]` non-PL negatively curved manifolds; Dey–Liu `[DL, Thm. 1.2]` proportionality; Eells–Sampson `[ES]` and Hartman `[Hart]` harmonic maps; GoelBZ Theorem 1.14 (`cb:local`, Zenodo `25859674`) and Proposition 1.18 (`cb:meaning`); and Croke–Sharafutdinov `[CSh]` tensor tomography in negative curvature.
- **Own-paper manifold and geometric steps taken as typed interface inputs (not proved in this repository):** Manifold-level assembly of the front/cone/vertex isotopies into `[M, Top/O]` and Thom-space/Hopf degree factorization (`SmoothingBundleBridge`), Riemannian Hessian / index-form comparison for Proposition 10.1, CAT(0) parallel-line strip construction for cocompact sets, gradient monotonicity of `dist(·, C)`, and the strong maximum principle on `{D > k}` (`ConvexCoreGeometry`, `HarmonicMapSetup`), and the contact-Hamiltonian infinitesimal variation, first-variation integral identity, and spherical-harmonic second-variation integral bridge (`ContactFinslerClass`, `SecondVariationData`).

Meanwhile, the paper's standalone analytic, algebraic, measure-theoretic, and metric cores—including the full Lebesgue-measure proof of Lemma 16.1 (`v(K) ≥ |K|` with equality iff ellipsoid a.e.), the group-theoretic congruence-subgroup `p`-power index divisibility of Corollary 1.4(b), the symplectic kernel decomposition `ker B_t = Cofocal ⊕ Focal` of Lemma 9.1(a), the 1D `C²` lower-barrier convexity criterion of Proposition 10.1, the CAT(0) `√3 · k` midpoint radius bound of Lemma 12.1, the moving-the-vertex-of-the-cone and Alexander rescaling isotopies of Lemmas 3.1, 4.1, and 4.2, the Busemann-cocycle deductions of Lemma 9.2, the convex-core structure and 4-way rigidity equivalence of Theorems 8.1–8.3, and the isotropic fourth-moment and second-variation cancellations of Theorem 15.2(b)—are proved directly in Lean 4 on top of Mathlib.

## How to verify

Install Lean 4 (`elan`) matching [lean-toolchain](lean-toolchain) (`leanprover/lean4:v4.37.1`) and run from inside `lean/`:

```sh
lake build MarkedLengthsSmooth && lake env lean PrintAxioms.lean && lake --no-cache comparator
```

Expected final output: `Your solution is okay!` (and every theorem in `PrintAxioms.lean` depends only on Lean's three standard axioms).

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
