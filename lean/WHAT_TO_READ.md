# What to read

This guide explains what is proved in the Lean 4 formalization of *The Bolsinov--Kozlov--Fomenko (1995) conjecture on the 2-torus is false*, how the proof modules map to the paper, and how the release is checked.

## What is proved unconditionally

All 35 mapped declarations in [`BKFTorus/Paper/Statements.lean`](BKFTorus/Paper/Statements.lean) are proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero external hypotheses, and zero proof holes in `lean/BKFTorus/`:

- **Foundational framework (Section 2):** complex Wirtinger Poisson bracket (`eq_PB_complex_poisson_bracket`), hexagonal and square lattice duality and shortest nonzero vectors (`sec2_1_lattice_duality_hex_sq`), universal Riemann-invariant equivalence for all $n \ge 2$ (`lemma_2_1_riemann_invariant_equiv`), universal all-degrees Tsarev compatibility for both the nonlinear system and the linear support-function system for all $n \ge 3$ (`lemma_2_2_tsarev_compatibility_part1`, `lemma_2_2_tsarev_compatibility_part2`), and all five parts of Theorem 2.3 (`theorem_2_3_part1_curvature_signs` through `theorem_2_3_part5_isometry_fourier_invariant`: Christoffel-symbol isothermal curvature with both signs, non-existence of nonzero homogeneous linear first integrals, every degree-$\le 2$ $C^1$ polynomial first integral is $c_2 H + c_0$, functional independence of homogeneous degree-$n$ integrals on every positive energy surface, and $C^1$ Riemannian isometry invariance of $|\widehat{\Lambda}(k)|$).
- **Analytic ODE/PDE engine (Section 3):** weighted strip space membership of $\phi_0(z)=z$ (`sec3_id_mem_HInftyOdd`), explicit zero-strip-loss holomorphic difference inverse with bounds $8, 10, 12$ (`lemma_3_1_difference_inverse`), existence, uniqueness, and printed weighted-norm bounds for solutions of the 2D Darboux integral equations on $\Omega_{2\pi}$ (`lemma_3_2_part1_darboux_2d`; the arbitrary-input operator $\frac{1}{2}$-Lipschitz estimate is not exposed in the public type), and the global $d$-dimensional Goursat lift with unified slab bounds $A_3(2\pi)<8$, $A_4(2\pi)<16$, $A_6(5\pi/2)<96$ (`lemma_3_2_part2_global_volterra_lift`).
- **2D Myers--Steenrod existence implication on conformal 2-tori:** `myers_steenrod_torus` proves unconditionally that metric-space isometric $C^2$ conformal 2-tori on the same lattice admit a $C^1$ Riemannian isometry (`Nonempty (TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂) → Nonempty (C1RiemannianIsometry Γ Λ₁ Λ₂)` — the exact implication used by Theorems 1.1–1.3; internally `MyersSteenrod2D.lean` lifts the given isometry `e` with projection equality `hφ_proj`).
- **Cubic, quartic, and sextic counterexamples (Sections 4–6 & Theorems 1.1–1.3):**
  - Local holomorphic normal-form inversions with exact Jacobian determinants $-9\sqrt{3}/4$, $16$, and $|\det|=162$, first-order expansions of $\Lambda$, and $D_6$/$D_4$/$D_6$ angle symmetries (`lemma_4_1_psi3_inversion`, `sec5_1_psi4_inversion`, `sec6_1_psi6_inversion`).
  - Minimal-degree exclusion theorems on $\mathbb{T}^2_{\mathrm{sq}}$ and $\mathbb{T}^2_{\mathrm{hex}}$ (`theorem_5_1_minimal_deg4_exclusion`, `theorem_6_1_minimal_deg6_exclusion`).
  - Coupled $\frac{1}{2}$-contractions $L, L_4, L_6$ on $H^{\infty,\mathrm{odd}}_{1/10}$ (defined by the printed explicit odd-inverse formulas inside `QuasiperiodicityN3.lean`, `QuasiperiodicityN4.lean`, and `QuasiperiodicityN6.lean`, with their period increments, contraction bounds, fixed-point closeness, and exact global lattice quasiperiodicity of Propositions 4.2, 5.2, and 6.2 exported in `sec4_2_contraction_and_prop_4_2_quasiperiodicity_n3`, `sec5_2_contraction_and_prop_5_2_quasiperiodicity_n4`, and `sec6_2_contraction_and_prop_6_2_quasiperiodicity_n6`).
  - Morse--Bott profile non-degeneracy on $B_N^{\mathrm{MB}}$ (`sec4_3_BMB_profile_critical_points`), the three main counterexample theorems (`theorem_1_1_cubic_disproof`, `theorem_1_2_quartic_disproof`, `theorem_1_3_sextic_disproof`), and the three unconditional Gromov--Hausdorff topological embedding theorems (`theorem_1_1_cubic_gh_embedding`, `theorem_1_2_quartic_gh_embedding`, `theorem_1_3_sextic_gh_embedding`), giving real-analytic symmetric conformal metrics on $\mathbb{T}^2$, minimal-degree functionally independent homogeneous integrals ($n = 3, 4, 6$), exact Morse--Bott critical-circle counts ($12, 16, 24$), and topological embeddings $B_N^{\mathrm{MB}} \hookrightarrow \mathrm{GHSpace}$.
- **Additional claims & non-vacuity:** smooth-category refutation (`sec1_1_smooth_category_refutation`), the $n=5$ flat background with rational slopes $\{\infty, \pm 1, \pm 2\}$ and invertible $5\times 5$ Jacobian (`sec7_n5_flat_background_rational_slopes`), and three explicit non-vacuity witnesses (`nonvacuity_admissible_cos`, `nonvacuity_BMB`, `nonvacuity_CompatibleTS`).

## Self-contained 2D Myers--Steenrod theorem

To make the Gromov--Hausdorff topological embedding clauses (`Topology.IsEmbedding`) of Theorems 1.1, 1.2, and 1.3 completely unconditional, [`BKFTorus/Proofs/MyersSteenrod2D.lean`](BKFTorus/Proofs/MyersSteenrod2D.lean) proves the existential implication `myers_steenrod_torus : ∀ Γ, MyersSteenrodTorus Γ` (internally lifting the given metric isometry `e` with projection equality `hφ_proj`) directly from Mathlib in six elementary steps:

1. **Uniform $O(h^2)$ local Euclidean scaling** of `riemannianDist Γ Λ` for $C^1$ positive $\Gamma$-periodic conformal factors $\Lambda$.
2. **Universal-cover grid lift** of a metric isometry $e : \mathrm{TorusMetricSpace}\ \Gamma\ \Lambda_1 \simeq_i \mathrm{TorusMetricSpace}\ \Gamma\ \Lambda_2$ to a continuous bi-Lipschitz equivariant homeomorphism $\varphi : \mathbb{C} \to \mathbb{C}$ (and its inverse $\psi$ from $e^{-1}$).
3. **Uniform $O(h^2)$ local similarity approximation** on small balls via 2D inner-product polarization.
4. **Global orientation sign constancy** across $\mathbb{C} \times (0, h_0]$ via the intermediate value theorem.
5. **Morera's theorem on rectangles** ($\oint_{\partial R} \tilde\varphi(z)\,dz = 0$ via $N\times N$ subdivision) yielding a complex-differentiable primitive $\Phi$, hence holomorphicity and $C^1$ regularity of $\tilde\varphi = \Phi'$ (either $\varphi$ or $\overline{\varphi}$).
6. **Conformal metric preservation** $\Lambda_2(\varphi(z))\,\langle D\varphi_z v, D\varphi_z w\rangle = \Lambda_1(z)\,\langle v, w\rangle$ from the radial derivative limit $|\tilde\varphi'(z)| = \sqrt{\Lambda_1(z)/\Lambda_2(\varphi(z))}$.

## Where to read the code

The `BKFTorus` proof library contains 24 `.lean` files (the root import file `BKFTorus.lean` plus 23 declaration-bearing modules), accompanied on this Palomar snapshot branch by `RegistryChallenge.lean` (17 open headline statements) and `RegistrySolution.lean`:

- [`BKFTorus/Defs/Basic.lean`](BKFTorus/Defs/Basic.lean) and [`BKFTorus/Defs/TorusMetric.lean`](BKFTorus/Defs/TorusMetric.lean) — the complete trust surface of definitions (conformal metrics, Christoffel Gaussian curvature, Poisson bracket, Fourier coefficients, Morse--Bott critical circles, strip spaces, Tsarev systems, normal-form profiles, and path-length Gromov--Hausdorff metric spaces).
- [`BKFTorus/Paper/Statements.lean`](BKFTorus/Paper/Statements.lean) — all 35 formal theorem statements mapped in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv).
- [`BKFTorus/Proofs/`](BKFTorus/Proofs/) — the 20 proof modules:
  - Foundations: `LatticeAndCurvature.lean`, `RiemannInvariant.lean`, `TsarevCompatibility.lean`, `FourierExclusion.lean`, `ProfileAndGH.lean`, `MyersSteenrod2D.lean`.
  - Analytic PDE & normal-form engine: `StripDifferenceInverse.lean`, `HoloVolterraCore.lean`, `VolterraLift.lean`, `NormalForms.lean`.
  - Quasiperiodicity & Morse--Bott assembly: `QuasiperiodicityCore.lean`, `QuasiperiodicityStability.lean`, `QuasiperiodicityN3.lean`, `QuasiperiodicityN4.lean`, `QuasiperiodicityN6.lean`, `HodographAndMorseBott.lean`.
  - Main theorems: `MainTheoremsCommon.lean`, `Theorem11Cubic.lean`, `Theorem12Quartic.lean`, `Theorem13Sextic.lean`.
- [`AUDIT.md`](AUDIT.md) and [`AUDIT_NOTES.md`](AUDIT_NOTES.md) — machine-verified `#print axioms` table and formalization notes.

## Verification

This release targets Lean `v4.35.0` (Mathlib `v4.35.0`). The verification suite consists of:

- **Build, source scan, and axiom audit:** `bash scripts/check.sh` scans all Lean sources in `lean/` for forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `csimp`, `debug.skipKernelTC`, permitting `sorry` only in the Palomar challenge file `RegistryChallenge.lean`), builds the full library with `lake --no-cache build`, runs `#print axioms` on all 35 mapped declarations in `CLAIM_MAP.tsv`, and checks that `AUDIT.md` matches Lean's output byte-for-byte.
- **Whole-library kernel replay and external export checkers:** `bash scripts/kernel_replay.sh` replays all 23 declaration-bearing `.olean` modules and checks the whole-library `leanexport` with the replay suite's six independent kernels (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, its bundled `nanoda`, `con-leche`, and `con-ron`); in addition, the exported declarations are checked separately with standalone `nanoda 0.4.32`.
- **Statement comparison (`lake comparator`):** compares all 35 statements in [`comparator/Challenge.lean`](../comparator/Challenge.lean) against `BKFTorus` in the two stock modes (standard `comparator.json` and `--paranoid`) and in a third external-checker invocation configured to run `nanoda 0.4.32`. See [`comparator/README.md`](../comparator/README.md) for the exact `nanoda 0.4.32` configuration setting.

To run the two stock statement comparisons on Linux with Lake and Bubblewrap, start at the repository root and stage the files into a temporary directory:

```sh
project=$(mktemp -d)
cp -R lean/BKFTorus lean/BKFTorus.lean lean/lean-toolchain lean/lake-manifest.json "$project/"
cp comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$project/"
(
  set -e
  cd "$project"
  lake comparator --config=comparator.json
  lake comparator --config=comparator.json --paranoid
)
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
