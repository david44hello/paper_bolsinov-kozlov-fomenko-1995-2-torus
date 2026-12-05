# Kernel axiom audit

Lean reported dependencies for 35 distinct declarations in 39 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BKFTorus.Paper.eq_PB_complex_poisson_bracket` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.lemma_2_1_riemann_invariant_equiv` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.lemma_2_2_tsarev_compatibility_part1` | 8, 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.lemma_2_2_tsarev_compatibility_part2` | 9, 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.lemma_3_1_difference_inverse` | 16, 37, 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.lemma_3_2_part1_darboux_2d` | 17, 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.lemma_3_2_part2_global_volterra_lift` | 18, 37, 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.lemma_4_1_psi3_inversion` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.myers_steenrod_torus` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.nonvacuity_BMB` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.nonvacuity_CompatibleTS` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.nonvacuity_admissible_cos` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.sec1_1_smooth_category_refutation` | 34, 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.sec2_1_lattice_duality_hex_sq` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.sec3_id_mem_HInftyOdd` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.sec4_2_contraction_and_prop_4_2_quasiperiodicity_n3` | 20, 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.sec4_3_BMB_profile_critical_points` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.sec5_1_psi4_inversion` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.sec5_2_contraction_and_prop_5_2_quasiperiodicity_n4` | 26, 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.sec6_1_psi6_inversion` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.sec6_2_contraction_and_prop_6_2_quasiperiodicity_n6` | 31, 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.sec7_n5_flat_background_rational_slopes` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_1_1_cubic_disproof` | 22, 37, 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_1_1_cubic_gh_embedding` | 23, 37, 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_1_2_quartic_disproof` | 27, 37, 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_1_2_quartic_gh_embedding` | 28, 37, 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_1_3_sextic_disproof` | 32, 37, 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_1_3_sextic_gh_embedding` | 33, 37, 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_2_3_part1_curvature_signs` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_2_3_part2_no_linear_integral` | 11, 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_2_3_part3_deg_le_2_reduction` | 12, 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_2_3_part4_functional_independence` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_2_3_part5_isometry_fourier_invariant` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_5_1_minimal_deg4_exclusion` | 25, 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `BKFTorus.Paper.theorem_6_1_minimal_deg6_exclusion` | 30, 40 | `Classical.choice`, `Quot.sound`, `propext` |
