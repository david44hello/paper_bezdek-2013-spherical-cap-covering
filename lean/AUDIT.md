# Kernel axiom audit

Lean reported dependencies for 28 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BezdekCap.MFunc_countable_subadditive` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.MFunc_full_cap` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.MFunc_nonneg` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.area_s3_cap_rim` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.bezdekSchneiderRatio_strictMonoOn` | 28, 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.bezdek_schneider_large_cap` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.bezdek_schneider_vol_inradius` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.borell_brascamp_lieb_marginal` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.clipped_unclipped_equiv` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.contactWeight_eq_tan` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.contactWeight_pi_div_two` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.dimFreeBound_concavity_and_min` | 27, 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.hilbert_inradius_eq_dist_normal_hull` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.lemma_3_1_s3_proj` | 20, 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.lemma_4_1_balanced_contact` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.proposition_2_1_bbl_trace` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.proposition_4_2_finite_dim_free` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.remark_3_2_dimensional_descent` | 21, 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.theorem_1_1_eq_lunes` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.theorem_1_1_eq_single_cap` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.theorem_1_1_s2s3` | 3, 29, 30, 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.theorem_1_2_s3_ball` | 6, 29, 30, 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.theorem_1_3a_hilbert_dim_free` | 13, 29, 30, 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.theorem_1_3b_hilbert_large_cap` | 14, 29, 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.theorem_1_3c_steinhagen_gap` | 15, 29, 30, 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.theorem_1_3c_steinhagen_gap_ge_6` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.theorem_1_4_higher_d` | 17, 29, 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `BezdekCap.vol_s3_cap` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
