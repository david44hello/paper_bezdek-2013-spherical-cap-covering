# What to read

This guide explains what is proved in the Lean 4 formalization of *Bezdek's (2013) Spherical Cap Covering Inequality Holds on the 2- and 3-Sphere*, how the proof modules map to the paper, and how the release is checked.

## What is proved unconditionally

All 28 mapped declarations in [`BezdekCap/Paper/Statements.lean`](BezdekCap/Paper/Statements.lean) are proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero external hypotheses, and zero proof holes in `lean/BezdekCap/` and `lean/RegistrySolution.lean`:

- **Main cap covering theorems on $\mathbb{S}^2$ and $\mathbb{S}^3$ (Theorem 1.1 & Theorem 1.2):**
  - Clipping equivalence (`clipped_unclipped_equiv`), sharp cap covering inequality on $\mathbb{S}^2$ and $\mathbb{S}^3$ for all $0 < a \le \pi/2$ (`theorem_1_1_s2s3`), single-body equality (`theorem_1_1_eq_single_cap`), and multi-body lune equality at $a = \pi/2$ (`theorem_1_1_eq_lunes`).
  - Concentric weighted-centroid inscribed ball theorem on $\mathbb{S}^3$ (`theorem_1_2_s3_ball`: $\mathrm{Vol}(K) > 0$, $Q(K) \neq 0$, $B_{\mathbb{S}^3}(q, M(K)) \subseteq K$, $r(K) \ge M(K)$), together with nonnegativity (`MFunc_nonneg`), countable subadditivity (`MFunc_countable_subadditive`), exact cap volume (`vol_s3_cap`), exact rim area (`area_s3_cap_rim`), and full-cap normalization $M(B(o,a)) = a$ (`MFunc_full_cap`).
- **Dimension-free bound, Hilbert-sphere extension, and Steinhagen gap (Theorem 1.3):**
  - Contact weight identities (`contactWeight_eq_tan`, `contactWeight_pi_div_two`), dimension-free centered contact bound on arbitrary real Hilbert spheres $\mathbb{S}(\mathcal{H})$ with $\dim \mathcal{H} \ge 2$ for $0 < a \le \pi/2$ (`theorem_1_3a_hilbert_dim_free`), finite-section Hilbert-sphere extension of Bezdek--Schneider for $\pi/2 \le a \le \pi$ including cap-clipped hemisphere covers at $a = \pi/2$ (`theorem_1_3b_hilbert_large_cap`), and strict $+1/100$ gap above the Steinhagen ratio $1/c_d$ in every finite dimension $d \ge 4$ (`theorem_1_3c_steinhagen_gap`, with the $d \ge 6$ subcase from Theorem 1.3(a) alone in `theorem_1_3c_steinhagen_gap_ge_6`).
  - Supporting Section 4 results: balanced supporting contact family (`lemma_4_1_balanced_contact`), finite-dimensional centered contact bound (`proposition_4_2_finite_dim_free`, solving the $2 \times 2$ linear system $(I - P)v = b$ via positive determinant and Cramer's rule, equivalent to the paper's Neumann series), Hilbert-space bipolar inradius identity $\mathrm{dist}(0, \overline{\mathrm{conv}}\, N) = \sin r(K)$ (`hilbert_inradius_eq_dist_normal_hull`), finite-dimensional Bezdek--Schneider large-cap theorem (`bezdek_schneider_large_cap`), strict concavity of $B(a)$ together with strict decrease and attained minimum $B(\pi/2)/(\pi/2) = 4/(3\pi) > 0.4244$ of $B(a)/a$ on $(0, \pi/2]$ (`dimFreeBound_concavity_and_min`), and strict monotonicity of $R_d(a)$ on $(0, \pi/2]$ (`bezdekSchneiderRatio_strictMonoOn`).
- **Weighted spherical trace and projection inequalities (Proposition 2.1, Lemma 3.1, Remark 3.2, Theorem 1.4):**
  - Weighted spherical trace inequality on $\mathbb{S}^d$ for $d \ge 3$ and Lipschitz test functions (`proposition_2_1_bbl_trace`), $\mathbb{S}^3$ projection inequality (`lemma_3_1_s3_proj`), general-$d$ projection inequality with exact $-\frac{d-3}{1+s}$ defect (`theorem_1_4_higher_d`), and general-$d$ cone-cylinder dimensional descent (`remark_3_2_dimensional_descent`).
- **Self-contained Lean proofs of the two cited classical inequalities:**
  - Critical $(-1/N)$-concave Borell--Brascamp--Lieb marginal quasiconcavity (`borell_brascamp_lieb_marginal`, Brascamp--Lieb 1976 Thm. 3.3 / Borell 1975).
  - Bezdek--Schneider spherical volume--inradius inequality (`bezdek_schneider_vol_inradius`, Bezdek--Schneider 2010 Thm. 2) for all $d \ge 2$ (volume--inradius inequality used here; the historical characterization of equality for convex bodies is outside the mapped result).

## Self-contained proofs of the two cited classical inequalities

To make all 28 declarations completely unconditional from Lean's three standard axioms alone:

1. **Critical Borell--Brascamp--Lieb marginal theorem (`BezdekCap/Proofs/DischargeBBL1D.lean`, `BezdekCap/Proofs/DischargeBBL.lean`):** proved for every $N \ge 1$ by combining 1D Brunn--Minkowski (via compact translation and inner regularity of Lebesgue measure), `ENNReal` layer-cake integration, linear scaling on $(0, 1)$, a two-term weighted AM--GM / reverse Hölder inequality for $p \in [-1, 0)$, and coordinate induction on $N$ via Tonelli's theorem and `volume_preserving_piFinSuccAbove`.
2. **Bezdek--Schneider spherical volume--inradius theorem (`BezdekCap/Proofs/DischargeBezdekSchneider.lean`):** proved for every $d \ge 2$ by combining spherical nearest-point / Voronoi decomposition of the complement of a maximal inball with the exact 2D polar lune volume formula, followed by concavity of the spherical cap volume fraction on $[\pi/2, \pi]$ in `BezdekCap/Proofs/BezdekSchneiderCap.lean`.

## Where to read the code

- [`BezdekCap/Defs/Sphere.lean`](BezdekCap/Defs/Sphere.lean), [`BezdekCap/Defs/Measure.lean`](BezdekCap/Defs/Measure.lean), and [`BezdekCap/Defs/Hypotheses.lean`](BezdekCap/Defs/Hypotheses.lean) — the complete trust surface of definitions (unit spheres, spherical caps and rims, closed convex cones and closed spherically convex sets, spherical inradius, hemispheres and lunes, contact weight $h(r)$, $B(a)$, Steinhagen factor $c_d$, canonical spherical volume and rim surface measures, $M(K)$, $Q(K)$, $Q_d(K)$, projection norm $s(X)$, spherical gradient $\nabla_{\mathbb{S}^d} f$, $R_d(a)$, and the statements of the two classical inequalities).
- [`BezdekCap/Paper/Statements.lean`](BezdekCap/Paper/Statements.lean) — all 28 unconditional formal theorem statements mapped in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv).
- [`BezdekCap/Proofs/`](BezdekCap/Proofs/) — modular proof files organized by mathematical component:
  - Spherical geometry, equality cases, and dimensional descent: `BasicGeo.lean`, `EqualityCases.lean`, `DimDescent.lean`.
  - Classical inequalities discharged in Lean: `DischargeBBL1D.lean`, `DischargeBBL.lean`, `DischargeBezdekSchneider.lean`, `BezdekSchneiderCap.lean`.
  - Weighted spherical trace inequality (Proposition 2.1): `BBLTraceSetup.lean`, `BBLTracePolar.lean`, `BBLTraceSmooth1.lean`, `BBLTraceSmooth.lean`, `BBLTrace.lean`.
  - $\mathbb{S}^3$ measures, two-weight projection, slice coarea, inscribed ball, and $\mathbb{S}^2$/$\mathbb{S}^3$ covering (Lemma 3.1, Theorems 1.1, 1.2, 1.4): `SphereMeasure.lean`, `HigherDProj.lean`, `S3SliceCoarea.lean`, `S3SliceCoarea2.lean`, `S3Ball.lean`, `S2S3Covering.lean`.
  - Centered contact bound, Hilbert transfer, and Steinhagen gap (Lemma 4.1, Proposition 4.2, Theorem 1.3): `KKT.lean`, `FiniteDimFree.lean`, `HilbertTransfer.lean`, `SteinhagenGap.lean`.
- [`AUDIT.md`](AUDIT.md), [`AUDIT_NOTES.md`](AUDIT_NOTES.md), [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv), and [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv) — machine-verified `#print axioms` table, formalization notes, claim map, and step-by-step proof map.

## Verification

This release targets Lean `v4.35.0` (Mathlib `v4.35.0`). The verification suite consists of:

- **Build, source scan, and axiom audit:** `bash scripts/check.sh` scans all Lean sources in `lean/` for forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `csimp`, `debug.skipKernelTC`, permitting `sorry` only in the Palomar challenge file `RegistryChallenge.lean`), builds the full library with `lake --no-cache build`, runs `#print axioms` on all 28 mapped declarations in `CLAIM_MAP.tsv`, and checks that `AUDIT.md` matches Lean's output byte-for-byte.
- **Whole-library kernel replay and external export checkers:** `bash scripts/kernel_replay.sh` replays all 26 declaration-bearing `.olean` modules (plus the declaration-free parent `BezdekCap`) and runs the six configured export checkers (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, bundled `nanoda`, `con-leche`, and `con-ron`) on the whole-library `leanexport`. The verifier separately checked the retained export with standalone `nanoda 0.4.32`.
- **Statement comparison (`lake comparator`):** compares all 28 statements in [`comparator/Challenge.lean`](../comparator/Challenge.lean) against `BezdekCap` (and the self-contained Mathlib-only [`RegistryChallenge.lean`](RegistryChallenge.lean) against [`RegistrySolution.lean`](RegistrySolution.lean)) in standard mode, `--paranoid` mode, and with standalone `nanoda 0.4.32`. See [`comparator/README.md`](../comparator/README.md) for exact commands and `nanoda 0.4.32` configuration.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
