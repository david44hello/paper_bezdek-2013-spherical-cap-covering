# Bezdek's (2013) Spherical Cap Covering Inequality Holds on the 2- and 3-Sphere

Author: Dave Goel

## Papers (Version 2.01 — Formally Verified in Lean 4 & Registered on Palomar)

- **Focused article (19 pages):** `bezdek_cap_covering_focused_v2.01_3cdb9067.pdf`
  - Hexagon Math: https://hexagonmath.org/2612.00530
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24866581
  - Clean self-contained LaTeX source: `tex/short/bezdek_cap_covering_focused_v2.01.tex`
- **Expanded edition (39 pages):** `bezdek_cap_covering_expanded_v2.01_be3d934f.pdf`
  - Hexagon Math: https://hexagonmath.org/2612.00531
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24866573
  - Clean self-contained LaTeX source: `tex/expanded/bezdek_cap_covering_expanded_v2.01.tex`

## Summary

Following Bezdek and Schneider's (2010) theorem for hemispheres and larger spherical caps, Károly Bezdek asked in 2013 (Problem 7.3.5 in *Lectures on Sphere Arrangements*; Problem 3 in Bezdek and Lángi, 2024) whether every finite covering of a strictly subhemispherical spherical cap $B(o,a) \subset \mathbb{S}^d$ ($0 < a < \pi/2$, $d \ge 2$) by closed spherically convex bodies has spherical inradius sum at least $a$.

- Resolves Bezdek's problem affirmatively on both $\mathbb{S}^2$ and $\mathbb{S}^3$, including for cap-clipped pieces, via an explicit inscribed weighted-centroid ball on $\mathbb{S}^3$ and a cone-cylinder lift.
- Extends Bezdek and Schneider's large-cap bound ($a \ge \pi/2$) to every real Hilbert sphere.
- Proves a dimension-free lower bound for all $0 < a \le \pi/2$ that (combined with Bezdek and Schneider's volume bound in dimensions $4$ and $5$) clears Steinhagen's inradius-to-half-width ratio by more than $0.01$ in every dimension $d \ge 4$, and isolates why $\mathbb{S}^4$ is the first open finite dimension.
- The expanded edition adds completely analytic covering theorems in every higher finite dimension $d \ge 4$ under a contact-covariance floor and rank-four projected polar volume bounds targeting $\mathbb{S}^4$.

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-06-000044`, v1, trust level `high`):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000044&version=1
- **[lean/](lean/)** (tagged snapshot: [`v2.00/lean`](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/tree/v2.00/lean)) — Lean 4.35.0 formalization (library `BezdekCap`, Mathlib `v4.35.0`) proving all 28 mapped declarations covering Theorems 1.1--1.4, Proposition 2.1, Lemmas 3.1 and 4.1, Remark 3.2, Proposition 4.2, and self-contained Lean proofs of the two cited classical inequalities unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero external hypotheses, and zero proof holes, checked with `lake comparator` using `nanoda 0.4.32`. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — 28-target standalone `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)). See [comparator/README.md](comparator/README.md).

## License

- Papers and LaTeX sources (`*.pdf`, `tex/`): All rights reserved.
- Lean 4 formalization and comparator code (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
