# Bezdek's (2013) Spherical Cap Covering Inequality Holds on the 2- and 3-Sphere

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Papers (Focused `v3` — Formally Verified in Lean 4 & Registered on Palomar)

- **Focused article (`v3`, 19 pages; wording update, mathematics and Lean source unchanged from `v2.01`):** `bezdek_cap_covering_focused_v3.pdf` (MD5 `6d03ae92ca3a35d6a1736214d82f7e57`)
  - Hexagon Math: https://hexagonmath.org/2612.00530
  - Zenodo (`v3`): https://doi.org/10.5281/zenodo.25455354 · Zenodo (all versions): https://doi.org/10.5281/zenodo.24866581
  - Clean self-contained LaTeX source: `tex/short/bezdek_cap_covering_focused_v3.tex` (MD5 `9391a9a3d9b7d238636cce40aa795844`)
- **Expanded edition (`v2.01`, 39 pages, outside the Lean formalization):** `bezdek_cap_covering_expanded_v2.01_be3d934f.pdf`
  - Hexagon Math: https://hexagonmath.org/2612.00531
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24866573
  - Clean self-contained LaTeX source: `tex/expanded/bezdek_cap_covering_expanded_v2.01.tex`

## Summary

Following Bezdek and Schneider's (2010) theorem for hemispheres and larger spherical caps, Károly Bezdek asked in 2013 (Problem 7.3.5 in *Lectures on Sphere Arrangements*; Problem 3 in Bezdek and Lángi, 2024) whether every finite covering of a strictly subhemispherical spherical cap `B(o, a) ⊂ S^d` (`0 < a < π/2`, `d ≥ 2`) by closed spherically convex bodies has spherical inradius sum at least `a`.

- Resolves Bezdek's problem affirmatively on both `S²` and `S³`, including for cap-clipped pieces, via an explicit inscribed weighted-centroid ball on `S³` and a cone-cylinder lift.
- Extends Bezdek and Schneider's large-cap bound (`a ≥ π/2`) to every real Hilbert sphere.
- Proves a dimension-free lower bound for all `0 < a ≤ π/2` that (combined with Bezdek and Schneider's volume bound in dimensions `4` and `5`) clears Steinhagen's inradius-to-half-width ratio by more than `0.01` in every dimension `d ≥ 4`, and isolates why `S⁴` is the first open finite dimension.
- The expanded edition adds completely analytic covering theorems in every higher finite dimension `d ≥ 4` under a contact-covariance floor and rank-four projected polar volume bounds targeting `S⁴`.

## Lean 4 Formalization & Palomar Registration

These results (focused article) are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000044&version=1 (the expanded edition lies outside the formalization).

- **[lean/](lean/)** (tagged snapshot: [`v2.00/lean`](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/tree/v2.00/lean)) — Lean 4.35.0 formalization (library `BezdekCap`, Mathlib `v4.35.0`) proving all 28 mapped declarations covering Theorems 1.1–1.4, Proposition 2.1, Lemmas 3.1 and 4.1, Remark 3.2, Proposition 4.2, and self-contained Lean proofs of the two cited classical inequalities unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero external hypotheses, and zero proof holes. Start with [lean/README.md](lean/README.md).
- **[comparator/](comparator/)** — 28-target standalone `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)). See [comparator/README.md](comparator/README.md).

## License

- Papers and LaTeX sources (`*.pdf`, `tex/`): All rights reserved.
- Lean 4 formalization and comparator code (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (51 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:48:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
