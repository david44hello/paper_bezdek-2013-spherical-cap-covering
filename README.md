# Bezdek's (2013) Spherical Cap Covering Inequality Holds on the 2- and 3-Sphere

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Paper (v5)

- **Focused article (v5, 16 pages):** `bezdek_cap_covering_focused_v5.pdf`
  - Permanent record: https://mathpreprints.org/SPAKV.BXXWI
  - Hexagon Math: https://hexagonmath.org/2612.00530
  - Zenodo (v5): https://doi.org/10.5281/zenodo.25678764 · Zenodo (all versions): https://doi.org/10.5281/zenodo.24866581
  - Public LaTeX source: `tex/short/bezdek_cap_covering_focused_v5.tex`
- **Expanded edition (`v3`, 39 pages):** `bezdek_cap_covering_expanded_v3.pdf`
  - Permanent record: https://mathpreprints.org/GFMCP.HVNTZ
  - Hexagon Math: https://hexagonmath.org/2612.00531
  - Zenodo (v3): https://doi.org/10.5281/zenodo.25570487 · Zenodo (all versions): https://doi.org/10.5281/zenodo.24866573
  - Clean self-contained LaTeX source: `tex/expanded/bezdek_cap_covering_expanded_v3.tex`

## Summary

Following Bezdek and Schneider's (2010) theorem for hemispheres and larger spherical caps, Károly Bezdek asked in 2013 (Problem 7.3.5 in *Lectures on Sphere Arrangements*; Problem 3 in Bezdek and Lángi, 2024) whether every finite covering of a strictly subhemispherical spherical cap `B(o, a) ⊂ S^d` (`0 < a < π/2`, `d ≥ 2`) by closed spherically convex bodies has spherical inradius sum at least `a`.

- Resolves Bezdek's problem affirmatively on both `S²` and `S³`, including for cap-clipped pieces, via an explicit inscribed weighted-centroid ball on `S³` and a cone-cylinder lift.
- Extends Bezdek and Schneider's large-cap bound (`a ≥ π/2`) to every real Hilbert sphere.
- Proves a dimension-free lower bound for all `0 < a ≤ π/2` that (combined with Bezdek and Schneider's volume bound in dimensions `4` and `5`) clears Steinhagen's inradius-to-half-width ratio by more than `0.01` in every dimension `d ≥ 4`, and isolates why `S⁴` is the first open finite dimension.
- The expanded edition adds completely analytic covering theorems in every higher finite dimension `d ≥ 4` under a contact-covariance floor and rank-four projected polar volume bounds targeting `S⁴`.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000044&version=1 ). All 28 checked statements (Part I results comprising Theorems 1.1–1.4, Proposition 2.1, Lemmas 3.1 and 4.1, Remark 3.2, Proposition 4.2, the in-text spherical cap, contact-weight, and Hilbert-space identities, and the cited Borell–Brascamp–Lieb and Bezdek–Schneider inequalities used in Part I, with countable subadditivity formalized for families with summable M-values) are proved unconditionally using only Lean's three standard axioms. All results of Parts II and III (higher-dimensional covariance covering theorems and rank-four projected polar volume bounds beyond Part I) and open Conjecture 6.1 and Open Problem 6.2 are not formalized as stated.

## License

- Papers and LaTeX sources (`*.pdf`, `tex/`): All rights reserved.
- Lean 4 formalization and comparator code (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/blob/main/timestamps/v3/SHA256SUMS.txt) (51 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:48:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:42:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:11:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981814** (`2026-12-27 08:27:00 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/blob/main/timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/blob/main/timestamps/expanded-v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:04:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
