# Bezdek's (2013) Spherical Cap Covering Inequality Holds on the 2- and 3-Sphere (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.02`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX sources lives on `main` and at the links below).

## Papers

- **Focused article (v1.01):** *Bezdek's (2013) Spherical Cap Covering Inequality Holds on the 2- and 3-Sphere*
  - Hexagon Math: https://hexagonmath.org/2612.00530
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24866581
- **Expanded edition (v1.00):** *Expanded Version of "Bezdek's (2013) Spherical Cap Covering Inequality Holds on the 2- and 3-Sphere"*
  - Hexagon Math: https://hexagonmath.org/2612.00531
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24866573

## What is in this repository:

- [lean/](lean/) — Lean 4.35.0 formalization (library `BezdekCap`, built on Mathlib) proving unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero external hypotheses, and zero proof holes in `lean/BezdekCap/` and `lean/RegistrySolution.lean`, 28 mapped declarations covering all numbered main results and supporting statements of the focused paper (Theorems 1.1–1.4, Proposition 2.1, Lemma 3.1, Remark 3.2, Lemma 4.1, Proposition 4.2, running-text formulas, and self-contained Lean proofs of the critical Borell--Brascamp--Lieb marginal theorem and the Bezdek--Schneider spherical volume--inradius inequality), together with the Palomar Registry metadata (`formalization.yaml`), standalone Mathlib-only challenge (`RegistryChallenge.lean`), solution (`RegistrySolution.lean`), and comparator configuration (`comparator.json`). Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- [comparator/](comparator/) — 28-target companion `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 28 declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
