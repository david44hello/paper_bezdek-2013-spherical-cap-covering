# Statement comparison with `lake comparator`

This directory holds the standalone statement challenge (`Challenge.lean`), the comparison configuration (`comparator.json`), and the Lake configuration (`lakefile.toml`) for comparing all 28 mapped theorem statements of `BezdekCap.Paper.Statements` against the proof library using `lake comparator`.

`Challenge.lean` imports only the definition modules (`BezdekCap.Defs.Sphere`, `BezdekCap.Defs.Measure`, and `BezdekCap.Defs.Hypotheses`) together with four targeted Mathlib modules (`Mathlib.Analysis.Calculus.ContDiff.Defs`, `Mathlib.Analysis.Convex.Function`, `Mathlib.LinearAlgebra.Dimension.Basic`, and `Mathlib.Topology.MetricSpace.Lipschitz`), and leaves all 28 theorem proofs open (`sorry`). No proof module from `BezdekCap/Proofs/` is imported. The configuration `comparator.json` permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Standard and paranoid runs

From the repository root on Linux with `lake`, `comparator`, and `bwrap` installed:

```sh
project=$(mktemp -d)
cp -R lean/BezdekCap lean/BezdekCap.lean lean/lean-toolchain lean/lake-manifest.json "$project/"
cp comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$project/"
(
  set -e
  cd "$project"
  lake comparator --config=comparator.json
  lake comparator --config=comparator.json --paranoid
)
```

## Selecting `nanoda 0.4.32`

To run the comparison with an external `nanoda 0.4.32` binary in place of the bundled kernel, add an `external_kernels` entry to a copy of `comparator.json` with `enable_nanoda` omitted or set to `false`:

```json
{
  "external_kernels": {
    "nanoda": ["/path/to/nanoda_bin"]
  }
}
```

Then run `lake comparator --config=<config>.json` and `lake comparator --config=<config>.json --paranoid` against that configuration file.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
