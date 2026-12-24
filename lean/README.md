<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-06-000044](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000044&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 6, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bezdek-2013-spherical-cap-covering/
<!-- LIVE-LINKS-END -->

# Bezdek's (2013) Spherical Cap Covering Inequality Holds on the 2- and 3-Sphere

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering). Registered on the Palomar Registry at [PALOMAR-2026-12-06-000044 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000044&version=1).

These Lean 4 proofs establish, unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero external hypotheses, and zero proof holes in `lean/BezdekCap/` and `lean/RegistrySolution.lean`, 28 mapped declarations covering all numbered main results and supporting statements of the paper: Bezdek's sharp spherical cap covering inequality on $\mathbb{S}^2$ and $\mathbb{S}^3$ with equality cases (Theorem 1.1), the concentric weighted-centroid inscribed ball theorem on $\mathbb{S}^3$ (Theorem 1.2), the dimension-free centered contact bound on arbitrary real Hilbert spheres, the Hilbert-sphere extension of Bezdek--Schneider for $\pi/2 \le a \le \pi$, and the strict $+1/100$ gap above the Steinhagen ratio in every finite dimension $d \ge 4$ (Theorem 1.3(a,b,c)), the higher-dimensional projection inequality isolating $d = 3$ cancellation (Theorem 1.4), the weighted spherical trace inequality (Proposition 2.1), the $\mathbb{S}^3$ projection inequality (Lemma 3.1), general-dimension cone-cylinder descent (Remark 3.2), the balanced supporting contact family and finite-dimensional centered contact bound (Lemma 4.1, Proposition 4.2), the Hilbert-space bipolar inradius identity, strict concavity of $B(a)$ together with strict decrease and the attained minimum $4/(3\pi)$ of $B(a)/a$ on $(0, \pi/2]$ and strict increase of $R_d(a)$ on $(0, \pi/2]$, and self-contained Lean proofs of the two cited classical inequalities used in the paper (the critical $(-1/N)$-concave Borell--Brascamp--Lieb marginal theorem and the Bezdek--Schneider spherical volume--inradius inequality).

The [guide](WHAT_TO_READ.md) identifies the precise statements, proof structure, and verification checks.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
