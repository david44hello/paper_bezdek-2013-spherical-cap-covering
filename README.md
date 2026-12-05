# Bezdek's (2013) Spherical Cap Covering Inequality Holds on the 2- and 3-Sphere

Author: Dave Goel

## Papers (Version 1 — Pure-Hand, Computer-Free)

- **Focused article (19 pages):** `bezdek_cap_covering_focused_v1.01_84b751cc.pdf`
  - Hexagon Math: https://hexagonmath.org/2612.00530
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24866581
  - Clean LaTeX source: `tex/short/`
- **Expanded edition (37 pages):** `bezdek_cap_covering_expanded_v1.00_15efd047.pdf`
  - Hexagon Math: https://hexagonmath.org/2612.00531
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24866573
  - Clean LaTeX source: `tex/expanded/`

## Summary

Following Bezdek and Schneider's (2010) theorem for hemispheres and larger spherical caps, Károly Bezdek asked in 2013 (Problem 7.3.5 in *Lectures on Sphere Arrangements*; Problem 3 in Bezdek and Lángi, 2024) whether every finite covering of a strictly subhemispherical spherical cap $B(o,a) \subset \mathbb{S}^d$ ($0 < a < \pi/2$, $d \ge 2$) by closed spherically convex bodies has spherical inradius sum at least $a$.

- Resolves Bezdek's problem affirmatively on both $\mathbb{S}^2$ and $\mathbb{S}^3$, including for cap-clipped pieces, via an explicit inscribed weighted-centroid ball on $\mathbb{S}^3$ and a cone-cylinder lift.
- Extends Bezdek and Schneider's large-cap bound ($a \ge \pi/2$) to every real Hilbert sphere.
- Proves a dimension-free lower bound for all $0 < a \le \pi/2$ that (combined with Bezdek and Schneider's volume bound in dimensions $4$ and $5$) clears Steinhagen's inradius-to-half-width ratio by more than $0.01$ in every dimension $d \ge 4$, and isolates why $\mathbb{S}^4$ is the first open finite dimension.
- The expanded edition adds completely analytic covering theorems in every higher finite dimension $d \ge 4$ under a contact-covariance floor and rank-four projected polar volume bounds targeting $\mathbb{S}^4$.

## Formalization Note

Version 1 consists exclusively of pure-hand, computer-free analytic proofs. Formal verification in Lean 4 and Palomar registration are planned for Version 2.

## License

Papers and LaTeX sources: All rights reserved.
