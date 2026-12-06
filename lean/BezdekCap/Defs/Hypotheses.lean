/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Measure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory

/-- Critical Borell--Brascamp--Lieb marginal quasiconcavity (refereed):
    H. J. Brascamp and E. H. Lieb, *On extensions of the Brunn--Minkowski and
    Prékopa--Leindler theorems, including inequalities for log concave functions,
    and with an application to the diffusion equation*, J. Funct. Anal. 22 (1976),
    no. 4, 366--389, Theorem 3.3 (see also C. Borell, Period. Math. Hungar. 6 (1975),
    no. 2, 111--136).

    If `F : ℝ^N × ℝ → [0, ∞)` is integrable in `z ∈ ℝ^N` for every `t ∈ [-δ, δ]` and
    jointly `(-1/N)`-concave on `ℝ^N × [-δ, δ]`, then the marginal integral
    `G(t) = ∫_{ℝ^N} F(z, t) dz` is quasiconcave on `[-δ, δ]`. -/
def BorellBrascampLiebMarginal : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
  ∀ (δ : ℝ), 0 < δ →
  ∀ (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ),
    (∀ z t, 0 ≤ F z t) →
    (∀ t ∈ Icc (-δ) δ, Integrable (fun z => F z t) volume) →
    (∀ (z₀ z₁ : EuclideanSpace ℝ (Fin N)) (t₀ t₁ lam : ℝ),
      t₀ ∈ Icc (-δ) δ → t₁ ∈ Icc (-δ) δ → 0 < lam → lam < 1 →
      0 < F z₀ t₀ → 0 < F z₁ t₁ →
      ((1 - lam) * (F z₀ t₀) ^ (-(1 : ℝ) / (N : ℝ)) +
        lam * (F z₁ t₁) ^ (-(1 : ℝ) / (N : ℝ))) ^ (-(N : ℝ)) ≤
      F ((1 - lam) • z₀ + lam • z₁) ((1 - lam) * t₀ + lam * t₁)) →
    ∀ (t₀ t₁ lam : ℝ), t₀ ∈ Icc (-δ) δ → t₁ ∈ Icc (-δ) δ → 0 ≤ lam → lam ≤ 1 →
      min (∫ z, F z t₀) (∫ z, F z t₁) ≤
        ∫ z, F z ((1 - lam) * t₀ + lam * t₁)

/-- Bezdek--Schneider spherical volume--inradius inequality (refereed):
    K. Bezdek and R. Schneider, *Covering large balls with convex sets in spherical space*,
    Beiträge Algebra Geom. 51 (2010), no. 1, 229--235, Theorem 2.

    For every finite intrinsic dimension `d ≥ 2` and every closed spherically convex set
    `K ⊂ S^d`, `Vol_d(K) ≤ (Vol_d(S^d) / π) * r(K)`. -/
def BezdekSchneiderVolumeInradius : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
  ∀ (K : Set (EuclideanSpace ℝ (Fin (d + 1)))),
    IsClosedSphericallyConvex K →
    (sphereMeasure d).real K ≤
      ((sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) / Real.pi) *
        sphericalInradius K

end BezdekCap
