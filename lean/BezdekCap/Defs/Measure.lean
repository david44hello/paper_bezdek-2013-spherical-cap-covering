/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Sphere
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory
open scoped InnerProductSpace

/-- Canonical `d`-dimensional spherical volume measure on `S^d ⊂ ℝ^{d+1}`,
    obtained by pushing forward Mathlib's polar surface measure `volume.toSphere`
    along `Subtype.val : Metric.sphere 0 1 → EuclideanSpace ℝ (Fin (d + 1))`. -/
def sphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  Measure.map Subtype.val
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-- Canonical Euclidean Lebesgue measure on a finite-dimensional real inner product
    subspace `W`, given by `addHaar` of `stdOrthonormalBasis ℝ W` (independent of the
    choice of orthonormal basis). -/
def subspaceVolume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (W : Submodule ℝ E) : Measure W :=
  (stdOrthonormalBasis ℝ W).toBasis.addHaar

/-- Embedding of the unit `(d-1)`-sphere in `o^⊥` onto the cap rim `∂B(o, a) ⊂ S^d`:
    `ξ ↦ cos(a) • o + sin(a) • ξ`. -/
def rimMap {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ)
    (ξ : Metric.sphere (0 : (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ) 1) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  Real.cos a • o + Real.sin a • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))

/-- Canonical `(d-1)`-dimensional spherical surface measure on the cap rim `∂B(o, a) ⊂ S^d`,
    normalized by `(sin a)^(d - 1)`. -/
def rimMeasure (d : ℕ) (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  ENNReal.ofReal (Real.sin a ^ (d - 1)) •
    Measure.map (rimMap o a)
      (subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ).toSphere

/-- The `S^3` geometric functional `M(K) = Vol(K)/(2π) + (cot a)/(4π) * Area(K ∩ ∂B(o,a))`.
    At `a = π/2`, `Real.cot (π/2) = 0`, so this automatically equals `Vol(K)/(2π)`. -/
def MFunc (o : EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4))) : ℝ :=
  (sphereMeasure 3).real K / (2 * Real.pi) +
    (Real.cot a / (4 * Real.pi)) * (rimMeasure 3 o a).real (K ∩ sphericalCapRim o a)

/-- The `S^3` weighted centroid vector `Q(K) = 3 ∫_K X dV + cot(a) ∫_A X dA ∈ ℝ^4`.
    At `a = π/2`, `Real.cot (π/2) = 0`, so this automatically equals `3 ∫_K X dV`. -/
def QFunc (o : EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4))) : EuclideanSpace ℝ (Fin 4) :=
  (3 : ℝ) • (∫ X in K, X ∂(sphereMeasure 3)) +
    Real.cot a • (∫ X in K ∩ sphericalCapRim o a, X ∂(rimMeasure 3 o a))

/-- The general-`d` weighted centroid vector `Q_d(K) = d ∫_K X dV + cot(a) ∫_A X dA ∈ ℝ^{d+1}`. -/
def QFuncD (d : ℕ) (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (d : ℝ) • (∫ X in K, X ∂(sphereMeasure d)) +
    Real.cot a • (∫ X in K ∩ sphericalCapRim o a, X ∂(rimMeasure d o a))

/-- The orthogonal projection norm `s(X) = |proj_E X|` onto a linear subspace `E ⊂ ℝ^{d+1}`. -/
def projNorm {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (X : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ‖(E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1)))‖

/-- Radial `0`-homogeneous extension of `f` away from the origin: `z ↦ f(z / ‖z‖)`. -/
def radialZeroExt {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  if z = 0 then 0 else f ((‖z‖)⁻¹ • z)

/-- The spherical gradient `∇_{S^d} f` at `X ∈ S^d`, defined as the Euclidean gradient
    of the radial `0`-homogeneous extension `z ↦ f(z / ‖z‖)`. -/
def sphericalGrad {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (X : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  gradient (radialZeroExt f) X

/-- The Bezdek--Schneider volume--inradius ratio
    `R_d(a) = (π / a) * (∫_0^a sin^(d-1) x dx) / (∫_0^π sin^(d-1) x dx)`. -/
def bezdekSchneiderRatio (d : ℕ) (a : ℝ) : ℝ :=
  (Real.pi / a) *
    (∫ x in (0 : ℝ)..a, Real.sin x ^ (d - 1)) /
    (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1))

end BezdekCap
