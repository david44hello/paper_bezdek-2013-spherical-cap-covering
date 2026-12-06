/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace BezdekCapRegistry

open Set MeasureTheory BigOperators
open scoped InnerProductSpace ContDiff

universe u

/-! ### Part 1: Spherical geometry definitions -/

/-- The unit sphere `S(H) = {x ∈ H | ‖x‖ = 1}` in a real inner product space `H`. -/
def unitSphere (H : Type*) [NormedAddCommGroup H] : Set H :=
  Metric.sphere (0 : H) 1

/-- The closed spherical cap `B(o, a) = {x ∈ S(H) | ⟪x, o⟫ ≥ cos a}`. -/
def sphericalCap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (o : H) (a : ℝ) : Set H :=
  {x ∈ unitSphere H | Real.cos a ≤ ⟪x, o⟫_ℝ}

/-- The rim `∂B(o, a) = {x ∈ S(H) | ⟪x, o⟫ = cos a}` of a closed spherical cap. -/
def sphericalCapRim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (o : H) (a : ℝ) : Set H :=
  {x ∈ unitSphere H | ⟪x, o⟫_ℝ = Real.cos a}

/-- A norm-closed convex cone in `H` (allowing `{0}` or `∅`). -/
def IsClosedConvexCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) : Prop :=
  IsClosed C ∧ Convex ℝ C ∧ ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C

/-- A closed spherically convex set in a closed hemisphere of `S(H)`:
    the intersection `C ∩ S(H)` of `S(H)` with a norm-closed convex cone `C`
    contained in some closed half-space `{x ∈ H | ⟪x, w⟫ ≥ 0}` with `w ∈ S(H)`. -/
def IsClosedSphericallyConvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) : Prop :=
  ∃ (C : Set H) (w : H),
    IsClosedConvexCone C ∧
    w ∈ unitSphere H ∧
    (∀ x ∈ C, (0 : ℝ) ≤ ⟪x, w⟫_ℝ) ∧
    K = C ∩ unitSphere H

/-- The spherical inradius `r(K)`: the supremum of angular radii `r ∈ [0, π]`
    of spherical balls `B(q, r)` contained in `K`, with `r(∅) = 0`. -/
def sphericalInradius {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧ ∃ q ∈ unitSphere H, sphericalCap q r ⊆ K}

/-- A closed hemisphere `{x ∈ S(H) | ⟪x, w⟫ ≥ 0}` with inward unit normal `w`. -/
def closedHemisphere {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : H) : Set H :=
  {x ∈ unitSphere H | (0 : ℝ) ≤ ⟪x, w⟫_ℝ}

/-- A spherical lune: the intersection of two closed hemispheres with inward unit normals
    `w₁, w₂ ∈ S(H)`. -/
def sphericalLune {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w₁ w₂ : H) : Set H :=
  closedHemisphere w₁ ∩ closedHemisphere w₂

/-- The normalized contact weight `h(r) = sin r / (cos r + sin r)`, which equals
    `tan r / (1 + tan r)` on `[0, π/2)` and `1` at `r = π/2`. -/
def contactWeight (r : ℝ) : ℝ :=
  Real.sin r / (Real.cos r + Real.sin r)

/-- The dimension-free lower bound function `B(a) = 2 / (2 + cot(a/2))`. -/
def dimFreeBound (a : ℝ) : ℝ :=
  2 / (2 + Real.cot (a / 2))

/-- Steinhagen's Euclidean inradius-to-half-width factor `c_d`:
    `√d` for odd `d` and `(d + 1) / √(d + 2)` for even `d`. -/
def steinhagenFactor (d : ℕ) : ℝ :=
  if Odd d then Real.sqrt (d : ℝ) else ((d : ℝ) + 1) / Real.sqrt ((d : ℝ) + 2)

/-! ### Part 2: Spherical measures, functionals, and spherical gradient -/

/-- Canonical `d`-dimensional spherical volume measure on `S^d ⊂ ℝ^{d+1}`. -/
def sphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  Measure.map Subtype.val
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-- Canonical Euclidean Lebesgue measure on a finite-dimensional real inner product
    subspace `W`, given by `addHaar` of `stdOrthonormalBasis ℝ W`. -/
def subspaceVolume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (W : Submodule ℝ E) : Measure W :=
  (stdOrthonormalBasis ℝ W).toBasis.addHaar

/-- Embedding of the unit `(d-1)`-sphere in `o^⊥` onto the cap rim `∂B(o, a) ⊂ S^d`. -/
def rimMap {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ)
    (ξ : Metric.sphere (0 : (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ) 1) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  Real.cos a • o + Real.sin a • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))

/-- Canonical `(d-1)`-dimensional spherical surface measure on the cap rim `∂B(o, a) ⊂ S^d`. -/
def rimMeasure (d : ℕ) (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  ENNReal.ofReal (Real.sin a ^ (d - 1)) •
    Measure.map (rimMap o a)
      (subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ).toSphere

/-- The `S^3` geometric functional `M(K) = Vol(K)/(2π) + (cot a)/(4π) * Area(K ∩ ∂B(o,a))`. -/
def MFunc (o : EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4))) : ℝ :=
  (sphereMeasure 3).real K / (2 * Real.pi) +
    (Real.cot a / (4 * Real.pi)) * (rimMeasure 3 o a).real (K ∩ sphericalCapRim o a)

/-- The `S^3` weighted centroid vector `Q(K) = 3 ∫_K X dV + cot(a) ∫_A X dA ∈ ℝ^4`. -/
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

/-- The spherical gradient `∇_{S^d} f` at `X ∈ S^d`. -/
def sphericalGrad {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (X : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  gradient (radialZeroExt f) X

/-- The Bezdek--Schneider volume--inradius ratio
    `R_d(a) = (π / a) * (∫_0^a sin^(d-1) x dx) / (∫_0^π sin^(d-1) x dx)`. -/
def bezdekSchneiderRatio (d : ℕ) (a : ℝ) : ℝ :=
  (Real.pi / a) *
    (∫ x in (0 : ℝ)..a, Real.sin x ^ (d - 1)) /
    (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1))

/-- Critical Borell--Brascamp--Lieb marginal quasiconcavity (Brascamp--Lieb 1976 Thm. 3.3). -/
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

/-- Bezdek--Schneider spherical volume--inradius inequality (Bezdek--Schneider 2010 Thm. 2). -/
def BezdekSchneiderVolumeInradius : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
  ∀ (K : Set (EuclideanSpace ℝ (Fin (d + 1)))),
    IsClosedSphericallyConvex K →
    (sphereMeasure d).real K ≤
      ((sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) / Real.pi) *
        sphericalInradius K

/-! ### Part 3: Unconditional theorem statements -/

theorem clipped_unclipped_equiv {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {o : H} (ho : o ∈ unitSphere H) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {m : ℕ} (K : Fin m → Set H) (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    (∀ i, IsClosedSphericallyConvex (K i ∩ sphericalCap o a)) ∧
    (sphericalCap o a ⊆ ⋃ i, (K i ∩ sphericalCap o a)) ∧
    (∑ i, sphericalInradius (K i ∩ sphericalCap o a) ≤ ∑ i, sphericalInradius (K i)) := by
  sorry

theorem theorem_1_1_s2s3
    {d : ℕ} (hd : d = 2 ∨ d = 3)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    a ≤ ∑ i, sphericalInradius (K i ∩ sphericalCap o a) ∧
    ∑ i, sphericalInradius (K i ∩ sphericalCap o a) ≤ ∑ i, sphericalInradius (K i) := by
  sorry

theorem theorem_1_1_eq_single_cap
    {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    IsClosedSphericallyConvex (sphericalCap o a) ∧
    sphericalInradius (sphericalCap o a) = a := by
  sorry

theorem theorem_1_1_eq_lunes
    {d : ℕ} (hd : 2 ≤ d)
    {o e₁ : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (he₁ : e₁ ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (horth : ⟪o, e₁⟫_ℝ = 0)
    {m : ℕ} (hm : 1 ≤ m) (θ : Fin (m + 1) → ℝ)
    (hθ0 : θ ⟨0, Nat.zero_lt_succ m⟩ = 0)
    (hθm : θ ⟨m, Nat.lt_succ_self m⟩ = Real.pi)
    (hθmono : StrictMono θ) :
    let wL : Fin m → EuclideanSpace ℝ (Fin (d + 1)) := fun i =>
      (-Real.sin (θ i.castSucc)) • e₁ + Real.cos (θ i.castSucc) • o
    let wR : Fin m → EuclideanSpace ℝ (Fin (d + 1)) := fun i =>
      Real.sin (θ i.succ) • e₁ + (-Real.cos (θ i.succ)) • o
    let L : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))) := fun i =>
      sphericalLune (wL i) (wR i)
    (∀ i, IsClosedSphericallyConvex (L i)) ∧
    (∀ i, L i ⊆ sphericalCap o (Real.pi / 2)) ∧
    (sphericalCap o (Real.pi / 2) ⊆ ⋃ i, L i) ∧
    (∑ i, sphericalInradius (L i) = Real.pi / 2) := by
  sorry

theorem theorem_1_2_s3_ball
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    {K : Set (EuclideanSpace ℝ (Fin 4))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    (hMpos : 0 < MFunc o a K) :
    0 < (sphereMeasure 3).real K ∧
    QFunc o a K ≠ 0 ∧
    let q := (‖QFunc o a K‖)⁻¹ • QFunc o a K
    q ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) ∧
    sphericalCap q (MFunc o a K) ⊆ K ∧
    MFunc o a K ≤ sphericalInradius K := by
  sorry

theorem MFunc_nonneg
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (K : Set (EuclideanSpace ℝ (Fin 4))) :
    0 ≤ MFunc o a K := by
  sorry

theorem MFunc_countable_subadditive
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (K : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (hsum : Summable (fun n => MFunc o a (K n))) :
    MFunc o a (⋃ n, K n) ≤ ∑' n, MFunc o a (K n) := by
  sorry

theorem vol_s3_cap
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    (sphereMeasure 3).real (sphericalCap o a) =
      2 * Real.pi * (a - Real.sin a * Real.cos a) := by
  sorry

theorem area_s3_cap_rim
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    (rimMeasure 3 o a).real (sphericalCapRim o a) =
      4 * Real.pi * Real.sin a ^ 2 := by
  sorry

theorem MFunc_full_cap
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    MFunc o a (sphericalCap o a) = a := by
  sorry

theorem contactWeight_eq_tan {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    contactWeight r = Real.tan r / (1 + Real.tan r) := by
  sorry

theorem contactWeight_pi_div_two :
    contactWeight (Real.pi / 2) = 1 := by
  sorry

theorem theorem_1_3a_hilbert_dim_free
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℝ H)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : H} (ho : o ∈ unitSphere H)
    {m : ℕ} (K : Fin m → Set H)
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    dimFreeBound a ≤ ∑ i, contactWeight (sphericalInradius (K i ∩ sphericalCap o a)) ∧
    ∑ i, contactWeight (sphericalInradius (K i ∩ sphericalCap o a)) ≤
      ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  sorry

theorem theorem_1_3b_hilbert_large_cap
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℝ H)
    {a : ℝ} (ha0 : Real.pi / 2 ≤ a) (ha : a ≤ Real.pi)
    {o : H} (ho : o ∈ unitSphere H)
    {m : ℕ} (K : Fin m → Set H)
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    a ≤ ∑ i, sphericalInradius (K i) ∧
    (a = Real.pi / 2 →
      Real.pi / 2 ≤ ∑ i, sphericalInradius (K i ∩ sphericalCap o (Real.pi / 2))) := by
  sorry

theorem theorem_1_3c_steinhagen_gap
    {d : ℕ} (hd : 4 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    1 / steinhagenFactor d + 1 / 100 <
      (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  sorry

theorem theorem_1_3c_steinhagen_gap_ge_6
    {d : ℕ} (hd : 6 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    1 / steinhagenFactor d + 1 / 100 <
      (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  sorry

theorem theorem_1_4_higher_d
    {d : ℕ} (hd : 3 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    (hvol : 0 < (sphereMeasure d).real K) :
    QFuncD d o a K ≠ 0 ∧
    let q := (‖QFuncD d o a K‖)⁻¹ • QFuncD d o a K
    ∀ (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))),
      Module.finrank ℝ E = 2 → q ∈ E →
      (∫ X in K,
        ((d : ℝ) - 1 - (d : ℝ) * projNorm E X - ((d : ℝ) - 3) / (1 + projNorm E X))
        ∂(sphereMeasure d)) +
      Real.cot a *
        (∫ X in K ∩ sphericalCapRim o a, (1 - projNorm E X) ∂(rimMeasure d o a)) ≤ 0 := by
  sorry

theorem proposition_2_1_bbl_trace
    {d : ℕ} (hd : 3 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    (hvol : 0 < (sphereMeasure d).real K)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (hE : Module.finrank ℝ E = 2)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (hgConv : ConvexOn ℝ (Icc 0 (1 + ε₀)) (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))))
    (hgMono : MonotoneOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)))
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hfLip : ∃ L : NNReal, LipschitzOnWith L f (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))))
    (hfMean : (∫ X in K, m (projNorm E X) * f X ∂(sphereMeasure d)) = 0) :
    (∫ X in K,
      (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2)
      ∂(sphereMeasure d)) +
    Real.cot a *
      (∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (f X) ^ 2 ∂(rimMeasure d o a)) ≤
    ∫ X in K, m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2 ∂(sphereMeasure d) := by
  sorry

theorem lemma_3_1_s3_proj
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    {K : Set (EuclideanSpace ℝ (Fin 4))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    (hvol : 0 < (sphereMeasure 3).real K) :
    QFunc o a K ≠ 0 ∧
    let q := (‖QFunc o a K‖)⁻¹ • QFunc o a K
    ∀ (E : Submodule ℝ (EuclideanSpace ℝ (Fin 4))),
      Module.finrank ℝ E = 2 → q ∈ E →
      (∫ X in K, (2 - 3 * projNorm E X) ∂(sphereMeasure 3)) +
      Real.cot a *
        (∫ X in K ∩ sphericalCapRim o a, (1 - projNorm E X) ∂(rimMeasure 3 o a)) ≤ 0 := by
  sorry

theorem remark_3_2_dimensional_descent
    {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    (hUp : ∀ (o' : EuclideanSpace ℝ (Fin (d + 2))),
      o' ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 2))) →
      ∀ (m : ℕ) (K' : Fin m → Set (EuclideanSpace ℝ (Fin (d + 2)))),
        (∀ i, IsClosedSphericallyConvex (K' i)) →
        sphericalCap o' a ⊆ ⋃ i, K' i →
        a ≤ ∑ i, sphericalInradius (K' i ∩ sphericalCap o' a)) :
    ∀ (o : EuclideanSpace ℝ (Fin (d + 1))),
      o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) →
      ∀ (m : ℕ) (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1)))),
        (∀ i, IsClosedSphericallyConvex (K i)) →
        sphericalCap o a ⊆ ⋃ i, K i →
        a ≤ ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  sorry

theorem lemma_4_1_balanced_contact
    {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    {q : EuclideanSpace ℝ (Fin (d + 1))} (hq : q ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.pi / 2)
    (hrmax : r = sphericalInradius K)
    (hball : sphericalCap q r ⊆ K) :
    ∃ (s : ℕ) (u : Fin s → EuclideanSpace ℝ (Fin (d + 1))) (lam : Fin s → ℝ),
      (∀ j, u j ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ∧ ⟪u j, q⟫_ℝ = 0) ∧
      (∀ j, 0 < lam j) ∧
      (∑ j, lam j = 1) ∧
      (∑ j, lam j • u j = 0) ∧
      (∀ X ∈ K, ∀ j, ⟪X, u j⟫_ℝ ≤ Real.tan r * ⟪X, q⟫_ℝ) := by
  sorry

theorem proposition_4_2_finite_dim_free
    {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    dimFreeBound a ≤ ∑ i, contactWeight (sphericalInradius (K i ∩ sphericalCap o a)) ∧
    ∑ i, contactWeight (sphericalInradius (K i ∩ sphericalCap o a)) ≤
      ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  sorry

theorem hilbert_inradius_eq_dist_normal_hull
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℝ H)
    {C : Set H} {w : H}
    (hC : IsClosedConvexCone C)
    (hw : w ∈ unitSphere H)
    (hCw : ∀ x ∈ C, (0 : ℝ) ≤ ⟪x, w⟫_ℝ)
    (hne : (C ∩ unitSphere H).Nonempty) :
    let N : Set H := {u ∈ unitSphere H | ∀ x ∈ C, (0 : ℝ) ≤ ⟪x, u⟫_ℝ}
    let D : Set H := closure (convexHull ℝ N)
    Metric.infDist (0 : H) D = Real.sin (sphericalInradius (C ∩ unitSphere H)) := by
  sorry

theorem bezdek_schneider_large_cap
    {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha0 : Real.pi / 2 ≤ a) (ha : a ≤ Real.pi)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    a ≤ ∑ i, sphericalInradius (K i) := by
  sorry

theorem dimFreeBound_concavity_and_min :
    StrictConcaveOn ℝ (Ioc 0 (Real.pi / 2)) dimFreeBound ∧
    StrictAntiOn (fun a => dimFreeBound a / a) (Ioc 0 (Real.pi / 2)) ∧
    (∀ a ∈ Ioc 0 (Real.pi / 2), 4 / (3 * Real.pi) ≤ dimFreeBound a / a) ∧
    dimFreeBound (Real.pi / 2) / (Real.pi / 2) = 4 / (3 * Real.pi) ∧
    (4244 : ℝ) / 10000 < 4 / (3 * Real.pi) := by
  sorry

theorem bezdekSchneiderRatio_strictMonoOn {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (bezdekSchneiderRatio d) (Ioc 0 (Real.pi / 2)) := by
  sorry

theorem borell_brascamp_lieb_marginal : BorellBrascampLiebMarginal := by
  sorry

theorem bezdek_schneider_vol_inradius : BezdekSchneiderVolumeInradius := by
  sorry

end BezdekCapRegistry
