/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Paper.Statements

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section

namespace BezdekCapRegistry

open Set MeasureTheory BigOperators
open scoped InnerProductSpace ContDiff

universe u

/-! ### Part 1: Spherical geometry definitions (definitionally identical to `BezdekCap`) -/

def unitSphere (H : Type*) [NormedAddCommGroup H] : Set H :=
  Metric.sphere (0 : H) 1

def sphericalCap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (o : H) (a : ℝ) : Set H :=
  {x ∈ unitSphere H | Real.cos a ≤ ⟪x, o⟫_ℝ}

def sphericalCapRim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (o : H) (a : ℝ) : Set H :=
  {x ∈ unitSphere H | ⟪x, o⟫_ℝ = Real.cos a}

def IsClosedConvexCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) : Prop :=
  IsClosed C ∧ Convex ℝ C ∧ ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C

def IsClosedSphericallyConvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) : Prop :=
  ∃ (C : Set H) (w : H),
    IsClosedConvexCone C ∧
    w ∈ unitSphere H ∧
    (∀ x ∈ C, (0 : ℝ) ≤ ⟪x, w⟫_ℝ) ∧
    K = C ∩ unitSphere H

def sphericalInradius {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧ ∃ q ∈ unitSphere H, sphericalCap q r ⊆ K}

def closedHemisphere {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : H) : Set H :=
  {x ∈ unitSphere H | (0 : ℝ) ≤ ⟪x, w⟫_ℝ}

def sphericalLune {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w₁ w₂ : H) : Set H :=
  closedHemisphere w₁ ∩ closedHemisphere w₂

def contactWeight (r : ℝ) : ℝ :=
  Real.sin r / (Real.cos r + Real.sin r)

def dimFreeBound (a : ℝ) : ℝ :=
  2 / (2 + Real.cot (a / 2))

def steinhagenFactor (d : ℕ) : ℝ :=
  if Odd d then Real.sqrt (d : ℝ) else ((d : ℝ) + 1) / Real.sqrt ((d : ℝ) + 2)

/-! ### Part 2: Spherical measures, functionals, and spherical gradient -/

def sphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  Measure.map Subtype.val
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

def subspaceVolume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (W : Submodule ℝ E) : Measure W :=
  (stdOrthonormalBasis ℝ W).toBasis.addHaar

def rimMap {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ)
    (ξ : Metric.sphere (0 : (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ) 1) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  Real.cos a • o + Real.sin a • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))

def rimMeasure (d : ℕ) (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  ENNReal.ofReal (Real.sin a ^ (d - 1)) •
    Measure.map (rimMap o a)
      (subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ).toSphere

def MFunc (o : EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4))) : ℝ :=
  (sphereMeasure 3).real K / (2 * Real.pi) +
    (Real.cot a / (4 * Real.pi)) * (rimMeasure 3 o a).real (K ∩ sphericalCapRim o a)

def QFunc (o : EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4))) : EuclideanSpace ℝ (Fin 4) :=
  (3 : ℝ) • (∫ X in K, X ∂(sphereMeasure 3)) +
    Real.cot a • (∫ X in K ∩ sphericalCapRim o a, X ∂(rimMeasure 3 o a))

def QFuncD (d : ℕ) (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (d : ℝ) • (∫ X in K, X ∂(sphereMeasure d)) +
    Real.cot a • (∫ X in K ∩ sphericalCapRim o a, X ∂(rimMeasure d o a))

def projNorm {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (X : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ‖(E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1)))‖

def radialZeroExt {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  if z = 0 then 0 else f ((‖z‖)⁻¹ • z)

def sphericalGrad {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (X : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  gradient (radialZeroExt f) X

def bezdekSchneiderRatio (d : ℕ) (a : ℝ) : ℝ :=
  (Real.pi / a) *
    (∫ x in (0 : ℝ)..a, Real.sin x ^ (d - 1)) /
    (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1))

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

def BezdekSchneiderVolumeInradius : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
  ∀ (K : Set (EuclideanSpace ℝ (Fin (d + 1)))),
    IsClosedSphericallyConvex K →
    (sphereMeasure d).real K ≤
      ((sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) / Real.pi) *
        sphericalInradius K

/-! ### Part 3: Direct bridge to `BezdekCap.Paper.Statements` -/

theorem clipped_unclipped_equiv {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {o : H} (ho : o ∈ unitSphere H) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {m : ℕ} (K : Fin m → Set H) (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    (∀ i, IsClosedSphericallyConvex (K i ∩ sphericalCap o a)) ∧
    (sphericalCap o a ⊆ ⋃ i, (K i ∩ sphericalCap o a)) ∧
    (∑ i, sphericalInradius (K i ∩ sphericalCap o a) ≤ ∑ i, sphericalInradius (K i)) :=
  BezdekCap.clipped_unclipped_equiv ho ha0 ha K hK hcov

theorem theorem_1_1_s2s3
    {d : ℕ} (hd : d = 2 ∨ d = 3)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    a ≤ ∑ i, sphericalInradius (K i ∩ sphericalCap o a) ∧
    ∑ i, sphericalInradius (K i ∩ sphericalCap o a) ≤ ∑ i, sphericalInradius (K i) :=
  BezdekCap.theorem_1_1_s2s3 hd ha0 ha ho K hK hcov

theorem theorem_1_1_eq_single_cap
    {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    IsClosedSphericallyConvex (sphericalCap o a) ∧
    sphericalInradius (sphericalCap o a) = a :=
  BezdekCap.theorem_1_1_eq_single_cap hd ha0 ha ho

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
    (∑ i, sphericalInradius (L i) = Real.pi / 2) :=
  BezdekCap.theorem_1_1_eq_lunes hd ho he₁ horth hm θ hθ0 hθm hθmono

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
    MFunc o a K ≤ sphericalInradius K :=
  BezdekCap.theorem_1_2_s3_ball ha0 ha ho hK hKsub hMpos

theorem MFunc_nonneg
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (K : Set (EuclideanSpace ℝ (Fin 4))) :
    0 ≤ MFunc o a K :=
  BezdekCap.MFunc_nonneg ha0 ha K

theorem MFunc_countable_subadditive
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (K : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (hsum : Summable (fun n => MFunc o a (K n))) :
    MFunc o a (⋃ n, K n) ≤ ∑' n, MFunc o a (K n) :=
  BezdekCap.MFunc_countable_subadditive ha0 ha K hsum

theorem vol_s3_cap
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    (sphereMeasure 3).real (sphericalCap o a) =
      2 * Real.pi * (a - Real.sin a * Real.cos a) :=
  BezdekCap.vol_s3_cap ha0 ha ho

theorem area_s3_cap_rim
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    (rimMeasure 3 o a).real (sphericalCapRim o a) =
      4 * Real.pi * Real.sin a ^ 2 :=
  BezdekCap.area_s3_cap_rim ha0 ha ho

theorem MFunc_full_cap
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    MFunc o a (sphericalCap o a) = a :=
  BezdekCap.MFunc_full_cap ha0 ha ho

theorem contactWeight_eq_tan {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    contactWeight r = Real.tan r / (1 + Real.tan r) :=
  BezdekCap.contactWeight_eq_tan hr0 hr

theorem contactWeight_pi_div_two :
    contactWeight (Real.pi / 2) = 1 :=
  BezdekCap.contactWeight_pi_div_two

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
      ∑ i, sphericalInradius (K i ∩ sphericalCap o a) :=
  BezdekCap.theorem_1_3a_hilbert_dim_free hdim ha0 ha ho K hK hcov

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
      Real.pi / 2 ≤ ∑ i, sphericalInradius (K i ∩ sphericalCap o (Real.pi / 2))) :=
  BezdekCap.theorem_1_3b_hilbert_large_cap hdim ha0 ha ho K hK hcov

theorem theorem_1_3c_steinhagen_gap
    {d : ℕ} (hd : 4 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    1 / steinhagenFactor d + 1 / 100 <
      (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) :=
  BezdekCap.theorem_1_3c_steinhagen_gap hd ha0 ha ho K hK hcov

theorem theorem_1_3c_steinhagen_gap_ge_6
    {d : ℕ} (hd : 6 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    1 / steinhagenFactor d + 1 / 100 <
      (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) :=
  BezdekCap.theorem_1_3c_steinhagen_gap_ge_6 hd ha0 ha ho K hK hcov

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
        (∫ X in K ∩ sphericalCapRim o a, (1 - projNorm E X) ∂(rimMeasure d o a)) ≤ 0 :=
  BezdekCap.theorem_1_4_higher_d hd ha0 ha ho hK hKsub hvol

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
    ∫ X in K, m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2 ∂(sphereMeasure d) :=
  BezdekCap.proposition_2_1_bbl_trace hd ha0 ha ho hK hKsub hvol E hE hε₀ hmSmooth hmPos hgConv hgMono hfLip hfMean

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
        (∫ X in K ∩ sphericalCapRim o a, (1 - projNorm E X) ∂(rimMeasure 3 o a)) ≤ 0 :=
  BezdekCap.lemma_3_1_s3_proj ha0 ha ho hK hKsub hvol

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
        a ≤ ∑ i, sphericalInradius (K i ∩ sphericalCap o a) :=
  BezdekCap.remark_3_2_dimensional_descent hd ha0 ha hUp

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
      (∀ X ∈ K, ∀ j, ⟪X, u j⟫_ℝ ≤ Real.tan r * ⟪X, q⟫_ℝ) :=
  BezdekCap.lemma_4_1_balanced_contact hd ha0 ha ho hK hKsub hq hr0 hr hrmax hball

theorem proposition_4_2_finite_dim_free
    {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    dimFreeBound a ≤ ∑ i, contactWeight (sphericalInradius (K i ∩ sphericalCap o a)) ∧
    ∑ i, contactWeight (sphericalInradius (K i ∩ sphericalCap o a)) ≤
      ∑ i, sphericalInradius (K i ∩ sphericalCap o a) :=
  BezdekCap.proposition_4_2_finite_dim_free hd ha0 ha ho K hK hcov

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
    Metric.infDist (0 : H) D = Real.sin (sphericalInradius (C ∩ unitSphere H)) :=
  BezdekCap.hilbert_inradius_eq_dist_normal_hull hdim hC hw hCw hne

theorem bezdek_schneider_large_cap
    {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha0 : Real.pi / 2 ≤ a) (ha : a ≤ Real.pi)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    a ≤ ∑ i, sphericalInradius (K i) :=
  BezdekCap.bezdek_schneider_large_cap hd ha0 ha ho K hK hcov

theorem dimFreeBound_concavity_and_min :
    StrictConcaveOn ℝ (Ioc 0 (Real.pi / 2)) dimFreeBound ∧
    StrictAntiOn (fun a => dimFreeBound a / a) (Ioc 0 (Real.pi / 2)) ∧
    (∀ a ∈ Ioc 0 (Real.pi / 2), 4 / (3 * Real.pi) ≤ dimFreeBound a / a) ∧
    dimFreeBound (Real.pi / 2) / (Real.pi / 2) = 4 / (3 * Real.pi) ∧
    (4244 : ℝ) / 10000 < 4 / (3 * Real.pi) :=
  BezdekCap.dimFreeBound_concavity_and_min

theorem bezdekSchneiderRatio_strictMonoOn {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (bezdekSchneiderRatio d) (Ioc 0 (Real.pi / 2)) :=
  BezdekCap.bezdekSchneiderRatio_strictMonoOn hd

theorem borell_brascamp_lieb_marginal : BorellBrascampLiebMarginal :=
  BezdekCap.borell_brascamp_lieb_marginal

theorem bezdek_schneider_vol_inradius : BezdekSchneiderVolumeInradius :=
  BezdekCap.bezdek_schneider_vol_inradius

end BezdekCapRegistry
