/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Hypotheses
public import BezdekCap.Proofs.BasicGeo
public import BezdekCap.Proofs.SphereMeasure
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory BigOperators intervalIntegral
open scoped InnerProductSpace ENNReal

section CapVolumeRatio

/-- Positive integral of `sin^(d-1)` on `(0, π)`. -/
lemma integral_sin_pow_pi_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1) := by
  refine intervalIntegral.integral_pos Real.pi_pos
    (Real.continuous_sin.pow (d - 1)).continuousOn ?_ ?_
  · intro x hx
    exact pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩) _
  · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    simp [Real.sin_pi_div_two]

/-- Symmetry `∫_0^{π - b} sin^k = ∫_b^π sin^k`. -/
lemma integral_sin_pow_pi_sub (k : ℕ) (b : ℝ) :
    ∫ x in (0 : ℝ)..(Real.pi - b), Real.sin x ^ k =
      ∫ x in b..Real.pi, Real.sin x ^ k := by
  have h := intervalIntegral.integral_comp_sub_left (fun x => Real.sin x ^ k) Real.pi
    (a := b) (b := Real.pi)
  simp only [sub_self, Real.sin_pi_sub] at h
  exact h.symm

/-- `∫_0^π sin^k = 2 * ∫_0^{π/2} sin^k`. -/
lemma integral_sin_pow_pi_eq_two_mul_half (k : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ k =
      2 * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ k := by
  have hcont : Continuous (fun x => Real.sin x ^ k) := Real.continuous_sin.pow k
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have hsym := integral_sin_pow_pi_sub k (Real.pi / 2)
  have hhalf : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [hhalf] at hsym
  linarith

/-- Cap volume ratio identity via `SphereMeasure.sphereMeasure_cap_eq`:
    `Vol_d(B(o, a)) / Vol_d(S^d) = (∫_0^a sin^(d-1)) / (∫_0^π sin^(d-1))`. -/
lemma sphereMeasure_sphericalCap_ratio {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    (sphereMeasure d).real (sphericalCap o a) /
        (sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) =
      (∫ x in (0 : ℝ)..a, Real.sin x ^ (d - 1)) /
        (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1)) := by
  have hcap_a := sphereMeasure_cap_eq (by omega) o ho ha0.le ha
  have hcap_pi := sphereMeasure_cap_eq (by omega) o ho Real.pi_pos.le le_rfl
  have hpi_eq : sphericalCap o Real.pi = unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
    ext x
    simp only [sphericalCap, mem_ofPred_eq, Real.cos_pi]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, neg_one_le_inner_of_unitSphere hx ho⟩⟩
  rw [hpi_eq] at hcap_pi
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
  have hW_haar : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have hW_finrank : Module.finrank ℝ W = d := finrank_ortho_unit o ho
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hW_ne0 : (subspaceVolume W).toSphere univ ≠ 0 := by
    intro h0
    exact Measure.toSphere_ne_zero (subspaceVolume W) (Measure.measure_univ_eq_zero.mp h0)
  have hW_ne_top : (subspaceVolume W).toSphere univ ≠ ⊤ := measure_ne_top _ _
  have hW_pos : 0 < ((subspaceVolume W).toSphere univ).toReal :=
    ENNReal.toReal_pos hW_ne0 hW_ne_top
  have hint_a_nn : 0 ≤ ∫ ρ in (0 : ℝ)..a, Real.sin ρ ^ (d - 1) :=
    intervalIntegral.integral_nonneg ha0.le fun ρ hρ =>
      pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hρ.1, hρ.2.trans ha⟩) _
  have hint_pi_pos : 0 < ∫ ρ in (0 : ℝ)..Real.pi, Real.sin ρ ^ (d - 1) :=
    integral_sin_pow_pi_pos hd
  rw [Measure.real, Measure.real, hcap_a, hcap_pi,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hint_a_nn, ENNReal.toReal_ofReal hint_pi_pos.le]
  exact mul_div_mul_left _ _ (ne_of_gt hW_pos)

/-- `Vol_d(S^d) > 0` for all `d ≥ 2`. -/
lemma sphereMeasure_real_unitSphere_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < (sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
  let o : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [mem_unitSphere_iff, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin (d + 1), ‖o i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp [o]
      · intro i _ hi; simp [o, hi]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum, Real.sqrt_one]
  have hcap_pi := sphereMeasure_cap_eq (by omega) o ho Real.pi_pos.le le_rfl
  have hpi_eq : sphericalCap o Real.pi = unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
    ext x
    simp only [sphericalCap, mem_ofPred_eq, Real.cos_pi]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, neg_one_le_inner_of_unitSphere hx ho⟩⟩
  rw [hpi_eq] at hcap_pi
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
  have hW_haar : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have hW_finrank : Module.finrank ℝ W = d := finrank_ortho_unit o ho
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hW_pos : 0 < ((subspaceVolume W).toSphere univ).toReal :=
    ENNReal.toReal_pos
      (fun h0 => Measure.toSphere_ne_zero (subspaceVolume W) (Measure.measure_univ_eq_zero.mp h0))
      (measure_ne_top _ _)
  have hint_pi_pos : 0 < ∫ ρ in (0 : ℝ)..Real.pi, Real.sin ρ ^ (d - 1) :=
    integral_sin_pow_pi_pos hd
  rw [Measure.real, hcap_pi, ENNReal.toReal_mul, ENNReal.toReal_ofReal hint_pi_pos.le]
  exact mul_pos hW_pos hint_pi_pos

/-- Subadditivity bound from `BezdekSchneiderVolumeInradius`:
    for any finite cover `K_1, ..., K_m` of `B(o, a)` (`0 < a ≤ π`),
    `π * (∫_0^a sin^(d-1)) / (∫_0^π sin^(d-1)) ≤ ∑ i, r(K_i)`. -/
lemma sum_inradius_ge_pi_mul_cap_ratio
    (hBS : BezdekSchneiderVolumeInradius)
    {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    Real.pi * ((∫ x in (0 : ℝ)..a, Real.sin x ^ (d - 1)) /
        (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1))) ≤
      ∑ i, sphericalInradius (K i) := by
  have : IsFiniteMeasure (sphereMeasure d) := by
    unfold sphereMeasure
    exact Measure.isFiniteMeasure_map _ _
  have hsubadd : (sphereMeasure d).real (sphericalCap o a) ≤
      ∑ i, (sphereMeasure d).real (K i) := by
    have h1 : sphereMeasure d (sphericalCap o a) ≤ ∑ i, sphereMeasure d (K i) :=
      le_trans (measure_mono hcov) (measure_iUnion_fintype_le _ _)
    have h2 : ((∑ i, sphereMeasure d (K i)) : ℝ≥0∞).toReal = ∑ i, (sphereMeasure d).real (K i) :=
      ENNReal.toReal_sum fun i _ => measure_ne_top _ _
    rw [Measure.real, ← h2]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _) h1
  have hBS_sum : ∑ i, (sphereMeasure d).real (K i) ≤
      ((sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) / Real.pi) *
        ∑ i, sphericalInradius (K i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hBS d hd (K i) (hK i)
  have hV_pos := sphereMeasure_real_unitSphere_pos hd
  have hratio := sphereMeasure_sphericalCap_ratio hd ha0 ha ho
  rw [← hratio]
  have h1 : (sphereMeasure d).real (sphericalCap o a) ≤
      ((sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) / Real.pi) *
        ∑ i, sphericalInradius (K i) := le_trans hsubadd hBS_sum
  rw [mul_div_assoc', div_le_iff₀ hV_pos]
  have h3 : (sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) / Real.pi *
      (∑ i, sphericalInradius (K i)) * Real.pi =
      (∑ i, sphericalInradius (K i)) *
        (sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
    field_simp [Real.pi_ne_zero]
  have h4 := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
  linarith

/-- Normalized Bezdek--Schneider bound for `0 < a ≤ π/2`: `R_d(a) ≤ (1/a) ∑ r(K_i ∩ B(o,a))`. -/
lemma bezdekSchneiderRatio_le_avg_inradius
    (hBS : BezdekSchneiderVolumeInradius)
    {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    bezdekSchneiderRatio d a ≤
      (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  have hclip := clipped_unclipped_equiv_proved ho ha0 ha K hK hcov
  have hbound := sum_inradius_ge_pi_mul_cap_ratio hBS hd ha0 (by linarith [Real.pi_pos]) ho
    (fun i => K i ∩ sphericalCap o a) hclip.1 hclip.2.1
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1 / a)
  unfold bezdekSchneiderRatio
  have hlhs : (Real.pi / a) * (∫ x in (0 : ℝ)..a, Real.sin x ^ (d - 1)) /
      (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1)) =
      (1 / a) * (Real.pi * ((∫ x in (0 : ℝ)..a, Real.sin x ^ (d - 1)) /
        (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1)))) := by ring
  rw [hlhs]
  exact hmul

/-- Section 4.2 (Finite-dimensional Bezdek--Schneider large-cap theorem deduced from
    `BezdekSchneiderVolumeInradius` via concavity of `a ↦ ∫_0^a sin^(d-1)` on `[π/2, π]`). -/
theorem bezdek_schneider_large_cap_of_vol_inradius_proved
    (hBS : BezdekSchneiderVolumeInradius)
    {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha0 : Real.pi / 2 ≤ a) (ha : a ≤ Real.pi)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    a ≤ ∑ i, sphericalInradius (K i) := by
  have hbound := sum_inradius_ge_pi_mul_cap_ratio hBS hd (by linarith [Real.pi_pos]) ha ho K hK hcov
  refine le_trans ?_ hbound
  let F : ℝ → ℝ := fun t =>
    Real.pi * ((∫ x in (0 : ℝ)..t, Real.sin x ^ (d - 1)) /
      (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1)))
  have hpi_int_pos := integral_sin_pow_pi_pos hd
  have hF_conc : ConcaveOn ℝ (Icc (Real.pi / 2) Real.pi) F := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc (Real.pi / 2) Real.pi)
    · have hint_cont : Continuous (fun t => ∫ x in (0 : ℝ)..t, Real.sin x ^ (d - 1)) :=
        intervalIntegral.continuous_primitive (fun a b => (Real.continuous_sin.pow (d - 1)).intervalIntegrable a b) 0
      exact (continuous_const.mul (hint_cont.div_const _)).continuousOn
    · intro t _
      have h1 : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, Real.sin x ^ (d - 1))
          (Real.sin t ^ (d - 1)) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((Real.continuous_sin.pow (d - 1)).intervalIntegrable 0 t)
          ((Real.continuous_sin.pow (d - 1)).stronglyMeasurableAtFilter _ _)
          (Real.continuous_sin.pow (d - 1)).continuousAt
      exact ((h1.div_const _).const_mul Real.pi).differentiableAt.differentiableWithinAt
    · have hderiv_eq : deriv F = fun t =>
          (Real.pi / ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1)) * Real.sin t ^ (d - 1) := by
        ext t
        have h1 : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, Real.sin x ^ (d - 1))
            (Real.sin t ^ (d - 1)) t :=
          intervalIntegral.integral_hasDerivAt_right
            ((Real.continuous_sin.pow (d - 1)).intervalIntegrable 0 t)
            ((Real.continuous_sin.pow (d - 1)).stronglyMeasurableAtFilter _ _)
            (Real.continuous_sin.pow (d - 1)).continuousAt
        have h2 := ((h1.div_const (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1))).const_mul Real.pi).deriv
        rw [h2]; ring
      rw [hderiv_eq]
      exact ((Real.differentiable_sin.pow (d - 1)).const_mul _).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      have hderiv_eq : deriv F = fun u =>
          (Real.pi / ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1)) * Real.sin u ^ (d - 1) := by
        ext u
        have h1 : HasDerivAt (fun v => ∫ x in (0 : ℝ)..v, Real.sin x ^ (d - 1))
            (Real.sin u ^ (d - 1)) u :=
          intervalIntegral.integral_hasDerivAt_right
            ((Real.continuous_sin.pow (d - 1)).intervalIntegrable 0 u)
            ((Real.continuous_sin.pow (d - 1)).stronglyMeasurableAtFilter _ _)
            (Real.continuous_sin.pow (d - 1)).continuousAt
        have h2 := ((h1.div_const (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1))).const_mul Real.pi).deriv
        rw [h2]; ring
      change deriv (deriv F) t ≤ 0
      rw [hderiv_eq]
      have h2 : HasDerivAt (fun u =>
          (Real.pi / ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1)) * Real.sin u ^ (d - 1))
          ((Real.pi / ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1)) *
            (((d - 1 : ℕ) : ℝ) * Real.sin t ^ (d - 1 - 1) * Real.cos t)) t :=
        ((Real.hasDerivAt_sin t).pow (d - 1)).const_mul _
      rw [h2.deriv]
      have hcos_neg : Real.cos t ≤ 0 :=
        (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2, Real.pi_pos])).le
      have hsin_nn : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
      have hfac_nn : 0 ≤ (Real.pi / ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1)) *
          (((d - 1 : ℕ) : ℝ) * Real.sin t ^ (d - 1 - 1)) := by
        refine mul_nonneg (div_nonneg Real.pi_pos.le hpi_int_pos.le)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hsin_nn _))
      nlinarith
  have hF_half : F (Real.pi / 2) = Real.pi / 2 := by
    dsimp [F]
    rw [integral_sin_pow_pi_eq_two_mul_half]
    have hpos : ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (d - 1) ≠ 0 := by
      have := integral_sin_pow_pi_pos hd
      rw [integral_sin_pow_pi_eq_two_mul_half] at this
      linarith
    field_simp [hpos]
  have hF_pi : F Real.pi = Real.pi := by
    dsimp [F]
    rw [div_self (ne_of_gt hpi_int_pos), mul_one]
  let t : ℝ := (a - Real.pi / 2) / (Real.pi / 2)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hcomb : (1 - t) • (Real.pi / 2) + t • Real.pi = a := by
    simp only [smul_eq_mul, t]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]
    ring
  have hconc := hF_conc.2 ⟨le_rfl, by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
  rw [hcomb, hF_half, hF_pi] at hconc
  linarith

end CapVolumeRatio

end BezdekCap
