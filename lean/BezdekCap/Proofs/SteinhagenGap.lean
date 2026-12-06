/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Hypotheses
public import BezdekCap.Proofs.BasicGeo
public import BezdekCap.Proofs.BezdekSchneiderCap
public import BezdekCap.Proofs.FiniteDimFree
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace BezdekCap

open Set BigOperators intervalIntegral
open scoped InnerProductSpace Topology

section DimFreeBoundAnalysis

/-- Rewrite `dimFreeBound a = 2 sin(a/2) / (2 sin(a/2) + cos(a/2))` on `(0, π/2]`. -/
lemma dimFreeBound_eq_sin_cos {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2) :
    dimFreeBound a = 2 * Real.sin (a / 2) / (2 * Real.sin (a / 2) + Real.cos (a / 2)) := by
  have hs : 0 < Real.sin (a / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (a / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [dimFreeBound, Real.cot_eq_cos_div_sin]
  field_simp [ne_of_gt hs, ne_of_gt hc]

/-- Helper requested by verifier: `dimFreeBound (π/2) / (π/2) = 4 / (3π)`. -/
lemma dimFreeBound_pi_div_two_div :
    dimFreeBound (Real.pi / 2) / (Real.pi / 2) = 4 / (3 * Real.pi) := by
  have hB : dimFreeBound (Real.pi / 2) = 2 / 3 := by
    rw [dimFreeBound]
    have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [h4, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 / 2 ≠ 0 := by positivity
    rw [div_self hsq]
    norm_num
  rw [hB]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Auxiliary extension of `B` to `[0, π/2]`: `B̃(a) = 2 sin(a/2) / (2 sin(a/2) + cos(a/2))`. -/
private def dimFreeExt (a : ℝ) : ℝ :=
  2 * Real.sin (a / 2) / (2 * Real.sin (a / 2) + Real.cos (a / 2))

private lemma dimFreeExt_denom_pos {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 2) :
    0 < 2 * Real.sin (a / 2) + Real.cos (a / 2) := by
  have hs : 0 ≤ Real.sin (a / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hc : 0 < Real.cos (a / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

private lemma hasDerivAt_dimFreeExt {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 2) :
    HasDerivAt dimFreeExt (1 / (2 * Real.sin (a / 2) + Real.cos (a / 2)) ^ 2) a := by
  have hden := ne_of_gt (dimFreeExt_denom_pos ha0 ha)
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) a := by
    simpa using (hasDerivAt_id a).div_const (2 : ℝ)
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (a / 2) * (1 / 2)) a :=
    hhalf.sin
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-Real.sin (a / 2) * (1 / 2)) a :=
    hhalf.cos
  have hnum : HasDerivAt (fun x : ℝ => 2 * Real.sin (x / 2)) (2 * (Real.cos (a / 2) * (1 / 2))) a :=
    hsin.const_mul 2
  have hd : HasDerivAt (fun x : ℝ => 2 * Real.sin (x / 2) + Real.cos (x / 2))
      (2 * (Real.cos (a / 2) * (1 / 2)) + (-Real.sin (a / 2) * (1 / 2))) a :=
    hnum.add hcos
  have hnum_eq : 2 * (Real.cos (a / 2) * (1 / 2)) * (2 * Real.sin (a / 2) + Real.cos (a / 2)) -
      2 * Real.sin (a / 2) * (2 * (Real.cos (a / 2) * (1 / 2)) + -Real.sin (a / 2) * (1 / 2)) = 1 := by
    have htrig := Real.sin_sq_add_cos_sq (a / 2)
    linear_combination htrig
  have hq := hnum.fun_div hd hden
  rw [hnum_eq] at hq
  exact hq

private lemma dimFreeExt_strictConcaveOn :
    StrictConcaveOn ℝ (Icc 0 (Real.pi / 2)) dimFreeExt := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 (Real.pi / 2))
  · refine ContinuousOn.div ?_ ?_ ?_
    · exact ((Real.continuous_sin.comp (continuous_id.div_const 2)).const_mul 2).continuousOn
    · exact (((Real.continuous_sin.comp (continuous_id.div_const 2)).const_mul 2).add
        (Real.continuous_cos.comp (continuous_id.div_const 2))).continuousOn
    · intro a ha; exact ne_of_gt (dimFreeExt_denom_pos ha.1 ha.2)
  · intro a ha
    rw [interior_Icc] at ha
    change deriv (deriv dimFreeExt) a < 0
    have hderiv_ev : deriv dimFreeExt =ᶠ[𝓝 a]
        fun x => ((2 * Real.sin (x / 2) + Real.cos (x / 2)) ^ 2)⁻¹ := by
      filter_upwards [Ioo_mem_nhds ha.1 ha.2] with x hx
      rw [(hasDerivAt_dimFreeExt hx.1.le hx.2.le).deriv, one_div]
    rw [hderiv_ev.deriv_eq]
    have hden_pos : 0 < 2 * Real.sin (a / 2) + Real.cos (a / 2) :=
      dimFreeExt_denom_pos ha.1.le ha.2.le
    have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) a := by
      simpa using (hasDerivAt_id a).div_const (2 : ℝ)
    have hu : HasDerivAt (fun x : ℝ => 2 * Real.sin (x / 2) + Real.cos (x / 2))
        (Real.cos (a / 2) - Real.sin (a / 2) / 2) a := by
      have h1 := hhalf.sin.const_mul 2
      have h2 := hhalf.cos
      convert h1.add h2 using 1; ring
    have hu2 : HasDerivAt (fun x : ℝ => (2 * Real.sin (x / 2) + Real.cos (x / 2)) ^ 2)
        (2 * (2 * Real.sin (a / 2) + Real.cos (a / 2)) * (Real.cos (a / 2) - Real.sin (a / 2) / 2)) a := by
      convert hu.pow 2 using 1; ring
    have hinv := hu2.fun_inv (ne_of_gt (sq_pos_of_pos hden_pos))
    rw [hinv.deriv]
    -- Show cos(a/2) - sin(a/2)/2 > 0 on (0, π/2)
    have hpi := Real.pi_pos
    have hsin_lt : Real.sin (a / 2) < Real.sin (Real.pi / 4) :=
      Real.strictMonoOn_sin ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith, by linarith⟩ (by linarith [ha.2])
    have hcos_gt : Real.cos (Real.pi / 4) < Real.cos (a / 2) :=
      Real.strictAntiOn_cos ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith, by linarith⟩ (by linarith [ha.2])
    have hsin_pos : 0 < Real.sin (a / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1]) (by linarith [ha.2])
    rw [Real.sin_pi_div_four] at hsin_lt
    rw [Real.cos_pi_div_four] at hcos_gt
    have hu'_pos : 0 < Real.cos (a / 2) - Real.sin (a / 2) / 2 := by linarith
    have hnum_neg : -(2 * (2 * Real.sin (a / 2) + Real.cos (a / 2)) *
        (Real.cos (a / 2) - Real.sin (a / 2) / 2)) < 0 := by nlinarith
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (sq_pos_of_pos hden_pos))

/-- Section 4.2 (Concavity of `B(a)` and strict decrease of `B(a)/a` on `(0, π/2]`,
    with minimum `4 / (3π) > 0.4244`). -/
theorem dimFreeBound_concavity_and_min_proved :
    StrictConcaveOn ℝ (Ioc 0 (Real.pi / 2)) dimFreeBound ∧
    StrictAntiOn (fun a => dimFreeBound a / a) (Ioc 0 (Real.pi / 2)) ∧
    (∀ a ∈ Ioc 0 (Real.pi / 2), 4 / (3 * Real.pi) ≤ dimFreeBound a / a) ∧
    (4244 : ℝ) / 10000 < 4 / (3 * Real.pi) := by
  have hconc : StrictConcaveOn ℝ (Ioc 0 (Real.pi / 2)) dimFreeBound := by
    refine ⟨convex_Ioc 0 (Real.pi / 2), ?_⟩
    intro x hx y hy hxy c d hc hd hcd
    have h := dimFreeExt_strictConcaveOn.2 ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy hc hd hcd
    have hmem : c • x + d • y ∈ Ioc 0 (Real.pi / 2) :=
      convex_Ioc 0 (Real.pi / 2) hx hy hc.le hd.le hcd
    dsimp only [dimFreeExt] at h
    rwa [← dimFreeBound_eq_sin_cos hx.1 hx.2, ← dimFreeBound_eq_sin_cos hy.1 hy.2,
      ← dimFreeBound_eq_sin_cos hmem.1 hmem.2] at h
  have hanti : StrictAntiOn (fun a => dimFreeBound a / a) (Ioc 0 (Real.pi / 2)) := by
    intro a₁ ha₁ a₂ ha₂ hlt
    let lam : ℝ := a₁ / a₂
    have hlam0 : 0 < lam := div_pos ha₁.1 ha₂.1
    have hlam1 : lam < 1 := (div_lt_one ha₂.1).mpr hlt
    have hcomb : (1 - lam) • (0 : ℝ) + lam • a₂ = a₁ := by
      simp [lam, smul_eq_mul]; field_simp [ne_of_gt ha₂.1]
    have hsc := dimFreeExt_strictConcaveOn.2 ⟨le_rfl, by positivity⟩ ⟨ha₂.1.le, ha₂.2⟩
      (ne_of_lt ha₂.1) (sub_pos.mpr hlam1) hlam0 (by ring)
    rw [hcomb] at hsc
    have h0 : dimFreeExt 0 = 0 := by simp [dimFreeExt]
    rw [h0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hsc
    dsimp only [dimFreeExt] at hsc
    rw [← dimFreeBound_eq_sin_cos ha₁.1 ha₁.2, ← dimFreeBound_eq_sin_cos ha₂.1 ha₂.2] at hsc
    -- lam * dimFreeBound a₂ < dimFreeBound a₁ ↔ dimFreeBound a₂ / a₂ < dimFreeBound a₁ / a₁
    dsimp [lam] at hsc
    rw [div_lt_div_iff₀ ha₂.1 ha₁.1]
    have hmul := mul_lt_mul_of_pos_right hsc ha₂.1
    have : a₁ / a₂ * dimFreeBound a₂ * a₂ = a₁ * dimFreeBound a₂ := by
      field_simp [ne_of_gt ha₂.1]
    linarith
  have hmin : ∀ a ∈ Ioc 0 (Real.pi / 2), 4 / (3 * Real.pi) ≤ dimFreeBound a / a := by
    intro a ha
    rw [← dimFreeBound_pi_div_two_div]
    exact hanti.antitoneOn ha ⟨by positivity, le_rfl⟩ ha.2
  have hnum : (4244 : ℝ) / 10000 < 4 / (3 * Real.pi) := by
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact ⟨hconc, hanti, hmin, hnum⟩

end DimFreeBoundAnalysis

section RatioMonotonicity

/-- Section 4.2 (Strict monotonicity of the Bezdek--Schneider volume ratio `R_d(a)`
    on `(0, π/2]` for every `d ≥ 2`). -/
theorem bezdekSchneiderRatio_strictMonoOn_proved {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (bezdekSchneiderRatio d) (Ioc 0 (Real.pi / 2)) := by
  have hpi_int_pos : 0 < ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1) := by
    refine intervalIntegral.integral_pos Real.pi_pos
      (Real.continuous_sin.pow (d - 1)).continuousOn ?_ ?_
    · intro x hx
      exact pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩) _
    · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      simp [Real.sin_pi_div_two]
  intro a₁ ha₁ a₂ ha₂ hlt
  have hpow_pos : 1 ≤ d - 1 := by omega
  have hcont : Continuous (fun x => Real.sin x ^ (d - 1)) := Real.continuous_sin.pow (d - 1)
  have hint1 : IntervalIntegrable (fun x => Real.sin x ^ (d - 1)) MeasureTheory.volume 0 a₁ :=
    hcont.intervalIntegrable _ _
  have hint12 : IntervalIntegrable (fun x => Real.sin x ^ (d - 1)) MeasureTheory.volume a₁ a₂ :=
    hcont.intervalIntegrable _ _
  have hsplit : ∫ x in (0 : ℝ)..a₂, Real.sin x ^ (d - 1) =
      (∫ x in (0 : ℝ)..a₁, Real.sin x ^ (d - 1)) + (∫ x in a₁..a₂, Real.sin x ^ (d - 1)) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint12).symm
  -- Strictly less than a₁ * sin^(d-1) a₁ on [0, a₁]
  have hlt1 : ∫ x in (0 : ℝ)..a₁, Real.sin x ^ (d - 1) < a₁ * Real.sin a₁ ^ (d - 1) := by
    have hconst : a₁ * Real.sin a₁ ^ (d - 1) = ∫ _x in (0 : ℝ)..a₁, Real.sin a₁ ^ (d - 1) := by
      simp [intervalIntegral.integral_const]
    rw [hconst]
    have hpos : 0 < ∫ x in (0 : ℝ)..a₁, (Real.sin a₁ ^ (d - 1) - Real.sin x ^ (d - 1)) := by
      refine intervalIntegral.integral_pos ha₁.1
        (continuous_const.sub hcont).continuousOn ?_ ?_
      · intro x hx
        have hpi := Real.pi_pos
        have hsin_le : Real.sin x ≤ Real.sin a₁ :=
          Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hx.1], by linarith [hx.2, ha₁.2]⟩
            ⟨by linarith [ha₁.1], ha₁.2⟩ hx.2
        have hx_nn : 0 ≤ Real.sin x :=
          Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, by linarith [hx.2, ha₁.2]⟩
        exact sub_nonneg.mpr (pow_le_pow_left₀ hx_nn hsin_le _)
      · refine ⟨a₁ / 2, ⟨by linarith [ha₁.1], by linarith [ha₁.1]⟩, ?_⟩
        have hpi := Real.pi_pos
        have hsin_lt : Real.sin (a₁ / 2) < Real.sin a₁ :=
          Real.strictMonoOn_sin ⟨by linarith [ha₁.1], by linarith [ha₁.2]⟩
            ⟨by linarith [ha₁.1], ha₁.2⟩ (by linarith [ha₁.1])
        have hx_nn : 0 ≤ Real.sin (a₁ / 2) :=
          Real.sin_nonneg_of_mem_Icc ⟨by linarith [ha₁.1], by linarith [ha₁.2]⟩
        exact sub_pos.mpr (pow_lt_pow_left₀ hsin_lt hx_nn (by omega))
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hint1] at hpos
    linarith
  -- Strictly greater than (a₂ - a₁) * sin^(d-1) a₁ on [a₁, a₂]
  have hgt2 : (a₂ - a₁) * Real.sin a₁ ^ (d - 1) < ∫ x in a₁..a₂, Real.sin x ^ (d - 1) := by
    have hconst : (a₂ - a₁) * Real.sin a₁ ^ (d - 1) =
        ∫ _x in a₁..a₂, Real.sin a₁ ^ (d - 1) := by
      simp [intervalIntegral.integral_const]
    rw [hconst]
    have hpos : 0 < ∫ x in a₁..a₂, (Real.sin x ^ (d - 1) - Real.sin a₁ ^ (d - 1)) := by
      refine intervalIntegral.integral_pos hlt (hcont.sub continuous_const).continuousOn ?_ ?_
      · intro x hx
        have hpi := Real.pi_pos
        have hsin_le : Real.sin a₁ ≤ Real.sin x :=
          Real.strictMonoOn_sin.monotoneOn ⟨by linarith [ha₁.1], ha₁.2⟩
            ⟨by linarith [ha₁.1, hx.1], by linarith [hx.2, ha₂.2]⟩ hx.1.le
        have ha1_nn : 0 ≤ Real.sin a₁ :=
          Real.sin_nonneg_of_mem_Icc ⟨ha₁.1.le, by linarith [ha₁.2]⟩
        exact sub_nonneg.mpr (pow_le_pow_left₀ ha1_nn hsin_le _)
      · refine ⟨(a₁ + a₂) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hpi := Real.pi_pos
        have hsin_lt : Real.sin a₁ < Real.sin ((a₁ + a₂) / 2) :=
          Real.strictMonoOn_sin ⟨by linarith [ha₁.1], ha₁.2⟩
            ⟨by linarith [ha₁.1], by linarith [ha₁.2, ha₂.2]⟩ (by linarith)
        have ha1_nn : 0 ≤ Real.sin a₁ :=
          Real.sin_nonneg_of_mem_Icc ⟨ha₁.1.le, by linarith [ha₁.2]⟩
        exact sub_pos.mpr (pow_lt_pow_left₀ hsin_lt ha1_nn (by omega))
    rw [intervalIntegral.integral_sub hint12 (continuous_const.intervalIntegrable _ _)] at hpos
    linarith
  have havg : (∫ x in (0 : ℝ)..a₁, Real.sin x ^ (d - 1)) / a₁ <
      (∫ x in (0 : ℝ)..a₂, Real.sin x ^ (d - 1)) / a₂ := by
    rw [div_lt_div_iff₀ ha₁.1 ha₂.1, hsplit]
    have h1 : (a₂ - a₁) * (∫ x in (0 : ℝ)..a₁, Real.sin x ^ (d - 1)) <
        (a₂ - a₁) * (a₁ * Real.sin a₁ ^ (d - 1)) :=
      mul_lt_mul_of_pos_left hlt1 (sub_pos.mpr hlt)
    have h2 : a₁ * ((a₂ - a₁) * Real.sin a₁ ^ (d - 1)) <
        a₁ * (∫ x in a₁..a₂, Real.sin x ^ (d - 1)) :=
      mul_lt_mul_of_pos_left hgt2 ha₁.1
    linarith
  -- Multiply by π / ∫_0^π sin^(d-1) > 0
  unfold bezdekSchneiderRatio
  have hfac : ∀ a : ℝ, (Real.pi / a) * (∫ x in (0 : ℝ)..a, Real.sin x ^ (d - 1)) /
      (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1)) =
      (Real.pi / (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (d - 1))) *
      ((∫ x in (0 : ℝ)..a, Real.sin x ^ (d - 1)) / a) := fun a => by ring
  rw [hfac a₁, hfac a₂]
  exact mul_lt_mul_of_pos_left havg (div_pos Real.pi_pos hpi_int_pos)

end RatioMonotonicity

section SteinhagenBounds

/-- Elementary Taylor bounds for `sin` and `cos` on `[0, ∞)` by repeated FTC. -/
private lemma cos_ge_one_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) x, Real.sin t ≤ t := fun t ht => Real.sin_le ht.1
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    (Real.continuous_sin.intervalIntegrable 0 x)
    (continuous_id.intervalIntegrable 0 x) h1
  simp only [id_eq] at hint
  rw [integral_sin, integral_id] at hint
  simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hint
  linarith

private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) x, 1 - t ^ 2 / 2 ≤ Real.cos t :=
    fun t ht => cos_ge_one_sub_sq_div_two ht.1
  have hcont : Continuous (fun t : ℝ => 1 - t ^ 2 / 2) :=
    continuous_const.sub ((continuous_pow 2).div_const 2)
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    (hcont.intervalIntegrable 0 x)
    (Real.continuous_cos.intervalIntegrable 0 x) h1
  have hlhs : ∫ t in (0 : ℝ)..x, (1 - t ^ 2 / 2) = x - x ^ 3 / 6 := by
    have hF : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      intro t _
      have h1 := (hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)
      convert h1 using 1
      norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 x)]
    ring
  rw [hlhs, integral_cos, Real.sin_zero, sub_zero] at hint
  exact hint

private lemma cos_le_one_sub_sq_add_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) x, t - t ^ 3 / 6 ≤ Real.sin t :=
    fun t ht => sin_ge_sub_cube_div_six ht.1
  have hcont : Continuous (fun t : ℝ => t - t ^ 3 / 6) :=
    continuous_id.sub ((continuous_pow 3).div_const 6)
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    (hcont.intervalIntegrable 0 x)
    (Real.continuous_sin.intervalIntegrable 0 x) h1
  have hlhs : ∫ t in (0 : ℝ)..x, (t - t ^ 3 / 6) = x ^ 2 / 2 - x ^ 4 / 24 := by
    have hF : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun u : ℝ => u ^ 2 / 2 - u ^ 4 / 24)
        (t - t ^ 3 / 6) t := by
      intro t _
      convert ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 4 t).div_const 24) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 x)]
    ring
  rw [hlhs, integral_sin, Real.cos_zero] at hint
  linarith

private lemma sin_le_sub_cube_add_fifth {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) x, Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 :=
    fun t ht => cos_le_one_sub_sq_add_fourth ht.1
  have hcont : Continuous (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24) :=
    (continuous_const.sub ((continuous_pow 2).div_const 2)).add ((continuous_pow 4).div_const 24)
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    (Real.continuous_cos.intervalIntegrable 0 x)
    (hcont.intervalIntegrable 0 x) h1
  have hrhs : ∫ t in (0 : ℝ)..x, (1 - t ^ 2 / 2 + t ^ 4 / 24) = x - x ^ 3 / 6 + x ^ 5 / 120 := by
    have hF : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
        (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
      intro t _
      have h1 := ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
        ((hasDerivAt_pow 5 t).div_const 120)
      convert h1 using 1
      norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 x)]
    ring
  rw [hrhs, integral_cos, Real.sin_zero, sub_zero] at hint
  exact hint

private lemma cot_eq_inv_tan (x : ℝ) : Real.cot x = (Real.tan x)⁻¹ := by
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]

/-- Case `d ≥ 6` of Theorem 1.3(c) (100% self-contained, zero external hypotheses). -/
theorem theorem_1_3c_steinhagen_gap_ge_6_proved
    {d : ℕ} (hd : 6 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    1 / steinhagenFactor d + 1 / 100 <
      (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  have hprop := proposition_4_2_finite_dim_free_proved (by omega) ha0 ha ho K hK hcov
  have hB_le : dimFreeBound a / a ≤ (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
    rw [div_eq_mul_inv, one_div, mul_comm (a⁻¹)]
    exact mul_le_mul_of_nonneg_right (le_trans hprop.1 hprop.2) (inv_nonneg.mpr ha0.le)
  have h43pi_le : 4 / (3 * Real.pi) ≤ dimFreeBound a / a :=
    dimFreeBound_concavity_and_min_proved.2.2.1 a ⟨ha0, ha⟩
  have h4244 : (4244 : ℝ) / 10000 < 4 / (3 * Real.pi) :=
    dimFreeBound_concavity_and_min_proved.2.2.2
  have hcd_ge : Real.sqrt 6 ≤ steinhagenFactor d := by
    unfold steinhagenFactor
    have hd_real : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    split_ifs
    · exact Real.sqrt_le_sqrt hd_real
    · have hden_pos : 0 < Real.sqrt ((d : ℝ) + 2) := Real.sqrt_pos.mpr (by linarith)
      rw [le_div_iff₀ hden_pos]
      have hsq : (Real.sqrt 6 * Real.sqrt ((d : ℝ) + 2)) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
        nlinarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 6) hden_pos.le]
  have hinv_le : 1 / steinhagenFactor d ≤ 1 / Real.sqrt 6 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hcd_ge
  have hsqrt6 : 1 / Real.sqrt 6 + 1 / 100 < (4244 : ℝ) / 10000 := by
    have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hlt : (10000 : ℝ) / 4144 < Real.sqrt 6 := by
      have hsq : ((10000 : ℝ) / 4144) ^ 2 < 6 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    have h1 : 1 / Real.sqrt 6 < (4144 : ℝ) / 10000 := by
      rw [div_lt_div_iff₀ hs6_pos (by norm_num)]
      linarith
    linarith
  linarith

/-- Case `d = 4` numerical core: for all `a ∈ (0, π/2]`,
    `1 / c_4 + 1/100 < max (B(a)/a) (R_4(a))`. -/
lemma steinhagen_gap_d4_bound {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2) :
    1 / steinhagenFactor 4 + 1 / 100 < max (dimFreeBound a / a) (bezdekSchneiderRatio 4 a) := by
  have hc4 : steinhagenFactor 4 = 5 / Real.sqrt 6 := by
    have hnotodd : ¬ Odd (4 : ℕ) := by decide
    simp [steinhagenFactor, hnotodd]; norm_num
  have htarget : 1 / steinhagenFactor 4 + 1 / 100 < 1 / 2 := by
    rw [hc4, one_div_div]
    have hsq : Real.sqrt 6 < 49 / 20 := by
      have h1 : (6 : ℝ) < (49 / 20) ^ 2 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6]
    linarith
  let a₀ : ℝ := 7 * Real.pi / 20
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
  have ha₀_le : a₀ ≤ Real.pi / 2 := by dsimp [a₀]; linarith [Real.pi_pos]
  -- Bound c = cos a₀ < 455 / 1000
  have hcos_lt : Real.cos a₀ < 455 / 1000 := by
    have h3 : a₀ = Real.pi / 2 - 3 * Real.pi / 20 := by dsimp [a₀]; ring
    rw [h3, Real.cos_pi_div_two_sub]
    let x : ℝ := 3 * Real.pi / 20
    have hx_pos : 0 ≤ x := by dsimp [x]; positivity
    have hx_lt : x < 4713 / 10000 := by
      have := Real.pi_lt_d4
      dsimp [x]; linarith
    have hsin_le := sin_le_sub_cube_add_fifth hx_pos
    have hmono : x - x ^ 3 / 6 + x ^ 5 / 120 < (4713 / 10000 : ℝ) - (4713 / 10000) ^ 3 / 6 +
        (4713 / 10000) ^ 5 / 120 := by
      have hdiff : ((4713 / 10000 : ℝ) - (4713 / 10000) ^ 3 / 6 + (4713 / 10000) ^ 5 / 120) -
          (x - x ^ 3 / 6 + x ^ 5 / 120) =
          ((4713 / 10000 : ℝ) - x) * (1 - ((4713 / 10000 : ℝ) ^ 2 + (4713 / 10000) * x + x ^ 2) / 6 +
            ((4713 / 10000 : ℝ) ^ 4 + (4713 / 10000) ^ 3 * x + (4713 / 10000) ^ 2 * x ^ 2 +
              (4713 / 10000) * x ^ 3 + x ^ 4) / 120) := by ring
      have hfac_pos : 0 < 1 - ((4713 / 10000 : ℝ) ^ 2 + (4713 / 10000) * x + x ^ 2) / 6 +
          ((4713 / 10000 : ℝ) ^ 4 + (4713 / 10000) ^ 3 * x + (4713 / 10000) ^ 2 * x ^ 2 +
            (4713 / 10000) * x ^ 3 + x ^ 4) / 120 := by
        have hsq : x ^ 2 ≤ (4713 / 10000 : ℝ) ^ 2 := by nlinarith
        have h4 : 0 ≤ (4713 / 10000 : ℝ) ^ 4 + (4713 / 10000) ^ 3 * x + (4713 / 10000) ^ 2 * x ^ 2 +
            (4713 / 10000) * x ^ 3 + x ^ 4 := by positivity
        nlinarith
      nlinarith
    have hnum : (4713 / 10000 : ℝ) - (4713 / 10000) ^ 3 / 6 + (4713 / 10000) ^ 5 / 120 <
        455 / 1000 := by norm_num
    linarith
  have hcos_pos : 0 < Real.cos a₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [a₀]; linarith [Real.pi_pos]⟩
  by_cases hle : a ≤ a₀
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    have hBa : dimFreeBound a₀ / a₀ ≤ dimFreeBound a / a :=
      dimFreeBound_concavity_and_min_proved.2.1.antitoneOn ⟨ha0, ha⟩ ⟨ha₀_pos, ha₀_le⟩ hle
    -- Show B(a₀) / a₀ > 1/2
    have htan_gt : (11 : ℝ) / 18 < Real.tan (a₀ / 2) := by
      have htan_sq : Real.tan (a₀ / 2) ^ 2 = (1 - Real.cos a₀) / (1 + Real.cos a₀) := by
        have h1 : Real.cos a₀ = Real.cos (a₀ / 2) ^ 2 - Real.sin (a₀ / 2) ^ 2 := by
          have := Real.cos_two_mul' (a₀ / 2)
          have h2 : 2 * (a₀ / 2) = a₀ := by ring
          rw [h2] at this; exact this
        have htrig := Real.sin_sq_add_cos_sq (a₀ / 2)
        have hc_pos : 0 < Real.cos (a₀ / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [a₀]; linarith [Real.pi_pos]⟩
        rw [Real.tan_eq_sin_div_cos, div_pow, h1]
        have hden : 1 + (Real.cos (a₀ / 2) ^ 2 - Real.sin (a₀ / 2) ^ 2) = 2 * Real.cos (a₀ / 2) ^ 2 := by
          linarith
        have hnum : 1 - (Real.cos (a₀ / 2) ^ 2 - Real.sin (a₀ / 2) ^ 2) = 2 * Real.sin (a₀ / 2) ^ 2 := by
          linarith
        rw [hden, hnum]
        field_simp [ne_of_gt hc_pos]
      have htan_pos : 0 < Real.tan (a₀ / 2) := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by dsimp [a₀]; linarith [Real.pi_pos]))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [a₀]; linarith [Real.pi_pos]⟩)
      have hfrac : ((11 : ℝ) / 18) ^ 2 < (1 - Real.cos a₀) / (1 + Real.cos a₀) := by
        rw [lt_div_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have hcot_lt : Real.cot (a₀ / 2) < 18 / 11 := by
      rw [cot_eq_inv_tan]
      have : ((11 : ℝ) / 18)⁻¹ = 18 / 11 := by norm_num
      rw [← this]
      exact inv_strictAnti₀ (by norm_num) htan_gt
    have hBa₀_gt : (11 : ℝ) / 20 < dimFreeBound a₀ := by
      rw [dimFreeBound]
      have hcot_pos : 0 < Real.cot (a₀ / 2) := by
        rw [cot_eq_inv_tan]
        exact inv_pos.mpr (by linarith)
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have ha₀_half : a₀ / 2 < (11 : ℝ) / 20 := by
      have := Real.pi_lt_d4
      dsimp [a₀]; linarith
    have hgt_half : (1 : ℝ) / 2 < dimFreeBound a₀ / a₀ := by
      rw [lt_div_iff₀ ha₀_pos]; linarith
    linarith
  · push Not at hle
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have hRa : bezdekSchneiderRatio 4 a₀ ≤ bezdekSchneiderRatio 4 a :=
      (bezdekSchneiderRatio_strictMonoOn_proved (by omega)).monotoneOn ⟨ha₀_pos, ha₀_le⟩ ⟨ha0, ha⟩ hle.le
    -- Compute R_4(a₀) explicitly: ∫_0^x sin^3 = 2/3 - cos x + cos^3 x / 3
    have hint_sin3 : ∀ b : ℝ, ∫ x in (0 : ℝ)..b, Real.sin x ^ 3 =
        (2 - 3 * Real.cos b + Real.cos b ^ 3) / 3 := by
      intro b
      have hF : ∀ t ∈ uIcc (0 : ℝ) b, HasDerivAt
          (fun u : ℝ => (2 - 3 * Real.cos u + Real.cos u ^ 3) / 3) (Real.sin t ^ 3) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => 2 - 3 * Real.cos u + Real.cos u ^ 3)
            (0 - 3 * (-Real.sin t) + 3 * Real.cos t ^ 2 * (-Real.sin t)) t := by
          exact ((hasDerivAt_const t (2 : ℝ)).sub ((Real.hasDerivAt_cos t).const_mul 3)).add
            ((Real.hasDerivAt_cos t).pow 3)
        convert h1.div_const 3 using 1
        have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
        rw [hcs]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((Real.continuous_sin.pow 3).intervalIntegrable _ _)]
      simp only [Real.cos_zero]
      ring
    have hR4_eq : bezdekSchneiderRatio 4 a₀ = (5 / 7 : ℝ) * (2 - 3 * Real.cos a₀ + Real.cos a₀ ^ 3) := by
      unfold bezdekSchneiderRatio
      simp only [show (4 : ℕ) - 1 = 3 by decide, hint_sin3, Real.cos_pi]
      dsimp [a₀]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    have hpoly_gt : (7 : ℝ) / 10 < 2 - 3 * Real.cos a₀ + Real.cos a₀ ^ 3 := by
      have hdiff : (2 - 3 * Real.cos a₀ + Real.cos a₀ ^ 3) -
          (2 - 3 * (455 / 1000 : ℝ) + (455 / 1000) ^ 3) =
          (455 / 1000 - Real.cos a₀) * (3 - (Real.cos a₀ ^ 2 + Real.cos a₀ * (455 / 1000) +
            (455 / 1000) ^ 2)) := by ring
      have hnum : (7 : ℝ) / 10 < 2 - 3 * (455 / 1000 : ℝ) + (455 / 1000) ^ 3 := by norm_num
      have hfac_pos : 0 < 3 - (Real.cos a₀ ^ 2 + Real.cos a₀ * (455 / 1000) + (455 / 1000) ^ 2) := by
        nlinarith
      have hpos_diff : 0 < (455 / 1000 - Real.cos a₀) *
          (3 - (Real.cos a₀ ^ 2 + Real.cos a₀ * (455 / 1000) + (455 / 1000) ^ 2)) :=
        mul_pos (sub_pos.mpr hcos_lt) hfac_pos
      linarith
    have hR4_gt : (1 : ℝ) / 2 < bezdekSchneiderRatio 4 a₀ := by
      rw [hR4_eq]; linarith
    linarith

/-- Case `d = 5` numerical core: for all `a ∈ (0, π/2]`,
    `1 / c_5 + 1/100 < max (B(a)/a) (R_5(a))`. -/
lemma steinhagen_gap_d5_bound {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2) :
    1 / steinhagenFactor 5 + 1 / 100 < max (dimFreeBound a / a) (bezdekSchneiderRatio 5 a) := by
  have hc5 : steinhagenFactor 5 = Real.sqrt 5 := by
    have hodd : Odd (5 : ℕ) := by decide
    simp [steinhagenFactor, hodd]
  have htarget : 1 / steinhagenFactor 5 + 1 / 100 < 46 / 100 := by
    rw [hc5]
    have hsq : (100 : ℝ) / 45 < Real.sqrt 5 := by
      have h1 : ((100 : ℝ) / 45) ^ 2 < 5 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    have h1 : 1 / Real.sqrt 5 < 45 / 100 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      linarith
    linarith
  let a₁ : ℝ := 2 * Real.pi / 5
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; positivity
  have ha₁_le : a₁ ≤ Real.pi / 2 := by dsimp [a₁]; linarith [Real.pi_pos]
  by_cases hle : a ≤ a₁
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    have hBa : dimFreeBound a₁ / a₁ ≤ dimFreeBound a / a :=
      dimFreeBound_concavity_and_min_proved.2.1.antitoneOn ⟨ha0, ha⟩ ⟨ha₁_pos, ha₁_le⟩ hle
    -- Show tan(π/5) > 7/10
    have htan_gt : (7 : ℝ) / 10 < Real.tan (Real.pi / 5) := by
      let x : ℝ := Real.pi / 5
      have hx_gt : (6283 / 10000 : ℝ) < x := by
        have := Real.pi_gt_d4; dsimp [x]; linarith
      have hx_lt : x < (62832 / 100000 : ℝ) := by
        have := Real.pi_lt_d4; dsimp [x]; linarith
      have hsin_ge : (586 / 1000 : ℝ) < Real.sin x := by
        have h1 := sin_ge_sub_cube_div_six (by linarith : 0 ≤ x)
        have h2 : x ^ 3 < (62832 / 100000 : ℝ) ^ 3 := pow_lt_pow_left₀ hx_lt (by linarith) (by decide)
        have h3 : (586 / 1000 : ℝ) < (6283 / 10000) - (62832 / 100000) ^ 3 / 6 := by norm_num
        linarith
      have hcos_le : Real.cos x < (810 / 1000 : ℝ) := by
        have h1 := cos_le_one_sub_sq_add_fourth (by linarith : 0 ≤ x)
        have h2 : (6283 / 10000 : ℝ) ^ 2 < x ^ 2 := by nlinarith
        have h3 : x ^ 4 < (62832 / 100000 : ℝ) ^ 4 := pow_lt_pow_left₀ hx_lt (by linarith) (by decide)
        have h4 : 1 - (6283 / 10000 : ℝ) ^ 2 / 2 + (62832 / 100000 : ℝ) ^ 4 / 24 < 810 / 1000 := by
          norm_num
        linarith
      have hcos_pos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [x]; linarith [Real.pi_pos]⟩
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos]
      linarith
    have hcot_lt : Real.cot (a₁ / 2) < 10 / 7 := by
      have hhalf : a₁ / 2 = Real.pi / 5 := by dsimp [a₁]; ring
      rw [hhalf, cot_eq_inv_tan]
      have : ((7 : ℝ) / 10)⁻¹ = 10 / 7 := by norm_num
      rw [← this]
      exact inv_strictAnti₀ (by norm_num) htan_gt
    have hBa₁_gt : (46 : ℝ) / 100 < dimFreeBound a₁ / a₁ := by
      rw [dimFreeBound]
      have hcot_pos : 0 < Real.cot (a₁ / 2) := by
        have hhalf : a₁ / 2 = Real.pi / 5 := by dsimp [a₁]; ring
        rw [hhalf, cot_eq_inv_tan]
        exact inv_pos.mpr (by linarith)
      have hB_gt : (7 : ℝ) / 12 < 2 / (2 + Real.cot (a₁ / 2)) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      have ha₁_lt : a₁ < 2 * 3.1416 / 5 := by
        have := Real.pi_lt_d4; dsimp [a₁]; linarith
      rw [lt_div_iff₀ ha₁_pos]
      nlinarith
    linarith
  · push Not at hle
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have hRa : bezdekSchneiderRatio 5 a₁ ≤ bezdekSchneiderRatio 5 a :=
      (bezdekSchneiderRatio_strictMonoOn_proved (by omega)).monotoneOn ⟨ha₁_pos, ha₁_le⟩ ⟨ha0, ha⟩ hle.le
    -- Compute ∫_0^π sin^4 = 3π/8 and ∫_0^{π/2} sin^4 = 3π/16 explicitly
    have hint_sin4 : ∀ b : ℝ, ∫ x in (0 : ℝ)..b, Real.sin x ^ 4 =
        3 * b / 8 - Real.sin (2 * b) / 4 + Real.sin (4 * b) / 32 := by
      intro b
      have hF : ∀ t ∈ uIcc (0 : ℝ) b, HasDerivAt
          (fun u : ℝ => 3 * u / 8 - Real.sin (2 * u) / 4 + Real.sin (4 * u) / 32)
          (Real.sin t ^ 4) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => 3 * u / 8) (3 / 8) t := by
          simpa using ((hasDerivAt_id t).const_mul 3).div_const 8
        have h2 : HasDerivAt (fun u : ℝ => Real.sin (2 * u) / 4)
            (Real.cos (2 * t) * 2 / 4) t := by
          have := (((hasDerivAt_id t).const_mul 2).sin).div_const 4
          simpa [mul_one] using this
        have h3 : HasDerivAt (fun u : ℝ => Real.sin (4 * u) / 32)
            (Real.cos (4 * t) * 4 / 32) t := by
          have := (((hasDerivAt_id t).const_mul 4).sin).div_const 32
          simpa [mul_one] using this
        convert (h1.sub h2).add h3 using 1
        have hcos2 : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
          rw [Real.cos_two_mul']; have := Real.sin_sq_add_cos_sq t; linarith
        have hcos4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
          have := Real.cos_two_mul (2 * t)
          have h4 : 2 * (2 * t) = 4 * t := by ring
          rwa [h4] at this
        rw [hcos4, hcos2]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((Real.continuous_sin.pow 4).intervalIntegrable _ _)]
      simp
    have hpi_int : ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 4 = 3 * Real.pi / 8 := by
      rw [hint_sin4]
      have h2 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
      have h4 : Real.sin (4 * Real.pi) = 0 := by
        have : (4 : ℝ) * Real.pi = (4 : ℤ) * Real.pi := by norm_num
        rw [this]; exact Real.sin_int_mul_pi 4
      rw [h2, h4]; ring
    have hhalf_int : ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 4 = 3 * Real.pi / 16 := by
      rw [hint_sin4]
      have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
      have h2 : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
      rw [h1, h2, Real.sin_pi, Real.sin_two_pi]; ring
    have htail_le : ∫ x in a₁..(Real.pi / 2), Real.sin x ^ 4 ≤ Real.pi / 10 := by
      have hle1 : ∀ x ∈ Icc a₁ (Real.pi / 2), Real.sin x ^ 4 ≤ 1 := by
        intro x _
        have habs : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
        have hsq : Real.sin x ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin x)]
        nlinarith [sq_nonneg (Real.sin x)]
      have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ha₁_le
        ((Real.continuous_sin.pow 4).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hle1
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint
      dsimp [a₁] at hint ⊢
      linarith
    have hsplit : (∫ x in (0 : ℝ)..a₁, Real.sin x ^ 4) +
        (∫ x in a₁..(Real.pi / 2), Real.sin x ^ 4) =
        ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 4 :=
      intervalIntegral.integral_add_adjacent_intervals
        ((Real.continuous_sin.pow 4).intervalIntegrable _ _)
        ((Real.continuous_sin.pow 4).intervalIntegrable _ _)
    have ha₁_int_ge : 7 * Real.pi / 80 ≤ ∫ x in (0 : ℝ)..a₁, Real.sin x ^ 4 := by linarith
    have hR5_ge : (7 : ℝ) / 12 ≤ bezdekSchneiderRatio 5 a₁ := by
      unfold bezdekSchneiderRatio
      simp only [show (5 : ℕ) - 1 = 4 by decide, hpi_int]
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have h1 : (Real.pi / a₁) * (7 * Real.pi / 80) / (3 * Real.pi / 8) ≤
          (Real.pi / a₁) * (∫ x in (0 : ℝ)..a₁, Real.sin x ^ 4) / (3 * Real.pi / 8) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left ha₁_int_ge (by positivity)
      have h2 : (Real.pi / a₁) * (7 * Real.pi / 80) / (3 * Real.pi / 8) = 7 / 12 := by
        dsimp [a₁]; field_simp [ne_of_gt hpi_pos]; ring
      linarith
    linarith

/-- Theorem 1.3(c) (Strict `+1/100` gap above the Steinhagen ratio for all `d ≥ 4`, `0 < a ≤ π/2`). -/
theorem theorem_1_3c_steinhagen_gap_proved
    (hBS : BezdekSchneiderVolumeInradius)
    {d : ℕ} (hd : 4 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    1 / steinhagenFactor d + 1 / 100 <
      (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  by_cases hd6 : 6 ≤ d
  · exact theorem_1_3c_steinhagen_gap_ge_6_proved hd6 ha0 ha ho K hK hcov
  · have hprop := proposition_4_2_finite_dim_free_proved (by omega) ha0 ha ho K hK hcov
    have hB_le : dimFreeBound a / a ≤ (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
      rw [div_eq_mul_inv, one_div, mul_comm (a⁻¹)]
      exact mul_le_mul_of_nonneg_right (le_trans hprop.1 hprop.2) (inv_nonneg.mpr ha0.le)
    have hR_le : bezdekSchneiderRatio d a ≤
        (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) :=
      bezdekSchneiderRatio_le_avg_inradius hBS (by omega) ha0 ha ho K hK hcov
    have hmax_le : max (dimFreeBound a / a) (bezdekSchneiderRatio d a) ≤
        (1 / a) * ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := max_le hB_le hR_le
    have hd45 : d = 4 ∨ d = 5 := by omega
    rcases hd45 with rfl | rfl
    · exact lt_of_lt_of_le (steinhagen_gap_d4_bound ha0 ha) hmax_le
    · exact lt_of_lt_of_le (steinhagen_gap_d5_bound ha0 ha) hmax_le

end SteinhagenBounds

end BezdekCap
