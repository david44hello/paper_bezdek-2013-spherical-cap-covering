/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.BBLTraceSmooth
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

noncomputable section

namespace BezdekCap

open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace ContDiff Convolution

/-! ## Section 1: Globally Lipschitz Cutoff Extension of `f : S^d → ℝ` -/

/-- Smooth-near-`S^d`, globally Lipschitz extension of `f` to `ℝ^{d+1}`:
    `cutoffRadialExt f z = clamp_{[0,1]}(4‖z‖ - 1) * radialZeroExt f z`.
    Equals `0` for `‖z‖ ≤ 1/4` and equals `radialZeroExt f z` for `‖z‖ ≥ 1/2`. -/
def cutoffRadialExt {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  max (0 : ℝ) (min 1 (4 * ‖z‖ - 1)) * radialZeroExt f z

lemma cutoffRadialExt_eq_radialZeroExt {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : (1 / 2 : ℝ) ≤ ‖z‖) :
    cutoffRadialExt f z = radialZeroExt f z := by
  unfold cutoffRadialExt
  have h1 : min (1 : ℝ) (4 * ‖z‖ - 1) = 1 := min_eq_left (by linarith)
  rw [h1, max_eq_right zero_le_one, one_mul]

lemma cutoffRadialExt_eq_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : ‖z‖ ≤ (1 / 4 : ℝ)) :
    cutoffRadialExt f z = 0 := by
  unfold cutoffRadialExt
  have h1 : min (1 : ℝ) (4 * ‖z‖ - 1) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [max_eq_left h1, zero_mul]

/-- The radial projection `z ↦ ‖z‖⁻¹ • z` is `8`-Lipschitz on `{z | 1/4 ≤ ‖z‖}`. -/
lemma norm_radialProj_sub_le {d : ℕ} {z₁ z₂ : EuclideanSpace ℝ (Fin (d + 1))}
    (h1 : (1 / 4 : ℝ) ≤ ‖z₁‖) (h2 : (1 / 4 : ℝ) ≤ ‖z₂‖) :
    ‖(‖z₁‖)⁻¹ • z₁ - (‖z₂‖)⁻¹ • z₂‖ ≤ 8 * ‖z₁ - z₂‖ := by
  have hz1 : 0 < ‖z₁‖ := by linarith
  have hz2 : 0 < ‖z₂‖ := by linarith
  have hsplit : (‖z₁‖)⁻¹ • z₁ - (‖z₂‖)⁻¹ • z₂ =
      (‖z₁‖)⁻¹ • (z₁ - z₂) + ((‖z₁‖)⁻¹ - (‖z₂‖)⁻¹) • z₂ := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have hterm1 : ‖(‖z₁‖)⁻¹ • (z₁ - z₂)‖ = ‖z₁ - z₂‖ / ‖z₁‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz1.le), inv_mul_eq_div]
  have hterm2 : ‖((‖z₁‖)⁻¹ - (‖z₂‖)⁻¹) • z₂‖ = |‖z₂‖ - ‖z₁‖| / ‖z₁‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : (‖z₁‖)⁻¹ - (‖z₂‖)⁻¹ = (‖z₂‖ - ‖z₁‖) / (‖z₁‖ * ‖z₂‖) := by
      field_simp [hz1.ne', hz2.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hz1 hz2)]
    field_simp [hz1.ne', hz2.ne']
  have habs : |‖z₂‖ - ‖z₁‖| ≤ ‖z₁ - z₂‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le z₁ z₂
  calc ‖(‖z₁‖)⁻¹ • (z₁ - z₂) + ((‖z₁‖)⁻¹ - (‖z₂‖)⁻¹) • z₂‖
      ≤ ‖(‖z₁‖)⁻¹ • (z₁ - z₂)‖ + ‖((‖z₁‖)⁻¹ - (‖z₂‖)⁻¹) • z₂‖ := norm_add_le _ _
    _ = ‖z₁ - z₂‖ / ‖z₁‖ + |‖z₂‖ - ‖z₁‖| / ‖z₁‖ := by rw [hterm1, hterm2]
    _ ≤ ‖z₁ - z₂‖ / ‖z₁‖ + ‖z₁ - z₂‖ / ‖z₁‖ :=
        add_le_add le_rfl (div_le_div_of_nonneg_right habs hz1.le)
    _ = (2 / ‖z₁‖) * ‖z₁ - z₂‖ := by ring
    _ ≤ 8 * ‖z₁ - z₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_le_iff₀ hz1]; linarith

/-- If `f` is Lipschitz on `unitSphere`, then `cutoffRadialExt f` is globally Lipschitz on `ℝ^{d+1}`. -/
lemma exists_lipschitzWith_cutoffRadialExt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hfLip : ∃ L : NNReal, LipschitzOnWith L f (unitSphere (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∃ L_F : NNReal, LipschitzWith L_F (cutoffRadialExt f) := by
  obtain ⟨L, hL⟩ := hfLip
  have hS_comp : IsCompact (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := isCompact_sphere 0 1
  obtain ⟨Mf₀, hMf₀⟩ := exists_norm_bound_on_compact hS_comp hL.continuousOn
  let Mf : ℝ := max Mf₀ 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hMf_bd : ∀ z : EuclideanSpace ℝ (Fin (d + 1)), |radialZeroExt f z| ≤ Mf := by
    intro z
    by_cases hz : z = 0
    · simp [radialZeroExt, hz, hMf_nn]
    · simp only [radialZeroExt, hz, ↓reduceIte]
      have hmem : (‖z‖)⁻¹ • z ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
        simp [unitSphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      exact (by simpa [Real.norm_eq_abs] using hMf₀ _ hmem : |f ((‖z‖)⁻¹ • z)| ≤ Mf₀).trans (le_max_left _ _)
  let χ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z => max (0 : ℝ) (min 1 (4 * ‖z‖ - 1))
  have hχ_bounds : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_lip : ∀ z₁ z₂, |χ z₁ - χ z₂| ≤ 4 * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    have hmax : ∀ c a b : ℝ, |max c a - max c b| ≤ |a - b| := fun c a b => by
      rw [max_def, max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have hmin : ∀ c a b : ℝ, |min c a - min c b| ≤ |a - b| := fun c a b => by
      rw [min_def, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have h1 := hmax (0 : ℝ) (min 1 (4 * ‖z₁‖ - 1)) (min 1 (4 * ‖z₂‖ - 1))
    have h2 := hmin (1 : ℝ) (4 * ‖z₁‖ - 1) (4 * ‖z₂‖ - 1)
    have h3 : |(4 * ‖z₁‖ - 1) - (4 * ‖z₂‖ - 1)| = 4 * |‖z₁‖ - ‖z₂‖| := by
      have : (4 * ‖z₁‖ - 1) - (4 * ‖z₂‖ - 1) = 4 * (‖z₁‖ - ‖z₂‖) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (h1.trans h2).trans (by rw [h3]; exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z₁ z₂) (by norm_num))
  let C_F : ℝ := 4 * Mf + 8 * (L : ℝ)
  have hC_nn : 0 ≤ C_F := by positivity
  refine ⟨⟨C_F, hC_nn⟩, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  change |cutoffRadialExt f z₁ - cutoffRadialExt f z₂| ≤ C_F * ‖z₁ - z₂‖
  by_cases h1 : ‖z₁‖ ≤ 1 / 4 <;> by_cases h2 : ‖z₂‖ ≤ 1 / 4
  · rw [cutoffRadialExt_eq_zero f h1, cutoffRadialExt_eq_zero f h2, sub_self, abs_zero]
    positivity
  · have hχ1 : χ z₁ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [cutoffRadialExt_eq_zero f h1, zero_sub, abs_neg]
    change |χ z₂ * radialZeroExt f z₂| ≤ C_F * ‖z₁ - z₂‖
    rw [abs_mul, ← sub_zero (χ z₂), ← hχ1, abs_sub_comm]
    calc |χ z₁ - χ z₂| * |radialZeroExt f z₂|
        ≤ (4 * ‖z₁ - z₂‖) * Mf := mul_le_mul (hχ_lip z₁ z₂) (hMf_bd z₂) (abs_nonneg _) (by positivity)
      _ ≤ C_F * ‖z₁ - z₂‖ := by
          have : (4 * ‖z₁ - z₂‖) * Mf = (4 * Mf) * ‖z₁ - z₂‖ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by dsimp only [C_F]; linarith [L.coe_nonneg]) (norm_nonneg _)
  · have hχ2 : χ z₂ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [cutoffRadialExt_eq_zero f h2, sub_zero]
    change |χ z₁ * radialZeroExt f z₁| ≤ C_F * ‖z₁ - z₂‖
    rw [abs_mul, ← sub_zero (χ z₁), ← hχ2]
    calc |χ z₁ - χ z₂| * |radialZeroExt f z₁|
        ≤ (4 * ‖z₁ - z₂‖) * Mf := mul_le_mul (hχ_lip z₁ z₂) (hMf_bd z₁) (abs_nonneg _) (by positivity)
      _ ≤ C_F * ‖z₁ - z₂‖ := by
          have : (4 * ‖z₁ - z₂‖) * Mf = (4 * Mf) * ‖z₁ - z₂‖ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by dsimp only [C_F]; linarith [L.coe_nonneg]) (norm_nonneg _)
  · push Not at h1 h2
    have hz1 : z₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
    have hz2 : z₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; linarith
    have hm1 : (‖z₁‖)⁻¹ • z₁ ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
      simp [unitSphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz1)]
    have hm2 : (‖z₂‖)⁻¹ • z₂ ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
      simp [unitSphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz2)]
    have hrad_diff : |radialZeroExt f z₁ - radialZeroExt f z₂| ≤ 8 * (L : ℝ) * ‖z₁ - z₂‖ := by
      simp only [radialZeroExt, hz1, hz2, ↓reduceIte]
      have hlip := hL.dist_le_mul _ hm1 _ hm2
      rw [Real.dist_eq, dist_eq_norm] at hlip
      calc |f ((‖z₁‖)⁻¹ • z₁) - f ((‖z₂‖)⁻¹ • z₂)|
          ≤ (L : ℝ) * ‖(‖z₁‖)⁻¹ • z₁ - (‖z₂‖)⁻¹ • z₂‖ := hlip
        _ ≤ (L : ℝ) * (8 * ‖z₁ - z₂‖) :=
            mul_le_mul_of_nonneg_left (norm_radialProj_sub_le h1.le h2.le) L.coe_nonneg
        _ = 8 * (L : ℝ) * ‖z₁ - z₂‖ := by ring
    change |χ z₁ * radialZeroExt f z₁ - χ z₂ * radialZeroExt f z₂| ≤ C_F * ‖z₁ - z₂‖
    have hrew : χ z₁ * radialZeroExt f z₁ - χ z₂ * radialZeroExt f z₂ =
        (χ z₁ - χ z₂) * radialZeroExt f z₁ + χ z₂ * (radialZeroExt f z₁ - radialZeroExt f z₂) := by ring
    rw [hrew]
    calc |(χ z₁ - χ z₂) * radialZeroExt f z₁ + χ z₂ * (radialZeroExt f z₁ - radialZeroExt f z₂)|
        ≤ |(χ z₁ - χ z₂) * radialZeroExt f z₁| + |χ z₂ * (radialZeroExt f z₁ - radialZeroExt f z₂)| :=
          abs_add_le _ _
      _ = |χ z₁ - χ z₂| * |radialZeroExt f z₁| + |χ z₂| * |radialZeroExt f z₁ - radialZeroExt f z₂| := by
          rw [abs_mul, abs_mul]
      _ ≤ (4 * ‖z₁ - z₂‖) * Mf + 1 * (8 * (L : ℝ) * ‖z₁ - z₂‖) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (hχ_lip z₁ z₂) (hMf_bd z₁) (abs_nonneg _) (by positivity)
          · refine mul_le_mul ?_ hrad_diff (abs_nonneg _) zero_le_one
            rw [abs_of_nonneg (hχ_bounds z₂).1]; exact (hχ_bounds z₂).2
      _ = C_F * ‖z₁ - z₂‖ := by dsimp only [C_F]; ring

/-! ## Section 2: Gradient of Mollified Lipschitz Functions -/

/-- Elementary directional derivative along a line `t ↦ z + t • v` at `t = 0`. -/
lemma hasDerivAt_line {d : ℕ} (z v : EuclideanSpace ℝ (Fin (d + 1))) :
    HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have heq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (z + (0 + t) • v - (z + (0 : ℝ) • v)) = v := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [zero_add, zero_smul, add_zero, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht', one_smul]
  exact tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)

/-- For a globally `L`-Lipschitz function `F`, `‖gradient F z‖ ≤ L` at every point `z`. -/
lemma norm_gradient_le_of_lipschitzWith {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {L : NNReal} (hF : LipschitzWith L F)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖gradient F z‖ ≤ (L : ℝ) := by
  by_cases hdiff : DifferentiableAt ℝ F z
  · set g := gradient F z
    by_cases hg0 : g = 0
    · rw [hg0, norm_zero]; exact L.coe_nonneg
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hline : HasDerivAt (fun t : ℝ => z + t • g) g 0 := hasDerivAt_line z g
    have hcomp : HasDerivAt (fun t : ℝ => F (z + t • g)) (⟪g, g⟫_ℝ) 0 := by
      have hfd : HasFDerivAt F (InnerProductSpace.toDual ℝ _ g) (z + (0 : ℝ) • g) := by
        rw [zero_smul, add_zero]; exact hdiff.hasGradientAt.hasFDerivAt
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd.comp_hasDerivAt 0 hline
    have htend : Tendsto (fun t : ℝ => (F (z + t • g) - F z) / t) (𝓝[≠] 0) (𝓝 (⟪g, g⟫_ℝ)) := by
      simpa [slope_def_field, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    have hle : |⟪g, g⟫_ℝ| ≤ (L : ℝ) * ‖g‖ := by
      refine le_of_tendsto htend.abs ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ht
      rw [abs_div]
      have hlip := hF.dist_le_mul (z + t • g) z
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
      rw [div_le_iff₀ (abs_pos.mpr ht_ne)]
      linarith
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hle
    exact le_of_mul_le_mul_right hle hg_pos
  · rw [gradient_eq_zero_of_not_differentiableAt hdiff, norm_zero]
    exact L.coe_nonneg

/-- The gradient of a globally Lipschitz function is locally integrable on `ℝ^{d+1}`. -/
lemma locallyIntegrable_gradient_of_lipschitzWith {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {L : NNReal} (hF : LipschitzWith L F) :
    LocallyIntegrable (gradient F) volume := by
  have hmeas : Measurable (gradient F) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ F)
  intro z
  refine ⟨Metric.closedBall z 1, Metric.closedBall_mem_nhds z zero_lt_one, ?_⟩
  refine Integrable.mono' (integrableOn_const (hs := measure_closedBall_lt_top.ne) (C := (L : ℝ)))
    hmeas.aestronglyMeasurable.restrict ?_
  exact Eventually.of_forall fun w => norm_gradient_le_of_lipschitzWith hF w

/-- For a globally Lipschitz `F` and a bump function `φ`,
    `gradient (φ.normed volume ⋆ F) z = (φ.normed volume ⋆ gradient F) z`. -/
lemma gradient_convolution_normed_eq {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {L : NNReal} (hF : LipschitzWith L F)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d + 1))))
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    gradient (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) z =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (gradient F)) z := by
  set fφ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have hsm : ContDiff ℝ ∞ fφ :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hF.continuous.locallyIntegrable
  have hdiff_fφ : DifferentiableAt ℝ fφ z := hsm.contDiffAt.differentiableAt (by simp)
  apply ext_inner_right ℝ
  intro v
  -- Left-hand side as directional derivative limit `(fφ (z + t • v) - fφ z) / t`:
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := hasDerivAt_line z v
  have hcomp : HasDerivAt (fun t : ℝ => fφ (z + t • v)) (⟪gradient fφ z, v⟫_ℝ) 0 := by
    have hfd : HasFDerivAt fφ (InnerProductSpace.toDual ℝ _ (gradient fφ z)) (z + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hdiff_fφ.hasGradientAt.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd.comp_hasDerivAt 0 hline
  have htend_lhs : Tendsto (fun t : ℝ => (fφ (z + t • v) - fφ z) / t) (𝓝[≠] 0) (𝓝 (⟪gradient fφ z, v⟫_ℝ)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hcomp
  -- Right-hand side via dominated convergence under the integral sign:
  have hconv_int : ∀ x, Integrable (fun y => φ.normed volume y * F (x - y)) volume := fun x =>
    φ.hasCompactSupport_normed.convolutionExists_left (L := ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed hF.continuous.locallyIntegrable x
  have hgrad_int : Integrable (fun y => φ.normed volume y • gradient F (z - y)) volume := by
    have hmeas : Measurable (gradient F) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ F)
    refine Integrable.mono' (φ.integrable_normed.mul_const (L : ℝ)) ?_ ?_
    · exact (φ.continuous_normed.measurable.smul (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (norm_gradient_le_of_lipschitzWith hF (z - y)) (φ.nonneg_normed y)
  have htend_rhs : Tendsto (fun t : ℝ => (fφ (z + t • v) - fφ z) / t) (𝓝[≠] 0)
      (𝓝 (∫ y, φ.normed volume y * ⟪gradient F (z - y), v⟫_ℝ ∂volume)) := by
    have hrew : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        (fφ (z + t • v) - fφ z) / t =
        ∫ y, φ.normed volume y * ((F (z - y + t • v) - F (z - y)) / t) ∂volume := by
      filter_upwards [self_mem_nhdsWithin] with t _ht
      dsimp only [fφ]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub (hconv_int (z + t • v)) (hconv_int z), ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      have harg : z + t • v - y = z - y + t • v := by abel
      rw [harg]; ring
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun y => φ.normed volume y * ((L : ℝ) * ‖v‖)) ?_ ?_
      (φ.integrable_normed.mul_const ((L : ℝ) * ‖v‖)) ?_).congr' (hrew.mono fun _ h => h.symm)
    · refine Eventually.of_forall fun t => ?_
      have hcont : Continuous (fun y => φ.normed volume y * ((F (z - y + t • v) - F (z - y)) / t)) :=
        φ.continuous_normed.mul ((((hF.continuous.comp ((continuous_const.sub continuous_id).add continuous_const)).sub
          (hF.continuous.comp (continuous_const.sub continuous_id))).div_const t))
      exact hcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ht
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed y), abs_div]
      refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed y)
      have hlip := hF.dist_le_mul (z - y + t • v) (z - y)
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
      rw [div_le_iff₀ (abs_pos.mpr ht_ne)]
      linarith
    · have hae_diff : ∀ᵐ w ∂volume, DifferentiableAt ℝ F w := hF.ae_differentiableAt_of_real
      have hae_sub : ∀ᵐ y ∂volume, DifferentiableAt ℝ F (z - y) :=
        (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hae_diff
      filter_upwards [hae_sub] with y hy
      have hline_y : HasDerivAt (fun t : ℝ => z - y + t • v) v 0 := hasDerivAt_line (z - y) v
      have hcomp_y : HasDerivAt (fun t : ℝ => F (z - y + t • v)) (⟪gradient F (z - y), v⟫_ℝ) 0 := by
        have hfd : HasFDerivAt F (InnerProductSpace.toDual ℝ _ (gradient F (z - y))) (z - y + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]; exact hy.hasGradientAt.hasFDerivAt
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd.comp_hasDerivAt 0 hline_y
      have hslope : Tendsto (fun t : ℝ => (F (z - y + t • v) - F (z - y)) / t)
          (𝓝[≠] 0) (𝓝 (⟪gradient F (z - y), v⟫_ℝ)) := by
        simpa [slope_def_field, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hcomp_y
      exact hslope.const_mul (φ.normed volume y)
  have heq := tendsto_nhds_unique htend_lhs htend_rhs
  rw [heq]
  -- Pull `⟪·, v⟫_ℝ` outside the integral using `innerSL ℝ v`:
  have hcomm := (innerSL ℝ v).integral_comp_comm hgrad_int
  have hpull : (∫ y, φ.normed volume y * ⟪gradient F (z - y), v⟫_ℝ ∂volume) =
      ∫ y, (innerSL ℝ v) (φ.normed volume y • gradient F (z - y)) ∂volume := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm]
  rw [hpull, hcomm, innerSL_apply_apply, real_inner_comm]
  rfl

/-- Uniform gradient bound for the mollification of a globally `L`-Lipschitz function. -/
lemma norm_gradient_convolution_normed_le {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {L : NNReal} (hF : LipschitzWith L F)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d + 1))))
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖gradient (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) z‖ ≤ (L : ℝ) := by
  rw [gradient_convolution_normed_eq hF φ z]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
  calc ‖∫ y, φ.normed volume y • gradient F (z - y) ∂volume‖
      ≤ ∫ y, ‖φ.normed volume y • gradient F (z - y)‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ y, φ.normed volume y * (L : ℝ) ∂volume := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (φ.integrable_normed.mul_const (L : ℝ)) (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (norm_gradient_le_of_lipschitzWith hF (z - y)) (φ.nonneg_normed y)
    _ = (L : ℝ) := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-! ## Section 3: Single-Radius Polar Fubini & Spherical Gradient Identities -/

/-- If a property `P` holds `volume`-a.e. on `ℝ^{d+1}`, then there exists a radius
    `r₀ ∈ (3/4, 5/4)` such that `P (r₀ • X)` holds for `sphereMeasure d`-a.e. `X`. -/
lemma exists_radius_ae_sphereMeasure {d : ℕ}
    {P : EuclideanSpace ℝ (Fin (d + 1)) → Prop}
    (hP : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))), P z) :
    ∃ r₀ ∈ Ioo (3 / 4 : ℝ) (5 / 4), ∀ᵐ X ∂(sphereMeasure d), P (r₀ • X) := by
  obtain ⟨N, hNP, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  -- `∫⁻ z, N.indicator 1 z ∂volume = 0`:
  have hzero : ∫⁻ z, N.indicator (fun _ => (1 : ℝ≥0∞)) z ∂volume = 0 := by
    rw [lintegral_indicator hNm, setLIntegral_one, hN0]
  have h0 : ∫⁻ z, N.indicator (fun _ => (1 : ℝ≥0∞)) z ∂volume =
      ∫⁻ z : ({(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ : Set _),
        N.indicator (fun _ => (1 : ℝ≥0∞)) z.1 ∂(volume.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  rw [h0] at hzero
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).measurePreserving_homeomorphUnitSphereProd
  have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
    (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × Ioi (0 : ℝ) =>
      N.indicator (fun _ => (1 : ℝ≥0∞)) ((homeomorphUnitSphereProd _).symm q).1)
  have hsimp : (fun z : ({(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ : Set _) =>
      N.indicator (fun _ => (1 : ℝ≥0∞))
        ((homeomorphUnitSphereProd _).symm (homeomorphUnitSphereProd _ z)).1) =
      fun z => N.indicator (fun _ => (1 : ℝ≥0∞)) z.1 := by ext z; simp
  rw [hsimp] at hcomp
  rw [hcomp] at hzero
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 1 = d := by
    rw [finrank_euclideanSpace_fin]; simp
  rw [hdim] at hzero
  have hFm : Measurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × Ioi (0 : ℝ) =>
      N.indicator (fun _ => (1 : ℝ≥0∞)) ((homeomorphUnitSphereProd _).symm q).1) :=
    (measurable_const.indicator hNm).comp
      (continuous_subtype_val.comp (homeomorphUnitSphereProd _).symm.continuous).measurable
  rw [lintegral_prod_symm _ hFm.aemeasurable] at hzero
  have hinner_m : Measurable (fun r : Ioi (0 : ℝ) =>
      ∫⁻ X : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        N.indicator (fun _ => (1 : ℝ≥0∞)) (r.1 • X.1) ∂volume.toSphere) :=
    hFm.lintegral_prod_left'
  have hae_r : ∀ᵐ r : Ioi (0 : ℝ) ∂(Measure.volumeIoiPow d),
      ∫⁻ X : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        N.indicator (fun _ => (1 : ℝ≥0∞)) (r.1 • X.1) ∂volume.toSphere = 0 :=
    (lintegral_eq_zero_iff hinner_m).mp hzero
  -- The interval `(3/4, 5/4) ⊂ Ioi 0` has positive `volumeIoiPow d`-measure:
  let S_r : Set (Ioi (0 : ℝ)) := {r | r.1 ∈ Ioo (3 / 4 : ℝ) (5 / 4)}
  have hS_pos : 0 < Measure.volumeIoiPow d S_r := by
    have hSm : MeasurableSet S_r := measurableSet_Ioo.preimage measurable_subtype_coe
    rw [Measure.volumeIoiPow, withDensity_apply _ hSm]
    have hle : ∫⁻ _r in S_r, ENNReal.ofReal ((3 / 4 : ℝ) ^ d) ∂(volume.comap Subtype.val) ≤
        ∫⁻ r in S_r, ENNReal.ofReal (r.1 ^ d) ∂(volume.comap Subtype.val) :=
      setLIntegral_mono' hSm fun r hr =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hr.1.le d)
    refine lt_of_lt_of_le ?_ hle
    rw [setLIntegral_const]
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((3 / 4 : ℝ) ^ d) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hm_pos : (0 : ℝ≥0∞) < (volume.comap Subtype.val) S_r := by
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => measurableSet_Ioi.subtype_image hs) _ hSm]
      have himg : Subtype.val '' S_r = Ioo (3 / 4 : ℝ) (5 / 4) := by
        ext x; constructor
        · rintro ⟨⟨r, _⟩, hr, rfl⟩; exact hr
        · intro hx; exact ⟨⟨x, show (0 : ℝ) < x by linarith [hx.1]⟩, hx, rfl⟩
      rw [himg, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact ENNReal.mul_pos hc_pos.ne' hm_pos.ne'
  have hne : (S_r ∩ {r : Ioi (0 : ℝ) |
      ∫⁻ X : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        N.indicator (fun _ => (1 : ℝ≥0∞)) (r.1 • X.1) ∂volume.toSphere = 0}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : S_r ⊆ {r : Ioi (0 : ℝ) |
        ∫⁻ X : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          N.indicator (fun _ => (1 : ℝ≥0∞)) (r.1 • X.1) ∂volume.toSphere ≠ 0} := by
      intro r hr heq
      have : r ∈ (∅ : Set (Ioi (0 : ℝ))) := hemp ▸ ⟨hr, heq⟩
      exact this
    exact hS_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_r))
  obtain ⟨r, hrS, hr0⟩ := hne
  refine ⟨r.1, hrS, ?_⟩
  have hpre_m : MeasurableSet {X : EuclideanSpace ℝ (Fin (d + 1)) | r.1 • X ∈ N} :=
    hNm.preimage (measurable_id.const_smul r.1)
  have hmeas_zero : sphereMeasure d {X : EuclideanSpace ℝ (Fin (d + 1)) | r.1 • X ∈ N} = 0 := by
    unfold sphereMeasure
    rw [Measure.map_apply measurable_subtype_coe hpre_m]
    have hind : (Subtype.val ⁻¹' {X : EuclideanSpace ℝ (Fin (d + 1)) | r.1 • X ∈ N}).indicator
        (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (1 : ℝ≥0∞)) =
        fun X => N.indicator (fun _ => (1 : ℝ≥0∞)) (r.1 • X.1) := by
      ext X; by_cases h : r.1 • X.1 ∈ N <;> simp [Set.indicator, h]
    rw [← setLIntegral_one, ← lintegral_indicator (hpre_m.preimage measurable_subtype_coe), hind]
    exact hr0
  have hae_notN : ∀ᵐ X ∂(sphereMeasure d), r.1 • X ∉ N := by
    rw [ae_iff]; simpa using hmeas_zero
  exact hae_notN.mono fun X hX => by
    by_contra hnot
    exact hX (hNP hnot)

/-- For any `C^∞` function `g` and `X ∈ S^d`, `sphericalGrad g X = gradient g X - ⟪gradient g X, X⟫ • X`. -/
lemma sphericalGrad_smooth_eq {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : ContDiff ℝ ∞ g) {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    sphericalGrad g X = gradient g X - ⟪gradient g X, X⟫_ℝ • X := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hXne : X ≠ 0 := by intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  -- Compute `HasFDerivAt (fun w => ‖w‖⁻¹ • w) (fun v => v - ⟪X, v⟫ • X) X`:
  have hsq_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) => ‖w‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ _ X) X := by
    have h0 := (hasFDerivAt_id (𝕜 := ℝ) X).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) X)
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) => ‖w‖ ^ 2) _ X :=
      h0.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp)
    have heq_f : fderivInnerCLM ℝ (id X, id X) ∘SL
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))) =
        (2 : ℝ) • InnerProductSpace.toDual ℝ _ X := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, real_inner_comm X v]; ring
    rw [heq_f] at h1
    exact h1
  have hnorm_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) => ‖w‖)
      (InnerProductSpace.toDual ℝ _ X) X := by
    have h0 := (Real.hasDerivAt_sqrt (by rw [hXn]; norm_num : ‖X‖ ^ 2 ≠ 0)).comp_hasFDerivAt X hsq_fd
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) => ‖w‖) _ X :=
      h0.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [Real.sqrt_sq (norm_nonneg w)])
    have heq_f : (1 / (2 * Real.sqrt (‖X‖ ^ 2))) • ((2 : ℝ) • InnerProductSpace.toDual ℝ _ X) =
        InnerProductSpace.toDual ℝ _ X := by
      rw [hXn]; ext v; simp
    rw [heq_f] at h1
    exact h1
  have hinv_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) => (‖w‖)⁻¹)
      (-(InnerProductSpace.toDual ℝ _ X)) X := by
    have h1 := (hasDerivAt_inv (by rw [hXn]; norm_num : ‖X‖ ≠ 0)).comp_hasFDerivAt X hnorm_fd
    have heq_f : (-(‖X‖ ^ 2)⁻¹) • InnerProductSpace.toDual ℝ _ X = -(InnerProductSpace.toDual ℝ _ X) := by
      rw [hXn]; simp
    rw [heq_f] at h1
    exact h1
  have hproj_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) => (‖w‖)⁻¹ • w)
      ((1 : ℝ) • ContinuousLinearMap.id ℝ _ + (-(InnerProductSpace.toDual ℝ _ X)).smulRight X) X := by
    have h1 := hinv_fd.smul (hasFDerivAt_id X)
    rw [hXn, inv_one] at h1
    exact h1
  have hg_fd : HasFDerivAt g (InnerProductSpace.toDual ℝ _ (gradient g X)) ((fun w => (‖w‖)⁻¹ • w) X) := by
    dsimp only; rw [hXn, inv_one, one_smul]
    exact (hg.contDiffAt.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
  have hcomp_fd := HasFDerivAt.comp (f := fun w : EuclideanSpace ℝ (Fin (d + 1)) => (‖w‖)⁻¹ • w) X hg_fd hproj_fd
  have hev : radialZeroExt g =ᶠ[𝓝 X] (fun w => g ((‖w‖)⁻¹ • w)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hXne] with w hw
    have hw0 : w ≠ 0 := hw
    simp [radialZeroExt, hw0]
  have hrad_fd := hcomp_fd.congr_of_eventuallyEq hev
  have hgrad_rad : HasGradientAt (radialZeroExt g) (gradient g X - ⟪gradient g X, X⟫_ℝ • X) X := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hrad_fd using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
      ContinuousLinearMap.id_apply, one_smul, inner_sub_left, inner_smul_left, inner_add_right,
      inner_smul_right, RCLike.conj_to_real]
    ring
  exact hgrad_rad.gradient

/-- For any `C^∞` function `g` and `X ∈ S^d`, `‖sphericalGrad g X‖ ≤ ‖gradient g X‖`. -/
lemma norm_sphericalGrad_le_norm_gradient {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : ContDiff ℝ ∞ g) {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    ‖sphericalGrad g X‖ ≤ ‖gradient g X‖ := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  rw [sphericalGrad_smooth_eq hg hX]
  have hsq : ‖gradient g X - ⟪gradient g X, X⟫_ℝ • X‖ ^ 2 ≤ ‖gradient g X‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hXn, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right]
    nlinarith [sq_nonneg ⟪gradient g X, X⟫_ℝ]
  nlinarith [norm_nonneg (gradient g X - ⟪gradient g X, X⟫_ℝ • X), norm_nonneg (gradient g X)]

/-- Scaling identity: `gradient (fun z => f (r • z)) X = r • gradient f (r • X)` for smooth `f`. -/
lemma gradient_comp_smul {d : ℕ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {r : ℝ} {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hf : DifferentiableAt ℝ f (r • X)) :
    gradient (fun z => f (r • z)) X = r • gradient f (r • X) := by
  have hcomp : HasFDerivAt (fun z => f (r • z))
      ((InnerProductSpace.toDual ℝ _ (gradient f (r • X))).comp (r • ContinuousLinearMap.id ℝ _)) X :=
    hf.hasGradientAt.hasFDerivAt.comp X ((hasFDerivAt_id X).const_smul r)
  have hgrad : HasGradientAt (fun z => f (r • z)) (r • gradient f (r • X)) X := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1
    ext v
    simp
  exact hgrad.gradient

/-- At a differentiability point `r₀ • X` of `cutoffRadialExt f` with `r₀ > 1/2` and `X ∈ S^d`,
    `sphericalGrad f X = r₀ • gradient (cutoffRadialExt f) (r₀ • X)` and `⟪sphericalGrad f X, X⟫ = 0`. -/
lemma sphericalGrad_eq_smul_gradient_cutoff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {r₀ : ℝ} (hr₀ : (1 / 2 : ℝ) < r₀)
    {X : EuclideanSpace ℝ (Fin (d + 1))} (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (hdiff : DifferentiableAt ℝ (cutoffRadialExt f) (r₀ • X)) :
    sphericalGrad f X = r₀ • gradient (cutoffRadialExt f) (r₀ • X) ∧
      ⟪sphericalGrad f X, X⟫_ℝ = 0 := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hr₀_pos : 0 < r₀ := by linarith
  have hXne : X ≠ 0 := by intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  -- Near `X`, `radialZeroExt f w = cutoffRadialExt f (r₀ • w)`:
  have hev : radialZeroExt f =ᶠ[𝓝 X] (fun w => cutoffRadialExt f (r₀ • w)) := by
    have hopen : IsOpen {w : EuclideanSpace ℝ (Fin (d + 1)) | (1 / 2 : ℝ) < ‖r₀ • w‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.const_smul r₀))
    have hmem : X ∈ {w : EuclideanSpace ℝ (Fin (d + 1)) | (1 / 2 : ℝ) < ‖r₀ • w‖} := by
      simpa [norm_smul, Real.norm_of_nonneg hr₀_pos.le, hXn] using hr₀
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hw_half : (1 / 2 : ℝ) < ‖r₀ • w‖ := hw
    rw [cutoffRadialExt_eq_radialZeroExt f hw_half.le]
    have hrw_ne : r₀ • w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_half; linarith
    have hw_ne : w ≠ 0 := fun h0 => hrw_ne (by simp [h0])
    simp only [radialZeroExt, hrw_ne, hw_ne, ↓reduceIte, norm_smul, Real.norm_of_nonneg hr₀_pos.le,
      mul_inv, smul_smul]
    congr 2
    rw [mul_comm r₀⁻¹ ‖w‖⁻¹, mul_assoc, inv_mul_cancel₀ hr₀_pos.ne', mul_one]
  have hgrad_eq : sphericalGrad f X = r₀ • gradient (cutoffRadialExt f) (r₀ • X) := by
    unfold sphericalGrad
    rw [hev.gradient_eq]
    exact gradient_comp_smul hdiff
  refine ⟨hgrad_eq, ?_⟩
  -- Orthogonality `⟪sphericalGrad f X, X⟫ = 0` from `0`-homogeneity of `radialZeroExt f`:
  have hdiff_rad : DifferentiableAt ℝ (radialZeroExt f) X :=
    (hdiff.comp X ((differentiableAt_id).const_smul r₀)).congr_of_eventuallyEq hev
  have hline : HasDerivAt (fun t : ℝ => t • X) X (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const X
  have hcomp : HasDerivAt (fun t : ℝ => radialZeroExt f (t • X)) (⟪sphericalGrad f X, X⟫_ℝ) (1 : ℝ) := by
    have hfd : HasFDerivAt (radialZeroExt f)
        (InnerProductSpace.toDual ℝ _ (sphericalGrad f X)) ((fun t : ℝ => t • X) 1) := by
      simpa [sphericalGrad] using hdiff_rad.hasGradientAt.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd.comp_hasDerivAt (1 : ℝ) hline
  have hev_t : (fun t : ℝ => radialZeroExt f (t • X)) =ᶠ[𝓝 (1 : ℝ)] (fun _ => radialZeroExt f X) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    have ht0 : 0 < t := ht
    have htX : t • X ≠ 0 := smul_ne_zero ht0.ne' hXne
    simp only [radialZeroExt, htX, hXne, ↓reduceIte, norm_smul, Real.norm_of_nonneg ht0.le,
      mul_inv, smul_smul]
    congr 1
    rw [mul_comm t⁻¹ ‖X‖⁻¹, mul_assoc, inv_mul_cancel₀ ht0.ne', mul_one]
  exact hcomp.unique ((hasDerivAt_const (1 : ℝ) (radialZeroExt f X)).congr_of_eventuallyEq hev_t)

/-! ## Section 4: Proposition 2.1 for General Lipschitz `f` -/

/-- Proposition 2.1 (Weighted spherical trace inequality from Borell--Brascamp--Lieb). -/
theorem proposition_2_1_bbl_trace_proved
    (hBBL : BorellBrascampLiebMarginal)
    {d : ℕ} (hd : 3 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    (hvol : 0 < (sphereMeasure d).real K)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (_hE : Module.finrank ℝ E = 2)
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
  classical
  obtain ⟨L_f, hL_f⟩ := hfLip
  obtain ⟨L_F, hF_lip⟩ := exists_lipschitzWith_cutoffRadialExt ⟨L_f, hL_f⟩
  let F_cut := cutoffRadialExt f
  -- Bump sequence `φ k` with `rIn = 1 / (2 * (k + 4))`, `rOut = 1 / (k + 4)`:
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin (d + 1))) := fun k =>
    { rIn := 1 / (2 * ((k : ℝ) + 4))
      rOut := 1 / ((k : ℝ) + 4)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]; linarith }
  let fk : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun k =>
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F_cut
  have hfk_smooth : ∀ k, ContDiff ℝ ∞ (fk k) := fun k =>
    (φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed
      hF_lip.continuous.locallyIntegrable
  -- Uniform approximation `|fk k z - F_cut z| ≤ L_F / (k + 4)`:
  have hfk_approx : ∀ k z, |fk k z - F_cut z| ≤ (L_F : ℝ) / ((k : ℝ) + 4) := fun k z => by
    have h1 := (φ k).dist_normed_convolution_le (μ := volume) (g := F_cut) (x₀ := z)
      (ε := (L_F : ℝ) / ((k : ℝ) + 4)) hF_lip.continuous.aestronglyMeasurable fun x hx => by
        have hdist : dist x z < 1 / ((k : ℝ) + 4) := by simpa [φ, Metric.mem_ball] using hx
        calc dist (F_cut x) (F_cut z) ≤ (L_F : ℝ) * dist x z := hF_lip.dist_le_mul x z
          _ ≤ (L_F : ℝ) * (1 / ((k : ℝ) + 4)) := mul_le_mul_of_nonneg_left hdist.le L_F.coe_nonneg
          _ = (L_F : ℝ) / ((k : ℝ) + 4) := by ring
    simpa [Real.dist_eq, fk] using h1
  -- A.e. differentiability of `F_cut` and a.e. convergence `gradient (fk k) z → gradient F_cut z`:
  have hae_diff : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))), DifferentiableAt ℝ F_cut z :=
    hF_lip.ae_differentiableAt_of_real
  have hae_grad : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
      Tendsto (fun k => gradient (fk k) z) atTop (𝓝 (gradient F_cut z)) := by
    have hφ_rOut : Tendsto (fun k : ℕ => (φ k).rOut) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 4) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [φ] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
    have hφ_ratio : ∀ᶠ k in atTop, (φ k).rOut ≤ 2 * (φ k).rIn :=
      Eventually.of_forall fun k => by
        dsimp only [φ]
        have hpos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
        have : 2 * (1 / (2 * ((k : ℝ) + 4))) = 1 / ((k : ℝ) + 4) := by field_simp [hpos.ne']
        linarith
    have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) (g := gradient F_cut) (K := 2) hφ_rOut hφ_ratio
      (locallyIntegrable_gradient_of_lipschitzWith hF_lip)
    filter_upwards [hconv] with z hz
    refine hz.congr fun k => ?_
    exact (gradient_convolution_normed_eq hF_lip (φ k) z).symm
  -- Single-radius polar Fubini: pick `r₀ ∈ (3/4, 5/4)` such that for `sphereMeasure d`-a.e. `X`,
  -- `r₀ • X` is a differentiability point of `F_cut` AND `gradient (fk k) (r₀ • X) → gradient F_cut (r₀ • X)`!
  obtain ⟨r₀, hr₀, hae_r₀⟩ := exists_radius_ae_sphereMeasure (d := d) (hae_diff.and hae_grad)
  have hr₀_pos : 0 < r₀ := by linarith [hr₀.1]
  have hr₀_half : (1 / 2 : ℝ) < r₀ := by linarith [hr₀.1]
  -- Define `gk k z := fk k (r₀ • z)`:
  let gk : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun k z => fk k (r₀ • z)
  have hgk_smooth : ∀ k, ContDiff ℝ ∞ (gk k) := fun k =>
    (hfk_smooth k).comp (contDiff_id.const_smul r₀)
  have hgk_approx : ∀ k, ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      |gk k X - f X| ≤ (L_F : ℝ) / ((k : ℝ) + 4) := fun k X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    have hXne : X ≠ 0 := by intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
    have hF_eq : F_cut (r₀ • X) = f X := by
      have hnorm : (1 / 2 : ℝ) ≤ ‖r₀ • X‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, hXn, mul_one]; exact hr₀_half.le
      dsimp only [F_cut]
      rw [cutoffRadialExt_eq_radialZeroExt f hnorm]
      have hrX : r₀ • X ≠ 0 := smul_ne_zero hr₀_pos.ne' hXne
      simp only [radialZeroExt, hrX, ↓reduceIte, norm_smul, Real.norm_of_nonneg hr₀_pos.le,
        hXn, mul_one, smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul]
    simpa [gk, hF_eq] using hfk_approx k (r₀ • X)
  -- Uniform gradient bound & a.e. gradient convergence for `gk`:
  have hgk_grad_bound : ∀ k, ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      ‖sphericalGrad (gk k) X‖ ≤ r₀ * (L_F : ℝ) := fun k X hX => by
    calc ‖sphericalGrad (gk k) X‖
        ≤ ‖gradient (gk k) X‖ := norm_sphericalGrad_le_norm_gradient (hgk_smooth k) hX
      _ = ‖r₀ • gradient (fk k) (r₀ • X)‖ := by
          rw [gradient_comp_smul ((hfk_smooth k).contDiffAt.differentiableAt (by simp))]
      _ = r₀ * ‖gradient (fk k) (r₀ • X)‖ := by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le]
      _ ≤ r₀ * (L_F : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_gradient_convolution_normed_le hF_lip (φ k) (r₀ • X)) hr₀_pos.le
  have hgk_grad_tend : ∀ᵐ X ∂(sphereMeasure d),
      Tendsto (fun k => sphericalGrad (gk k) X) atTop (𝓝 (sphericalGrad f X)) := by
    filter_upwards [ae_mem_unitSphere_sphereMeasure_bbl d, hae_r₀] with X hX ⟨hdiff_X, hgrad_X⟩
    have ⟨hsg_eq, hsg_orth⟩ := sphericalGrad_eq_smul_gradient_cutoff hr₀_half hX hdiff_X
    have h1 : Tendsto (fun k => gradient (gk k) X) atTop (𝓝 (sphericalGrad f X)) := by
      have hsm := hgrad_X.const_smul r₀
      rw [← hsg_eq] at hsm
      refine hsm.congr fun k => ?_
      exact (gradient_comp_smul ((hfk_smooth k).contDiffAt.differentiableAt (by simp))).symm
    have h2 : Tendsto (fun k => gradient (gk k) X - ⟪gradient (gk k) X, X⟫_ℝ • X)
        atTop (𝓝 (sphericalGrad f X - ⟪sphericalGrad f X, X⟫_ℝ • X)) :=
      h1.sub ((h1.inner tendsto_const_nhds).smul_const X)
    rw [hsg_orth, zero_smul, sub_zero] at h2
    refine h2.congr fun k => (sphericalGrad_smooth_eq (hgk_smooth k) hX).symm
  -- Compactness bounds on `f`, `m`, `s * m'(s)`, and positive mass `∫_K m(s) dV > 0`:
  have hK' := hK
  obtain ⟨C, _w_half, ⟨hCclosed, _hCconv, _hCcone⟩, _, _, hKeq⟩ := hK'
  have hKclosed : IsClosed K := hKeq ▸ hCclosed.inter Metric.isClosed_sphere
  have hKmeas : MeasurableSet K := hKclosed.measurableSet
  have hS_comp : IsCompact (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := isCompact_sphere 0 1
  obtain ⟨Mf₀, hMf₀⟩ := exists_norm_bound_on_compact hS_comp hL_f.continuousOn
  let Mf : ℝ := max Mf₀ 0
  have hMf : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), |f X| ≤ Mf := fun X hX =>
    (by simpa [Real.norm_eq_abs] using hMf₀ X hX : |f X| ≤ Mf₀).trans (le_max_left _ _)
  have hcont_m : ContinuousOn (fun X => m (projNorm E X)) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
    hmSmooth.continuousOn.comp (continuous_projNorm E).continuousOn fun X hX => by
      have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
      exact ⟨norm_nonneg _, (projNorm_le_norm_bbl E X).trans (by linarith)⟩
  obtain ⟨Bm₀, hBm₀⟩ := exists_norm_bound_on_compact hS_comp hcont_m
  let Bm : ℝ := max Bm₀ 0
  have hBm : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), |m (projNorm E X)| ≤ Bm := fun X hX =>
    (by simpa [Real.norm_eq_abs] using hBm₀ X hX : |m (projNorm E X)| ≤ Bm₀).trans (le_max_left _ _)
  have hm_min_ex : ∃ m_min > 0, ∀ r ∈ Icc (0 : ℝ) 1, m_min ≤ m r := by
    obtain ⟨r₁, hr₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      (hmSmooth.continuousOn.mono (Icc_subset_Icc_right (by linarith)))
    exact ⟨m r₁, hmPos r₁ ⟨hr₁.1, by linarith [hr₁.2]⟩, fun r hr => hmin hr⟩
  obtain ⟨m_min, hm_min_pos, hm_min⟩ := hm_min_ex
  have hm_int : IntegrableOn (fun X => m (projNorm E X)) K (sphereMeasure d) := by
    refine Integrable.mono' (integrable_const Bm) ?_ ?_
    · have hm := hcont_m.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
        simpa [Real.norm_eq_abs] using hBm X hX
  have hK_mass_pos : 0 < ∫ X in K, m (projNorm E X) ∂(sphereMeasure d) := by
    have hle : ∫ _X in K, m_min ∂(sphereMeasure d) ≤ ∫ X in K, m (projNorm E X) ∂(sphereMeasure d) := by
      refine setIntegral_mono_on (integrable_const m_min) hm_int hKmeas fun X hX => ?_
      have hX_S : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := (hKeq ▸ hX).2
      have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX_S
      exact hm_min _ ⟨norm_nonneg _, by simpa [hXn] using projNorm_le_norm_bbl E X⟩
    rw [setIntegral_const, smul_eq_mul] at hle
    linarith [mul_pos hvol hm_min_pos]
  -- Define centered smooth sequence `hk k z := gk k z - ck k`:
  let ck : ℕ → ℝ := fun k =>
    (∫ X in K, m (projNorm E X) * gk k X ∂(sphereMeasure d)) /
      (∫ X in K, m (projNorm E X) ∂(sphereMeasure d))
  have hck_bound : ∀ k, |ck k| ≤ (L_F : ℝ) / ((k : ℝ) + 4) := fun k => by
    dsimp only [ck]
    rw [abs_div, abs_of_pos hK_mass_pos, div_le_iff₀ hK_mass_pos]
    have hmf_int : IntegrableOn (fun X => m (projNorm E X) * f X) K (sphereMeasure d) := by
      refine Integrable.mono' (integrable_const (Bm * Mf)) ?_ ?_
      · have hm := (hcont_m.mul hL_f.continuousOn).aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
        exact hm.mono_measure Measure.restrict_le_self
      · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hBm X hX) (hMf X hX) (abs_nonneg _) (le_max_right _ _)
    have hmg_int : IntegrableOn (fun X => m (projNorm E X) * gk k X) K (sphereMeasure d) := by
      refine Integrable.mono' (integrable_const (Bm * (Mf + (L_F : ℝ)))) ?_ ?_
      · have hm := (hcont_m.mul (hgk_smooth k).continuous.continuousOn).aestronglyMeasurable
          (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
        exact hm.mono_measure Measure.restrict_le_self
      · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
          rw [Real.norm_eq_abs, abs_mul]
          have hgk_bd : |gk k X| ≤ Mf + (L_F : ℝ) := by
            have h1 := hgk_approx k X hX
            have h2 : (L_F : ℝ) / ((k : ℝ) + 4) ≤ (L_F : ℝ) :=
              div_le_self L_F.coe_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
            have h3 := hMf X hX
            linarith [abs_sub_abs_le_abs_sub (gk k X) (f X)]
          exact mul_le_mul (hBm X hX) hgk_bd (abs_nonneg _) (le_max_right _ _)
    have hsub_eq : (∫ X in K, m (projNorm E X) * gk k X ∂(sphereMeasure d)) =
        ∫ X in K, m (projNorm E X) * (gk k X - f X) ∂(sphereMeasure d) := by
      have hfn : (fun X => m (projNorm E X) * (gk k X - f X)) =
          fun X => m (projNorm E X) * gk k X - m (projNorm E X) * f X := by ext X; ring
      rw [hfn, integral_sub hmg_int hmf_int, hfMean, sub_zero]
    rw [hsub_eq]
    calc |∫ X in K, m (projNorm E X) * (gk k X - f X) ∂(sphereMeasure d)|
        ≤ ∫ X in K, |m (projNorm E X) * (gk k X - f X)| ∂(sphereMeasure d) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ X in K, ((L_F : ℝ) / ((k : ℝ) + 4)) * m (projNorm E X) ∂(sphereMeasure d) := by
          have hint_diff : IntegrableOn (fun X => m (projNorm E X) * (gk k X - f X)) K (sphereMeasure d) :=
            (hmg_int.sub hmf_int).congr_fun (fun X _ => by dsimp only [Pi.sub_apply]; ring) hKmeas
          refine integral_mono_ae hint_diff.abs (hm_int.const_mul _) ?_
          exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
            dsimp only
            have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
            have hm_p : 0 < m (projNorm E X) :=
              hmPos _ ⟨norm_nonneg _, (projNorm_le_norm_bbl E X).trans (by linarith)⟩
            rw [abs_mul, abs_of_pos hm_p, mul_comm]
            exact mul_le_mul_of_nonneg_right (hgk_approx k X hX) hm_p.le
      _ = (L_F : ℝ) / ((k : ℝ) + 4) * ∫ X in K, m (projNorm E X) ∂(sphereMeasure d) :=
          integral_const_mul _ _
  have hck_tend : Tendsto ck atTop (𝓝 0) := by
    have hbd_tend : Tendsto (fun k : ℕ => (L_F : ℝ) / ((k : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact squeeze_zero_norm (fun k => by simpa [Real.norm_eq_abs] using hck_bound k) hbd_tend
  let hk : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun k z => gk k z - ck k
  have hhk_approx : ∀ k, ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      |hk k X - f X| ≤ 2 * ((L_F : ℝ) / ((k : ℝ) + 4)) := fun k X hX => by
    have hrew : hk k X - f X = (gk k X - f X) - ck k := by dsimp only [hk]; ring
    rw [hrew]
    exact (abs_sub _ _).trans (by linarith [hgk_approx k X hX, hck_bound k])
  have hhk_bound : ∀ k, ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      |hk k X| ≤ Mf + 2 * (L_F : ℝ) := fun k X hX => by
    have h1 := hhk_approx k X hX
    have h2 : (L_F : ℝ) / ((k : ℝ) + 4) ≤ (L_F : ℝ) :=
      div_le_self L_F.coe_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h3 := hMf X hX
    linarith [abs_sub_abs_le_abs_sub (hk k X) (f X)]
  have hhk_tend : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      Tendsto (fun k => hk k X) atTop (𝓝 (f X)) := fun X hX => by
    have hbd_tend : Tendsto (fun k : ℕ => 2 * ((L_F : ℝ) / ((k : ℝ) + 4))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
          Tendsto (fun k : ℕ => (L_F : ℝ) / ((k : ℝ) + 4)) atTop (𝓝 0)).const_mul 2
    have hsub : Tendsto (fun k => hk k X - f X) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => by simpa [Real.norm_eq_abs] using hhk_approx k X hX) hbd_tend
    simpa using hsub.add_const (f X)
  -- Apply `proposition_2_1_bbl_trace_smooth` to `hk k` for every `k : ℕ`:
  have hstep : ∀ k : ℕ,
      (∫ X in K,
        (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (hk k X) ^ 2)
        ∂(sphereMeasure d)) +
      Real.cot a *
        (∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (hk k X) ^ 2 ∂(rimMeasure d o a)) ≤
      ∫ X in K, m (projNorm E X) * ‖sphericalGrad (gk k) X‖ ^ 2 ∂(sphereMeasure d) := by
    intro k
    have hhk_sm : ContDiff ℝ ∞ (hk k) := (hgk_smooth k).sub contDiff_const
    have hhk_mean : ∫ X in K, m (projNorm E X) * hk k X ∂(sphereMeasure d) = 0 := by
      have hmg_int : IntegrableOn (fun X => m (projNorm E X) * gk k X) K (sphereMeasure d) := by
        refine Integrable.mono' (integrable_const (Bm * (Mf + (L_F : ℝ)))) ?_ ?_
        · have hm := (hcont_m.mul (hgk_smooth k).continuous.continuousOn).aestronglyMeasurable
            (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
          rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
          exact hm.mono_measure Measure.restrict_le_self
        · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := hgk_approx k X hX
            have h2 : (L_F : ℝ) / ((k : ℝ) + 4) ≤ (L_F : ℝ) :=
              div_le_self L_F.coe_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
            have hgk_bd : |gk k X| ≤ Mf + (L_F : ℝ) := by
              linarith [abs_sub_abs_le_abs_sub (gk k X) (f X), hMf X hX]
            exact mul_le_mul (hBm X hX) hgk_bd (abs_nonneg _) (le_max_right _ _)
      have hfn : (fun X => m (projNorm E X) * hk k X) =
          fun X => m (projNorm E X) * gk k X - ck k * m (projNorm E X) := by ext X; dsimp only [hk]; ring
      rw [hfn, integral_sub hmg_int (hm_int.const_mul (ck k)), integral_const_mul]
      dsimp only [ck]
      rw [div_mul_cancel₀ _ hK_mass_pos.ne', sub_self]
    have htr := proposition_2_1_bbl_trace_smooth hBBL hd ha0 ha ho hK hKsub hvol E hε₀
      hmSmooth hmPos hgConv hgMono hhk_sm hhk_mean
    have hgrad_ae : ∀ᵐ X ∂((sphereMeasure d).restrict K),
        m (projNorm E X) * ‖sphericalGrad (hk k) X‖ ^ 2 =
        m (projNorm E X) * ‖sphericalGrad (gk k) X‖ ^ 2 :=
      (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
        rw [sphericalGrad_sub_const (ck k) hX]
    rwa [integral_congr_ae hgrad_ae] at htr
  -- Bound on `|(d * m(s) + s * deriv m s)|` on `unitSphere`:
  have hdm_bound : ∃ Bdm > 0, ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      |(d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)| ≤ Bdm := by
    have hderiv_cont : ContinuousOn (derivWithin m (Icc 0 (1 + ε₀))) (Icc 0 (1 + ε₀)) :=
      (hmSmooth.of_le (by simp)).continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl
    obtain ⟨Bd₀, hBd₀⟩ := exists_norm_bound_on_compact isCompact_Icc hderiv_cont
    let Bd := max Bd₀ 0
    refine ⟨(d : ℝ) * Bm + Bd + 1, by positivity, fun X hX => ?_⟩
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    have hs_le1 : projNorm E X ≤ 1 := by simpa [hXn] using projNorm_le_norm_bbl E X
    have hs_nn : 0 ≤ projNorm E X := norm_nonneg _
    have hdm_le : |projNorm E X * deriv m (projNorm E X)| ≤ Bd := by
      by_cases hs0 : projNorm E X = 0
      · rw [hs0, zero_mul, abs_zero]; exact le_max_right _ _
      · have hs_pos : 0 < projNorm E X := lt_of_le_of_ne hs_nn (Ne.symm hs0)
        have hdw : deriv m (projNorm E X) = derivWithin m (Icc 0 (1 + ε₀)) (projNorm E X) :=
          (derivWithin_of_mem_nhds (Icc_mem_nhds hs_pos (by linarith))).symm
        rw [hdw, abs_mul, abs_of_pos hs_pos]
        have h1 : |derivWithin m (Icc 0 (1 + ε₀)) (projNorm E X)| ≤ Bd :=
          (by simpa [Real.norm_eq_abs] using hBd₀ _ ⟨hs_nn, by linarith⟩ :
            |derivWithin m (Icc 0 (1 + ε₀)) (projNorm E X)| ≤ Bd₀).trans (le_max_left _ _)
        calc projNorm E X * |derivWithin m (Icc 0 (1 + ε₀)) (projNorm E X)|
            ≤ 1 * Bd := mul_le_mul hs_le1 h1 (abs_nonneg _) zero_le_one
          _ = Bd := one_mul _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    linarith [mul_le_mul_of_nonneg_left (hBm X hX) (Nat.cast_nonneg (α := ℝ) d)]
  obtain ⟨Bdm, hBdm_pos, hBdm⟩ := hdm_bound
  -- Pass `k → ∞` via Dominated Convergence on all 3 integrals:
  have hlhs_vol : Tendsto (fun k : ℕ =>
      ∫ X in K,
        (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (hk k X) ^ 2)
        ∂(sphereMeasure d))
      atTop
      (𝓝 (∫ X in K,
        (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2)
        ∂(sphereMeasure d))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Bdm * (Mf + 2 * (L_F : ℝ)) ^ 2) ?_
      (integrable_const _) ?_ ?_
    · intro k
      have h1 : AEStronglyMeasurable (fun X => (d : ℝ) * m (projNorm E X)) ((sphereMeasure d).restrict K) := by
        have hdm_c : ContinuousOn (fun X => (d : ℝ) * m (projNorm E X))
            (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
          continuousOn_const.mul hcont_m
        have hm := hdm_c.aestronglyMeasurable
          (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
        exact hm.mono_measure Measure.restrict_le_self
      have h2 : AEStronglyMeasurable (fun X => projNorm E X * deriv m (projNorm E X))
          ((sphereMeasure d).restrict K) :=
        ((continuous_projNorm E).measurable.mul ((measurable_deriv m).comp (continuous_projNorm E).measurable)).aestronglyMeasurable
      have hhk_c : Continuous (fun X => (hk k X) ^ 2) :=
        ((hgk_smooth k).sub contDiff_const).continuous.pow 2
      exact (h1.add h2).mul hhk_c.aestronglyMeasurable
    · intro k
      exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (hBdm X hX)
          (pow_le_pow_left₀ (abs_nonneg _) (hhk_bound k X hX) 2) (by positivity) hBdm_pos.le
    · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX =>
        ((hhk_tend X hX).pow 2).const_mul _
  have hlhs_rim : Tendsto (fun k : ℕ =>
      ∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (hk k X) ^ 2 ∂(rimMeasure d o a))
      atTop
      (𝓝 (∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (f X) ^ 2 ∂(rimMeasure d o a))) := by
    have hsupp_rim : ∀ᵐ X ∂(rimMeasure d o a), X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) :=
      (ae_mem_rim_rimMeasure_bbl ho a).mono fun _ h => h.1
    refine tendsto_integral_of_dominated_convergence (fun _ => Bm * (Mf + 2 * (L_F : ℝ)) ^ 2) ?_
      (integrable_const _) ?_ ?_
    · intro k
      have hhk_c : Continuous (fun X => (hk k X) ^ 2) :=
        ((hgk_smooth k).sub contDiff_const).continuous.pow 2
      have htot : ContinuousOn (fun X => m (projNorm E X) * (hk k X) ^ 2)
          (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
        hcont_m.mul hhk_c.continuousOn
      have hm := htot.aestronglyMeasurable (μ := rimMeasure d o a) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem hsupp_rim] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · intro k
      exact (ae_restrict_of_ae hsupp_rim).mono fun X hX => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (hBm X hX)
          (pow_le_pow_left₀ (abs_nonneg _) (hhk_bound k X hX) 2) (by positivity) (le_max_right _ _)
    · exact (ae_restrict_of_ae hsupp_rim).mono fun X hX =>
        ((hhk_tend X hX).pow 2).const_mul _
  have hrhs_vol : Tendsto (fun k : ℕ =>
      ∫ X in K, m (projNorm E X) * ‖sphericalGrad (gk k) X‖ ^ 2 ∂(sphereMeasure d))
      atTop
      (𝓝 (∫ X in K, m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2 ∂(sphereMeasure d))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Bm * (r₀ * (L_F : ℝ)) ^ 2) ?_
      (integrable_const _) ?_ ?_
    · intro k
      have hm_m : AEStronglyMeasurable (fun X => m (projNorm E X)) ((sphereMeasure d).restrict K) := by
        have hm := hcont_m.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
        exact hm.mono_measure Measure.restrict_le_self
      have hgrad_m : Measurable (fun X => ‖sphericalGrad (gk k) X‖ ^ 2) := by
        have h1 : Measurable (sphericalGrad (gk k)) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.continuous.measurable.comp
            (measurable_fderiv ℝ (radialZeroExt (gk k)))
        exact (h1.norm).pow_const 2
      exact hm_m.mul hgrad_m.aestronglyMeasurable
    · intro k
      exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖sphericalGrad (gk k) X‖)]
        exact mul_le_mul (hBm X hX)
          (pow_le_pow_left₀ (norm_nonneg _) (hgk_grad_bound k X hX) 2) (sq_nonneg _) (le_max_right _ _)
    · exact (ae_restrict_of_ae hgk_grad_tend).mono fun X hX =>
        ((hX.norm).pow 2).const_mul _
  exact le_of_tendsto_of_tendsto (hlhs_vol.add (hlhs_rim.const_mul (Real.cot a))) hrhs_vol
    (Eventually.of_forall hstep)

end BezdekCap
