/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.BBLTraceSetup
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace BezdekCap

open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace ContDiff

/-! ## Section 1: Polar Coordinate Bochner Integral Helpers -/

/-- Orthogonal complement of `span ℝ {o}`. -/
abbrev orthoSubspace {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ

/-- Polar parameterization `X(ξ, ρ) = cos ρ • o + sin ρ • ξ` on `S^d`. -/
def polarPt {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))

lemma polarPt_eq_rimMap {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) (a : ℝ) :
    polarPt o ξ a = rimMap o a ξ := rfl

lemma polarPt_mem_unitSphere {d : ℕ} {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) (ρ : ℝ) :
    polarPt o ξ ρ ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
  have ho_n : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hξ_n : ‖(ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ξ.2
  have hξ_orth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), o⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
  simp only [unitSphere, mem_sphere_zero_iff_norm, polarPt]
  have hsq : ‖Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, ho_n, hξ_n, mul_one, mul_one,
      inner_smul_left, inner_smul_right, real_inner_comm, hξ_orth]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))]

lemma inner_polarPt_o {d : ℕ} {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) (ρ : ℝ) :
    ⟪polarPt o ξ ρ, o⟫_ℝ = Real.cos ρ := by
  have ho_n : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hξ_orth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), o⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
  simp only [polarPt, inner_add_left, inner_smul_left, hξ_orth, real_inner_self_eq_norm_sq,
    ho_n, RCLike.conj_to_real]
  ring

lemma continuous_polarPt {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) :
    Continuous (fun p : Metric.sphere (0 : orthoSubspace o) 1 × ℝ => polarPt o p.1 p.2) := by
  unfold polarPt
  exact ((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
    ((Real.continuous_sin.comp continuous_snd).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))

lemma hasDerivAt_polarPt {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) (ρ : ℝ) :
    HasDerivAt (polarPt o ξ)
      (-Real.sin ρ • o + Real.cos ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ρ := by
  have h1 := (Real.hasDerivAt_cos ρ).smul_const o
  have h2 := (Real.hasDerivAt_sin ρ).smul_const (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))
  exact h1.fun_add h2

lemma norm_deriv_polarPt {d : ℕ} {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) (ρ : ℝ) :
    ‖-Real.sin ρ • o + Real.cos ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by
  have ho_n : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hξ_n : ‖(ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ξ.2
  have hξ_orth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), o⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
  have hsq : ‖-Real.sin ρ • o + Real.cos ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, ho_n, hξ_n, mul_one, mul_one,
      inner_smul_left, inner_smul_right, real_inner_comm, hξ_orth]
    simp [Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (-Real.sin ρ • o + Real.cos ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))]

/-- Helper: indicator of a function continuous on a closed set is Borel measurable. -/
lemma measurable_indicator_of_continuousOn_isClosed {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
    {s : Set α} (hs : IsClosed s) {f : α → β} (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  classical
  refine measurable_of_isClosed fun t ht => ?_
  have hpre : (s.indicator f) ⁻¹' t = (if (0 : β) ∈ t then sᶜ else ∅) ∪ (s ∩ f ⁻¹' t) := by
    ext x
    by_cases hx : x ∈ s
    · simp only [mem_preimage, indicator_of_mem hx, mem_union, mem_inter_iff, hx, true_and]
      split_ifs <;> simp [hx]
    · simp only [mem_preimage, indicator_of_notMem hx, mem_union, mem_inter_iff, hx, false_and, or_false]
      split_ifs with h0 <;> simp [hx, h0]
  rw [hpre]
  refine MeasurableSet.union ?_ (hf.preimage_isClosed_of_isClosed hs ht).measurableSet
  split_ifs
  · exact hs.measurableSet.compl
  · exact MeasurableSet.empty

lemma isClosed_sphericalCap_bbl {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ) :
    IsClosed (sphericalCap o a) := by
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin (d + 1)) | Real.cos a ≤ ⟪x, o⟫_ℝ} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  exact Metric.isClosed_sphere.inter h2

/-- Support of `sphereMeasure d` on `unitSphere`. -/
lemma ae_mem_unitSphere_sphereMeasure_bbl (d : ℕ) :
    ∀ᵐ X ∂(sphereMeasure d), X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
  unfold sphereMeasure
  rw [ae_iff]
  change (Measure.map Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)ᶜ = 0
  rw [Measure.map_apply (measurableEmbedding_unitSphere_val d).measurable
    Metric.isClosed_sphere.measurableSet.compl]
  have hpre : (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → _) ⁻¹'
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)ᶜ = ∅ := by
    ext x; simp
  rw [hpre, measure_empty]

/-- Support of `rimMeasure d o a` on `sphericalCapRim o a`. -/
lemma ae_mem_rim_rimMeasure_bbl {d : ℕ} {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (a : ℝ) :
    ∀ᵐ X ∂(rimMeasure d o a), X ∈ sphericalCapRim o a := by
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin (d + 1)) | ⟪x, o⟫_ℝ = Real.cos a} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hmeas : MeasurableSet (sphericalCapRim o a) :=
    Metric.isClosed_sphere.measurableSet.inter h2.measurableSet
  unfold rimMeasure
  rw [ae_iff, Measure.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (Real.sin a ^ (d - 1)) *
      (Measure.map (rimMap o a) (subspaceVolume (orthoSubspace o)).toSphere)
        (sphericalCapRim o a)ᶜ = 0
  rw [Measure.map_apply (rimMap_measurable o a) hmeas.compl]
  have hpre : rimMap o a ⁻¹' (sphericalCapRim o a)ᶜ = ∅ := by
    ext ξ
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not,
      sphericalCapRim]
    exact ⟨polarPt_mem_unitSphere ho ξ a, inner_polarPt_o ho ξ a⟩
  rw [hpre, measure_empty, mul_zero]

/-- Polar Bochner integral formula on `sphericalCap o a` for nonnegative continuous functions on `S^d`. -/
lemma integral_sphereMeasure_cap_polar_nonneg {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hφ_cont : ContinuousOn φ (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))))
    (hφ_nn : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), 0 ≤ φ X) :
    ∫ X in sphericalCap o a, φ X ∂(sphereMeasure d) =
      ∫ ξ, (∫ ρ in (0 : ℝ)..a, φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1))
        ∂(subspaceVolume (orthoSubspace o)).toSphere := by
  let μ := (subspaceVolume (orthoSubspace o)).toSphere
  have : (subspaceVolume (orthoSubspace o)).IsAddHaarMeasure :=
    subspaceVolume_isAddHaarMeasure (orthoSubspace o)
  have hcap_closed : IsClosed (sphericalCap o a) := isClosed_sphericalCap_bbl o a
  have hcap_meas : MeasurableSet (sphericalCap o a) := hcap_closed.measurableSet
  have hφ_int : IntegrableOn φ (sphericalCap o a) (sphereMeasure d) := by
    obtain ⟨M, hM⟩ := exists_norm_bound_on_compact (isCompact_sphere 0 1) hφ_cont
    refine Integrable.mono' (integrable_const M) ?_ ?_
    · have hm := hφ_cont.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => hM X hX
  have hLHS : ∫ X in sphericalCap o a, φ X ∂(sphereMeasure d) =
      (∫⁻ X, (sphericalCap o a).indicator (fun X => ENNReal.ofReal (φ X)) X ∂(sphereMeasure d)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => hφ_nn X hX)
      hφ_int.aestronglyMeasurable, ← lintegral_indicator hcap_meas]
  have hg_meas : Measurable ((sphericalCap o a).indicator (fun X => ENNReal.ofReal (φ X))) :=
    measurable_indicator_of_continuousOn_isClosed hcap_closed
      (ENNReal.continuous_ofReal.comp_continuousOn (hφ_cont.mono fun _ h => h.1))
  have hpol := lintegral_sphereMeasure_polar hd o ho hg_meas
  have hinner : ∀ ξ : Metric.sphere (0 : orthoSubspace o) 1,
      ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin ρ ^ (d - 1)) *
          (sphericalCap o a).indicator (fun X => ENNReal.ofReal (φ X)) (polarPt o ξ ρ) ∂volume =
      ENNReal.ofReal (∫ ρ in (0 : ℝ)..a, φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1)) := by
    intro ξ
    have hcont_ρ : Continuous (fun ρ => φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1)) := by
      have h1 : Continuous (fun ρ => φ (polarPt o ξ ρ)) :=
        hφ_cont.comp_continuous ((continuous_polarPt o).comp (continuous_const.prodMk continuous_id))
          (fun ρ => polarPt_mem_unitSphere ho ξ ρ)
      exact h1.mul (Real.continuous_sin.pow (d - 1))
    have hnn_ρ : ∀ ρ ∈ Ioo (0 : ℝ) a, 0 ≤ φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1) := fun ρ hρ =>
      mul_nonneg (hφ_nn _ (polarPt_mem_unitSphere ho ξ ρ))
        (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi hρ.1 (hρ.2.trans ha)).le _)
    have heq_ae : ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
        ENNReal.ofReal (Real.sin ρ ^ (d - 1)) *
          (sphericalCap o a).indicator (fun X => ENNReal.ofReal (φ X)) (polarPt o ξ ρ) =
        (Ioo (0 : ℝ) a).indicator
          (fun ρ => ENNReal.ofReal (φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1))) ρ := by
      have hne_a : ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), ρ ≠ a :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_a] with ρ hρ hρa
      have hmem_iff : polarPt o ξ ρ ∈ sphericalCap o a ↔ ρ ≤ a := by
        simp only [sphericalCap, mem_ofPred_eq, polarPt_mem_unitSphere ho ξ ρ, true_and,
          inner_polarPt_o ho ξ ρ]
        exact ⟨fun h => (Real.strictAntiOn_cos.le_iff_ge ⟨ha0.le, ha.le⟩ ⟨hρ.1.le, hρ.2.le⟩).mp h,
          fun h => Real.strictAntiOn_cos.antitoneOn ⟨hρ.1.le, hρ.2.le⟩ ⟨ha0.le, ha.le⟩ h⟩
      by_cases hlt : ρ < a
      · have h1 : polarPt o ξ ρ ∈ sphericalCap o a := hmem_iff.mpr hlt.le
        have h2 : ρ ∈ Ioo (0 : ℝ) a := ⟨hρ.1, hlt⟩
        simp only [indicator_of_mem h1, indicator_of_mem h2]
        rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi hρ.1 hρ.2).le _), mul_comm]
      · have hgt : a < ρ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hρa)
        have h1 : polarPt o ξ ρ ∉ sphericalCap o a := fun hm => not_le.mpr hgt (hmem_iff.mp hm)
        have h2 : ρ ∉ Ioo (0 : ℝ) a := fun hm => not_lt.mpr hgt.le hm.2
        simp only [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero]
    rw [lintegral_congr_ae heq_ae, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right ha.le)]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_ρ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn_ρ))]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha0.le]
  rw [hLHS, hpol]
  have hinner' : ∀ ξ : Metric.sphere (0 : orthoSubspace o) 1,
      ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin ρ ^ (d - 1)) *
          (sphericalCap o a).indicator (fun X => ENNReal.ofReal (φ X))
            (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ∂volume =
      ENNReal.ofReal (∫ ρ in (0 : ℝ)..a, φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1)) :=
    fun ξ => hinner ξ
  simp_rw [hinner']
  have houter_cont : Continuous (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
      ∫ ρ in (0 : ℝ)..a, φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1)) := by
    have hcomp : Continuous (Function.uncurry
        (fun (ξ : Metric.sphere (0 : orthoSubspace o) 1) (ρ : ℝ) =>
          φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1))) :=
      (hφ_cont.comp_continuous (continuous_polarPt o) (fun p => polarPt_mem_unitSphere ho p.1 p.2)).mul
        ((Real.continuous_sin.comp continuous_snd).pow (d - 1))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcomp 0 a
  have houter_nn : ∀ ξ : Metric.sphere (0 : orthoSubspace o) 1,
      0 ≤ ∫ ρ in (0 : ℝ)..a, φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1) := fun ξ =>
    intervalIntegral.integral_nonneg ha0.le fun ρ hρ =>
      mul_nonneg (hφ_nn _ (polarPt_mem_unitSphere ho ξ ρ))
        (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hρ.1, hρ.2.trans ha.le⟩) _)
  have houter_int : Integrable (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
      ∫ ρ in (0 : ℝ)..a, φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1)) μ := by
    obtain ⟨M, hM⟩ := exists_norm_bound_on_compact isCompact_univ houter_cont.continuousOn
    exact Integrable.mono' (integrable_const M) houter_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ => hM ξ (mem_univ ξ))
  rw [← ofReal_integral_eq_lintegral_ofReal houter_int (Eventually.of_forall houter_nn),
    ENNReal.toReal_ofReal (integral_nonneg houter_nn)]

/-- Polar Bochner integral formula on `sphericalCap o a` for any continuous function on `S^d`. -/
lemma integral_sphereMeasure_cap_polar {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hφ_cont : ContinuousOn φ (unitSphere (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∫ X in sphericalCap o a, φ X ∂(sphereMeasure d) =
      ∫ ξ, (∫ ρ in (0 : ℝ)..a, φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1))
        ∂(subspaceVolume (orthoSubspace o)).toSphere := by
  let μ := (subspaceVolume (orthoSubspace o)).toSphere
  have : (subspaceVolume (orthoSubspace o)).IsAddHaarMeasure :=
    subspaceVolume_isAddHaarMeasure (orthoSubspace o)
  obtain ⟨M, hM⟩ := exists_norm_bound_on_compact (isCompact_sphere 0 1) hφ_cont
  let C := max M 0
  have hφC_cont : ContinuousOn (fun X => φ X + C) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun X hX => (hφ_cont X hX).add continuousWithinAt_const
  have hφC_nn : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), 0 ≤ φ X + C := fun X hX => by
    have h1 := abs_le.mp (by simpa [Real.norm_eq_abs] using hM X hX)
    linarith [le_max_left M 0]
  have h1 := integral_sphereMeasure_cap_polar_nonneg hd ha0 ha ho hφC_cont hφC_nn
  have h2 := integral_sphereMeasure_cap_polar_nonneg hd ha0 ha ho
    (φ := fun _ => C) continuousOn_const (fun _ _ => le_max_right M 0)
  have hφ_int : IntegrableOn φ (sphericalCap o a) (sphereMeasure d) := by
    refine Integrable.mono' (integrable_const M) ?_ ?_
    · have hm := hφ_cont.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => hM X hX
  have hC_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => C) (sphericalCap o a) (sphereMeasure d) :=
    integrable_const C
  have hLHS_add : ∫ X in sphericalCap o a, (φ X + C) ∂(sphereMeasure d) =
      (∫ X in sphericalCap o a, φ X ∂(sphereMeasure d)) +
        (∫ X in sphericalCap o a, C ∂(sphereMeasure d)) :=
    integral_add hφ_int hC_int
  have hRHS_add :
      ∫ ξ, (∫ ρ in (0 : ℝ)..a, (φ (polarPt o ξ ρ) + C) * Real.sin ρ ^ (d - 1)) ∂μ =
      (∫ ξ, (∫ ρ in (0 : ℝ)..a, φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1)) ∂μ) +
        (∫ ξ, (∫ ρ in (0 : ℝ)..a, C * Real.sin ρ ^ (d - 1)) ∂μ) := by
    have hinner : ∀ ξ : Metric.sphere (0 : orthoSubspace o) 1,
        (∫ ρ in (0 : ℝ)..a, (φ (polarPt o ξ ρ) + C) * Real.sin ρ ^ (d - 1)) =
        (∫ ρ in (0 : ℝ)..a, φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1)) +
          (∫ ρ in (0 : ℝ)..a, C * Real.sin ρ ^ (d - 1)) := fun ξ => by
      have ha_int : IntervalIntegrable (fun ρ => φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1)) volume 0 a :=
        ((hφ_cont.comp_continuous ((continuous_polarPt o).comp (continuous_const.prodMk continuous_id))
          (fun ρ => polarPt_mem_unitSphere ho ξ ρ)).mul (Real.continuous_sin.pow (d - 1))).intervalIntegrable 0 a
      have hb_int : IntervalIntegrable (fun ρ => C * Real.sin ρ ^ (d - 1)) volume 0 a :=
        (continuous_const.mul (Real.continuous_sin.pow (d - 1))).intervalIntegrable 0 a
      have hfn : (fun ρ => (φ (polarPt o ξ ρ) + C) * Real.sin ρ ^ (d - 1)) =
          (fun ρ => φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1) + C * Real.sin ρ ^ (d - 1)) := by
        ext ρ; ring
      rw [hfn, intervalIntegral.integral_add ha_int hb_int]
    simp_rw [hinner]
    have hint1 : Integrable (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
        ∫ ρ in (0 : ℝ)..a, φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1)) μ := by
      have hcomp : Continuous (Function.uncurry
          (fun (ξ : Metric.sphere (0 : orthoSubspace o) 1) (ρ : ℝ) =>
            φ (polarPt o ξ ρ) * Real.sin ρ ^ (d - 1))) :=
        (hφ_cont.comp_continuous (continuous_polarPt o) (fun p => polarPt_mem_unitSphere ho p.1 p.2)).mul
          ((Real.continuous_sin.comp continuous_snd).pow (d - 1))
      have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcomp 0 a
      obtain ⟨B, hB⟩ := exists_norm_bound_on_compact isCompact_univ hc.continuousOn
      exact Integrable.mono' (integrable_const B) hc.aestronglyMeasurable
        (Eventually.of_forall fun ξ => hB ξ (mem_univ ξ))
    have hint2 : Integrable (fun _ : Metric.sphere (0 : orthoSubspace o) 1 =>
        ∫ ρ in (0 : ℝ)..a, C * Real.sin ρ ^ (d - 1)) μ := integrable_const _
    exact integral_add hint1 hint2
  linarith

/-- Pushforward formula for `rimMeasure d o a` on continuous functions on `S^d`. -/
lemma integral_rimMeasure_eq {d : ℕ} {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hφ_cont : ContinuousOn φ (unitSphere (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∫ X in sphericalCapRim o a, φ X ∂(rimMeasure d o a) =
      Real.sin a ^ (d - 1) *
        ∫ ξ, φ (rimMap o a ξ) ∂(subspaceVolume (orthoSubspace o)).toSphere := by
  have hsin_nn : 0 ≤ Real.sin a ^ (d - 1) := pow_nonneg (Real.sin_pos_of_pos_of_lt_pi ha0 ha).le _
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_rim_rimMeasure_bbl ho a)]
  unfold rimMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal hsin_nn, smul_eq_mul]
  congr 1
  have hmeas_φ : AEStronglyMeasurable φ
      (Measure.map (rimMap o a) (subspaceVolume (orthoSubspace o)).toSphere) := by
    have hsupp : ∀ᵐ X ∂(Measure.map (rimMap o a) (subspaceVolume (orthoSubspace o)).toSphere),
        X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [ae_iff]
      change (Measure.map (rimMap o a) (subspaceVolume (orthoSubspace o)).toSphere)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)ᶜ = 0
      rw [Measure.map_apply (rimMap_measurable o a) Metric.isClosed_sphere.measurableSet.compl]
      have hpre : rimMap o a ⁻¹' (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)ᶜ = ∅ := by
        ext ξ; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
        exact polarPt_mem_unitSphere ho ξ a
      rw [hpre, measure_empty]
    have hm := hφ_cont.aestronglyMeasurable
      (μ := Measure.map (rimMap o a) (subspaceVolume (orthoSubspace o)).toSphere)
      Metric.isClosed_sphere.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hsupp] at hm
  exact integral_map (rimMap_measurable o a).aemeasurable hmeas_φ

/-! ## Section 2: Rim Root `ρ(ξ, t)` — Existence, Uniqueness, Lipschitz Bound, and Derivative at `0` -/

/-- Bundles the small parameter `δ > 0` and uniform control for `radialRoot` and `bblPhi`. -/
structure PolarBBLData {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (a ε : ℝ) (h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (η : ℝ) where
  δ : ℝ
  hδ_pos : 0 < δ
  hconv : ConvexOn ℝ (omegaEps o a ε ×ˢ Icc (-δ) δ) (fun p => bblPhi h η p.1 p.2)
  hdisc : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ∀ t ∈ Icc (-δ) δ,
    t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η) ≤ 1 / 4
  hrpos : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ∀ t ∈ Icc (-δ) δ,
    ∀ r : ℝ, Real.cos a ≤ r → Real.cos a / 2 ≤ r + t * h X
  hr_lo : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ∀ t ∈ Icc (-δ) δ,
    (1 + Real.cos a) / 2 < radialRoot h η X t
  hr_hi : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ∀ t ∈ Icc (-δ) δ,
    radialRoot h η X t < 1 + ε / 2
  hr_mid : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ∀ t ∈ Icc (-δ) δ,
    Real.cos a < radialRoot h η X t * Real.cos (a / 2)
  c_slope : ℝ
  hc_slope_pos : 0 < c_slope
  hderiv_neg : ∀ (ξ : Metric.sphere (0 : orthoSubspace o) 1) (t : ℝ), t ∈ Icc (-δ) δ →
    ∀ ρ ∈ Icc (a / 2) (Real.pi / 2),
      ∃ dval : ℝ,
        HasDerivAt (fun s => radialRoot h η (polarPt o ξ s) t * Real.cos s) dval ρ ∧
        dval ≤ -c_slope

/-- Construct `PolarBBLData` for any smooth `h` and `η > 0`. -/
lemma exists_polarBBLData {d : ℕ}
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {ε : ℝ} (hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h)
    {η : ℝ} (hη : 0 < η) :
    Nonempty (PolarBBLData o a ε h η) := by
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hcos_lt1 : Real.cos a < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ha0.le, by linarith⟩ ha0
    simpa [Real.cos_zero] using this
  have hcos_half_pos : 0 < Real.cos (a / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_lt_half : Real.cos a < Real.cos (a / 2) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨ha0.le, by linarith⟩ (by linarith)
  have hsin_half_pos : 0 < Real.sin (a / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨δ₀, hδ₀_pos, hconv₀⟩ := exists_delta_bblPhi_convex ha0 ha ho hε hh hη
  have hS_comp : IsCompact (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := isCompact_sphere 0 1
  have hS_sub : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ ({0}ᶜ : Set _) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hrad_smooth : ContDiffOn ℝ ∞ (radialZeroExt h) ({0}ᶜ) := contDiffOn_radialZeroExt hh
  have hgrad_smooth : ContDiffOn ℝ ∞ (sphericalGrad h) ({0}ᶜ) := by
    have hfd := hrad_smooth.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact hdual.comp_contDiffOn hfd
  have hgsq_smooth : ContDiffOn ℝ ∞ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) ({0}ᶜ) := by
    have heq : (fun z => ‖sphericalGrad h z‖ ^ 2 + η) =
        (fun z => ⟪sphericalGrad h z, sphericalGrad h z⟫_ℝ + η) := by
      ext z; rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact (hgrad_smooth.inner ℝ hgrad_smooth).add contDiffOn_const
  have hgsq_f1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η)) ({0}ᶜ) :=
    hgsq_smooth.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
  have hh_f1 : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (m := ∞) (by simp)
  obtain ⟨Mh₀, hMh₀⟩ := exists_norm_bound_on_compact hS_comp hh.continuous.continuousOn
  obtain ⟨Mdh₀, hMdh₀⟩ := exists_norm_bound_on_compact hS_comp hh_f1.continuous.continuousOn
  obtain ⟨Mg₀, hMg₀⟩ := exists_norm_bound_on_compact hS_comp (hgsq_smooth.continuousOn.mono hS_sub)
  obtain ⟨Mdg₀, hMdg₀⟩ := exists_norm_bound_on_compact hS_comp (hgsq_f1.continuousOn.mono hS_sub)
  let M := max (max (max (max Mh₀ Mdh₀) Mg₀) Mdg₀) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMh : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), |h X| ≤ M := fun X hX =>
    (by simpa [Real.norm_eq_abs] using hMh₀ X hX : |h X| ≤ Mh₀).trans
      (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _))
  have hMdh : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ‖fderiv ℝ h X‖ ≤ M := fun X hX =>
    (hMdh₀ X hX).trans
      (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _))
  have hMg : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ‖sphericalGrad h X‖ ^ 2 + η ≤ M := fun X hX => by
    have h1 := hMg₀ X hX
    rw [Real.norm_of_nonneg (by positivity)] at h1
    exact h1.trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  have hMdg : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      ‖fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X‖ ≤ M := fun X hX =>
    (hMdg₀ X hX).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  let gap := min (min ((1 - Real.cos a) / 4) (ε / 4))
    (min ((Real.cos (a / 2) - Real.cos a) / (2 * Real.cos (a / 2)))
      (((1 + Real.cos a) / 4) * Real.sin (a / 2)))
  have hgap_pos : 0 < gap := by
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min (div_pos (by linarith) (by linarith)) ?_)
    have : 0 < (1 + Real.cos a) / 4 := by linarith
    exact mul_pos this hsin_half_pos
  let δ := min (min δ₀ 1) (min (Real.cos a / (2 * M)) (min (1 / (4 * M)) (gap / (4 * M))))
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min hδ₀_pos zero_lt_one)
      (lt_min (div_pos hcos (by positivity)) (lt_min (div_pos zero_lt_one (by positivity))
        (div_pos hgap_pos (by positivity))))
  have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_cos : δ * M ≤ Real.cos a / 2 := by
    have h1 : δ ≤ Real.cos a / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ * (2 * M) ≤ Real.cos a := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hδ_quart : δ * M ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * M) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : δ * (4 * M) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hδ_gap : δ * (4 * M) ≤ gap := by
    have h1 : δ ≤ gap / (4 * M) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ (by positivity)).mp h1
  have hdisc_all : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ∀ t ∈ Icc (-δ) δ,
      t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η) ≤ 1 / 4 := fun X hX t ht => by
    have ht_abs : |t| ≤ δ := abs_le.mpr ht
    have htsq : t ^ 2 ≤ δ := by
      rw [← sq_abs t]
      calc |t| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
        _ ≤ δ * 1 := by nlinarith
        _ = δ := mul_one δ
    calc t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η)
        ≤ δ * M := mul_le_mul htsq (hMg X hX) (by positivity) hδ_pos.le
      _ ≤ 1 / 4 := hδ_quart
  have hr_close : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ∀ t ∈ Icc (-δ) δ,
      |radialRoot h η X t - 1| ≤ gap / 2 := fun X hX t ht => by
    have ht_abs : |t| ≤ δ := abs_le.mpr ht
    have hd := hdisc_all X hX t ht
    set A := t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η)
    have hA_nn : 0 ≤ A := by positivity
    have h1mA : 0 ≤ 1 - A := by linarith
    have hrt_le1 : Real.sqrt (1 - A) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hrt_ge : 1 - A ≤ Real.sqrt (1 - A) := by
      have hle : (1 - A) ^ 2 ≤ 1 - A := by nlinarith
      calc 1 - A = Real.sqrt ((1 - A) ^ 2) := (Real.sqrt_sq h1mA).symm
        _ ≤ Real.sqrt (1 - A) := Real.sqrt_le_sqrt hle
    have hA_le : A ≤ δ * M := by
      have htsq : t ^ 2 ≤ δ := by
        rw [← sq_abs t]; calc |t| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
          _ ≤ δ := by nlinarith
      exact mul_le_mul htsq (hMg X hX) (by positivity) hδ_pos.le
    have hth : |-t * h X| ≤ δ * M := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul ht_abs (hMh X hX) (abs_nonneg _) hδ_pos.le
    have hsq_diff : |Real.sqrt (1 - A) - 1| ≤ δ * M := by
      rw [abs_le]; constructor <;> linarith
    unfold radialRoot
    have hrew : -t * h X + Real.sqrt (1 - A) - 1 = (-t * h X) + (Real.sqrt (1 - A) - 1) := by ring
    rw [hrew]
    calc |(-t * h X) + (Real.sqrt (1 - A) - 1)|
        ≤ |-t * h X| + |Real.sqrt (1 - A) - 1| := abs_add_le _ _
      _ ≤ δ * M + δ * M := add_le_add hth hsq_diff
      _ ≤ gap / 2 := by linarith
  refine ⟨⟨δ, hδ_pos, hconv₀.subset (prod_mono Subset.rfl (Icc_subset_Icc (by linarith) hδ_le_δ₀))
    ((omegaEps_convex o a ε).prod (convex_Icc (-δ) δ)), hdisc_all, ?_, ?_, ?_, ?_,
    ((1 + Real.cos a) / 4) * Real.sin (a / 2), by positivity, ?_⟩⟩
  · intro X hX t ht r hr
    have hth : |t * h X| ≤ Real.cos a / 2 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr ht) (hMh X hX) (abs_nonneg _) hδ_pos.le).trans hδ_cos
    linarith [(abs_le.mp hth).1]
  · intro X hX t ht
    have hc := (abs_le.mp (hr_close X hX t ht)).1
    have hgap1 : gap ≤ (1 - Real.cos a) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  · intro X hX t ht
    have hc := (abs_le.mp (hr_close X hX t ht)).2
    have hgap2 : gap ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  · intro X hX t ht
    have hc := (abs_le.mp (hr_close X hX t ht)).1
    have hgap3 : gap ≤ (Real.cos (a / 2) - Real.cos a) / (2 * Real.cos (a / 2)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hgap3' : gap * (2 * Real.cos (a / 2)) ≤ Real.cos (a / 2) - Real.cos a :=
      (le_div_iff₀ (by positivity)).mp hgap3
    nlinarith
  · intro ξ t ht ρ hρ
    set X := polarPt o ξ ρ
    set X' := -Real.sin ρ • o + Real.cos ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))
    have hX_mem : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := polarPt_mem_unitSphere ho ξ ρ
    have hX'_n : ‖X'‖ = 1 := norm_deriv_polarPt ho ξ ρ
    have hX_d : HasDerivAt (polarPt o ξ) X' ρ := hasDerivAt_polarPt o ξ ρ
    have hh_d : HasDerivAt (fun s => h (polarPt o ξ s)) (fderiv ℝ h X X') ρ := by
      simpa [Function.comp_def] using (hh.differentiable (by simp) X).hasFDerivAt.comp_hasDerivAt ρ hX_d
    have hgsq_d : HasDerivAt (fun s => ‖sphericalGrad h (polarPt o ξ s)‖ ^ 2 + η)
        (fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X') ρ := by
      have hd := (hgsq_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (hS_sub hX_mem))).differentiableAt (by simp)
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt ρ hX_d
    set A := t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η)
    have hA_le : A ≤ 1 / 4 := hdisc_all X hX_mem t ht
    have h1mA_pos : 0 < 1 - A := by linarith
    have hrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - A) := by
      have : (1 / 2 : ℝ) ^ 2 ≤ 1 - A := by norm_num; linarith
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - A) := Real.sqrt_le_sqrt this
    have hdisc_d : HasDerivAt (fun s => 1 - t ^ 2 * (‖sphericalGrad h (polarPt o ξ s)‖ ^ 2 + η))
        (-(t ^ 2 * fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X')) ρ := by
      simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_sub (hgsq_d.const_mul (t ^ 2))
    have hsqrt_d : HasDerivAt (fun s => Real.sqrt (1 - t ^ 2 * (‖sphericalGrad h (polarPt o ξ s)‖ ^ 2 + η)))
        ((-(t ^ 2 * fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X')) / (2 * Real.sqrt (1 - A))) ρ :=
      hdisc_d.sqrt h1mA_pos.ne'
    have hrad_d : HasDerivAt (fun s => radialRoot h η (polarPt o ξ s) t)
        ((-t) * fderiv ℝ h X X' +
          (-(t ^ 2 * fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X')) / (2 * Real.sqrt (1 - A))) ρ :=
      (hh_d.const_mul (-t)).fun_add hsqrt_d
    have hprod_d := hrad_d.fun_mul (Real.hasDerivAt_cos ρ)
    refine ⟨_, hprod_d, ?_⟩
    set r' := (-t) * fderiv ℝ h X X' +
      (-(t ^ 2 * fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X')) / (2 * Real.sqrt (1 - A))
    have ht_abs : |t| ≤ δ := abs_le.mpr ht
    have hb1 : |(-t) * fderiv ℝ h X X'| ≤ δ * M := by
      rw [abs_mul, abs_neg]
      have hfd : |fderiv ℝ h X X'| ≤ M := by
        calc |fderiv ℝ h X X'| = ‖fderiv ℝ h X X'‖ := Real.norm_eq_abs _
          _ ≤ ‖fderiv ℝ h X‖ * ‖X'‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * 1 := mul_le_mul (hMdh X hX_mem) hX'_n.le (norm_nonneg _) hM_pos.le
          _ = M := mul_one M
      exact mul_le_mul ht_abs hfd (abs_nonneg _) hδ_pos.le
    have hb2 : |(-(t ^ 2 * fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X')) / (2 * Real.sqrt (1 - A))| ≤ δ * M := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.sqrt (1 - A))]
      have hfd : |fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X'| ≤ M := by
        calc |fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X'|
            = ‖fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X'‖ := Real.norm_eq_abs _
          _ ≤ ‖fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X‖ * ‖X'‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * 1 := mul_le_mul (hMdg X hX_mem) hX'_n.le (norm_nonneg _) hM_pos.le
          _ = M := mul_one M
      have htsq : |t ^ 2| ≤ δ := by
        rw [abs_pow]
        calc |t| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
          _ ≤ δ := by nlinarith
      have hden_ge1 : 1 ≤ 2 * Real.sqrt (1 - A) := by linarith
      calc |t ^ 2| * |fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X'| / (2 * Real.sqrt (1 - A))
          ≤ |t ^ 2| * |fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X'| / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge1
        _ = |t ^ 2| * |fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X'| := div_one _
        _ ≤ δ * M := mul_le_mul htsq hfd (abs_nonneg _) hδ_pos.le
    have hr'_le : |r'| ≤ gap / 2 := by
      calc |r'| ≤ |(-t) * fderiv ℝ h X X'| +
            |(-(t ^ 2 * fderiv ℝ (fun z => ‖sphericalGrad h z‖ ^ 2 + η) X X')) / (2 * Real.sqrt (1 - A))| :=
            abs_add_le _ _
        _ ≤ δ * M + δ * M := add_le_add hb1 hb2
        _ ≤ gap / 2 := by linarith
    have hcos_nn : 0 ≤ Real.cos ρ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hρ.1], hρ.2⟩
    have hcos_le1 : Real.cos ρ ≤ 1 := Real.cos_le_one ρ
    have hsin_ge : Real.sin (a / 2) ≤ Real.sin ρ :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [hρ.1], hρ.2⟩ hρ.1
    have hrad_ge : (1 + Real.cos a) / 2 < radialRoot h η X t := by
      have hc := (abs_le.mp (hr_close X hX_mem t ht)).1
      have hgap1 : gap ≤ (1 - Real.cos a) / 4 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hterm1 : r' * Real.cos ρ ≤ gap / 2 := by
      calc r' * Real.cos ρ ≤ |r'| * Real.cos ρ := mul_le_mul_of_nonneg_right (le_abs_self _) hcos_nn
        _ ≤ (gap / 2) * 1 := mul_le_mul hr'_le hcos_le1 hcos_nn (by linarith)
        _ = gap / 2 := mul_one _
    have hgap4 : gap ≤ ((1 + Real.cos a) / 4) * Real.sin (a / 2) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hterm2 : ((1 + Real.cos a) / 2) * Real.sin (a / 2) ≤ radialRoot h η X t * Real.sin ρ :=
      mul_le_mul hrad_ge.le hsin_ge hsin_half_pos.le (by linarith)
    linarith

/-- Existence and uniqueness of the rim angle `ρ(ξ, t) ∈ (a/2, π/2)`. -/
lemma exists_unique_rhoRoot {d : ℕ}
    {a ε : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {η : ℝ}
    (D : PolarBBLData o a ε h η)
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) {t : ℝ} (ht : t ∈ Icc (-D.δ) D.δ) :
    ∃! ρ : ℝ, ρ ∈ Ioo (a / 2) (Real.pi / 2) ∧
      radialRoot h η (polarPt o ξ ρ) t * Real.cos ρ = Real.cos a := by
  let F : ℝ → ℝ := fun s => radialRoot h η (polarPt o ξ s) t * Real.cos s
  have hF_deriv : ∀ s ∈ Icc (a / 2) (Real.pi / 2), ∃ dval, HasDerivAt F dval s ∧ dval ≤ -D.c_slope :=
    D.hderiv_neg ξ t ht
  have hF_cont : ContinuousOn F (Icc (a / 2) (Real.pi / 2)) := fun s hs =>
    let ⟨_, hd, _⟩ := hF_deriv s hs; hd.continuousAt.continuousWithinAt
  have hF_anti : StrictAntiOn F (Icc (a / 2) (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hF_cont fun s hs => ?_
    obtain ⟨dval, hd, hle⟩ := hF_deriv s (interior_subset hs)
    rw [hd.deriv]; linarith [D.hc_slope_pos]
  have hF_lo : Real.cos a < F (a / 2) := D.hr_mid (polarPt o ξ (a / 2)) (polarPt_mem_unitSphere ho ξ _) t ht
  have hF_hi : F (Real.pi / 2) < Real.cos a := by
    simp only [F, Real.cos_pi_div_two, mul_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hivt := intermediate_value_Icc' (by linarith : a / 2 ≤ Real.pi / 2) hF_cont
  obtain ⟨ρ, hρ_cc, hρ_eq⟩ := hivt ⟨hF_hi.le, hF_lo.le⟩
  have hρ_ne_lo : ρ ≠ a / 2 := fun heq => by rw [heq] at hρ_eq; linarith
  have hρ_ne_hi : ρ ≠ Real.pi / 2 := fun heq => by rw [heq] at hρ_eq; linarith
  have hρ_oo : ρ ∈ Ioo (a / 2) (Real.pi / 2) :=
    ⟨lt_of_le_of_ne hρ_cc.1 (Ne.symm hρ_ne_lo), lt_of_le_of_ne hρ_cc.2 hρ_ne_hi⟩
  refine ⟨ρ, ⟨hρ_oo, hρ_eq⟩, fun ρ' ⟨hρ'_oo, hρ'_eq⟩ => ?_⟩
  exact hF_anti.injOn (Ioo_subset_Icc_self hρ'_oo) hρ_cc (hρ'_eq.trans hρ_eq.symm)

/-- The canonical rim angle function `ρ(ξ, t)`. -/
def rhoRoot {d : ℕ}
    {a ε : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {η : ℝ}
    (D : PolarBBLData o a ε h η)
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) (t : ℝ) : ℝ :=
  if ht : t ∈ Icc (-D.δ) D.δ then
    (exists_unique_rhoRoot ha0 ha ho D ξ ht).choose
  else a

lemma rhoRoot_spec {d : ℕ}
    {a ε : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {η : ℝ}
    (D : PolarBBLData o a ε h η)
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) {t : ℝ} (ht : t ∈ Icc (-D.δ) D.δ) :
    rhoRoot ha0 ha ho D ξ t ∈ Ioo (a / 2) (Real.pi / 2) ∧
      radialRoot h η (polarPt o ξ (rhoRoot ha0 ha ho D ξ t)) t *
        Real.cos (rhoRoot ha0 ha ho D ξ t) = Real.cos a := by
  simp only [rhoRoot, ht, ↓reduceDIte]
  exact (exists_unique_rhoRoot ha0 ha ho D ξ ht).choose_spec.1

lemma rhoRoot_zero {d : ℕ}
    {a ε : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {η : ℝ}
    (D : PolarBBLData o a ε h η)
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) :
    rhoRoot ha0 ha ho D ξ 0 = a := by
  have h0 : (0 : ℝ) ∈ Icc (-D.δ) D.δ := ⟨by linarith [D.hδ_pos], D.hδ_pos.le⟩
  have hspec := rhoRoot_spec ha0 ha ho D ξ h0
  have ha_spec : a ∈ Ioo (a / 2) (Real.pi / 2) ∧
      radialRoot h η (polarPt o ξ a) 0 * Real.cos a = Real.cos a :=
    ⟨⟨by linarith, ha⟩, by simp [radialRoot]⟩
  exact (exists_unique_rhoRoot ha0 ha ho D ξ h0).unique hspec ha_spec

lemma rhoRoot_le_iff {d : ℕ}
    {a ε : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {η : ℝ}
    (D : PolarBBLData o a ε h η)
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) {t : ℝ} (ht : t ∈ Icc (-D.δ) D.δ)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.cos a / Real.cos ρ ≤ radialRoot h η (polarPt o ξ ρ) t ↔
      ρ ≤ rhoRoot ha0 ha ho D ξ t := by
  have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ.2⟩
  rw [div_le_iff₀ hcos_ρ]
  have hspec := rhoRoot_spec ha0 ha ho D ξ ht
  set ρ₀ := rhoRoot ha0 ha ho D ξ t
  let F : ℝ → ℝ := fun s => radialRoot h η (polarPt o ξ s) t * Real.cos s
  have hF_anti : StrictAntiOn F (Icc (a / 2) (Real.pi / 2)) := by
    have hF_cont : ContinuousOn F (Icc (a / 2) (Real.pi / 2)) := fun s hs =>
      let ⟨_, hd, _⟩ := D.hderiv_neg ξ t ht s hs; hd.continuousAt.continuousWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hF_cont fun s hs => ?_
    obtain ⟨dval, hd, hle⟩ := D.hderiv_neg ξ t ht s (interior_subset hs)
    rw [hd.deriv]; linarith [D.hc_slope_pos]
  by_cases hρ_le : ρ ≤ a / 2
  · have hcos_ge : Real.cos (a / 2) ≤ Real.cos ρ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hρ.1.le, by linarith [hρ.2]⟩ ⟨by linarith, by linarith⟩ hρ_le
    have hrad_pos : 0 < radialRoot h η (polarPt o ξ ρ) t := by
      have := D.hr_lo (polarPt o ξ ρ) (polarPt_mem_unitSphere ho ξ ρ) t ht
      have := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
      linarith
    have hlt : Real.cos a < F ρ := by
      have h1 := D.hr_mid (polarPt o ξ ρ) (polarPt_mem_unitSphere ho ξ ρ) t ht
      calc Real.cos a < radialRoot h η (polarPt o ξ ρ) t * Real.cos (a / 2) := h1
        _ ≤ radialRoot h η (polarPt o ξ ρ) t * Real.cos ρ :=
            mul_le_mul_of_nonneg_left hcos_ge hrad_pos.le
    exact ⟨fun _ => hρ_le.trans hspec.1.1.le, fun _ => hlt.le⟩
  · have hρ_cc : ρ ∈ Icc (a / 2) (Real.pi / 2) := ⟨le_of_not_ge hρ_le, hρ.2.le⟩
    have hρ₀_cc : ρ₀ ∈ Icc (a / 2) (Real.pi / 2) := Ioo_subset_Icc_self hspec.1
    rw [← hspec.2]
    exact hF_anti.le_iff_ge hρ₀_cc hρ_cc

/-- Uniform Lipschitz bound `|rhoRoot ξ t - a| ≤ C_ρ * |t|`. -/
lemma exists_rhoRoot_lip {d : ℕ}
    {a ε : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h) {η : ℝ} (hη : 0 < η)
    (D : PolarBBLData o a ε h η) :
    ∃ C_ρ > 0, ∀ (ξ : Metric.sphere (0 : orthoSubspace o) 1) (t : ℝ), t ∈ Icc (-D.δ) D.δ →
      |rhoRoot ha0 ha ho D ξ t - a| ≤ C_ρ * |t| := by
  have hS_comp : IsCompact (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := isCompact_sphere 0 1
  have hS_sub : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ ({0}ᶜ : Set _) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hgrad_smooth : ContDiffOn ℝ ∞ (sphericalGrad h) ({0}ᶜ) := by
    have hfd := (contDiffOn_radialZeroExt hh).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact hdual.comp_contDiffOn hfd
  obtain ⟨Mh, hMh⟩ := exists_norm_bound_on_compact hS_comp hh.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ := exists_norm_bound_on_compact hS_comp (hgrad_smooth.continuousOn.mono hS_sub)
  have hsin_pos : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let K_r := max Mh 0 + D.δ * ((max Mg 0) ^ 2 + η)
  let C_ρ := max (K_r / Real.sin (a / 2)) 1
  refine ⟨C_ρ, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ξ t ht => ?_⟩
  have hspec := rhoRoot_spec ha0 ha ho D ξ ht
  set ρ := rhoRoot ha0 ha ho D ξ t
  set X := polarPt o ξ ρ
  have hX_mem : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := polarPt_mem_unitSphere ho ξ ρ
  have hrad_diff : |radialRoot h η X t - 1| ≤ K_r * |t| := by
    set A := t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η)
    have hA_nn : 0 ≤ A := by positivity
    have hA_le : A ≤ 1 / 4 := D.hdisc X hX_mem t ht
    have h1mA : 0 ≤ 1 - A := by linarith
    have hrt_ge : 1 - A ≤ Real.sqrt (1 - A) := by
      have hle : (1 - A) ^ 2 ≤ 1 - A := by nlinarith
      calc 1 - A = Real.sqrt ((1 - A) ^ 2) := (Real.sqrt_sq h1mA).symm
        _ ≤ Real.sqrt (1 - A) := Real.sqrt_le_sqrt hle
    have hrt_le : Real.sqrt (1 - A) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hA_bound : A ≤ D.δ * ((max Mg 0) ^ 2 + η) * |t| := by
      have ht_abs : |t| ≤ D.δ := abs_le.mpr ht
      have htsq : t ^ 2 ≤ D.δ * |t| := by
        rw [← sq_abs t, sq]; exact mul_le_mul_of_nonneg_right ht_abs (abs_nonneg _)
      have hgn : ‖sphericalGrad h X‖ ^ 2 + η ≤ (max Mg 0) ^ 2 + η := by
        have h1 : ‖sphericalGrad h X‖ ≤ max Mg 0 := (hMg X hX_mem).trans (le_max_left _ _)
        nlinarith [norm_nonneg (sphericalGrad h X)]
      have hmul := mul_le_mul htsq hgn (by positivity) (mul_nonneg D.hδ_pos.le (abs_nonneg _))
      linarith
    have hth : |-t * h X| ≤ max Mh 0 * |t| := by
      rw [abs_mul, abs_neg, mul_comm]
      have h1 : |h X| ≤ max Mh 0 := (by simpa [Real.norm_eq_abs] using hMh X hX_mem : |h X| ≤ Mh).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    unfold radialRoot
    have hrew : -t * h X + Real.sqrt (1 - A) - 1 = -t * h X + (Real.sqrt (1 - A) - 1) := by ring
    rw [hrew]
    have hsq_abs : |Real.sqrt (1 - A) - 1| ≤ A := by rw [abs_le]; constructor <;> linarith
    calc |-t * h X + (Real.sqrt (1 - A) - 1)|
        ≤ |-t * h X| + |Real.sqrt (1 - A) - 1| := abs_add_le _ _
      _ ≤ max Mh 0 * |t| + D.δ * ((max Mg 0) ^ 2 + η) * |t| := add_le_add hth (hsq_abs.trans hA_bound)
      _ = K_r * |t| := by dsimp only [K_r]; ring
  have hcos_diff : |Real.cos ρ - Real.cos a| ≤ |radialRoot h η X t - 1| := by
    have heq : Real.cos ρ - Real.cos a = (1 - radialRoot h η X t) * Real.cos ρ := by
      linarith [hspec.2]
    rw [heq, abs_mul, abs_sub_comm]
    have hcos_abs : |Real.cos ρ| ≤ 1 := Real.abs_cos_le_one ρ
    exact (mul_le_mul_of_nonneg_left hcos_abs (abs_nonneg _)).trans (by rw [mul_one])
  have hcos_mvt_pair : ∀ x y : ℝ, x ∈ Icc (a / 2) (Real.pi / 2) → y ∈ Icc (a / 2) (Real.pi / 2) →
      x < y → Real.sin (a / 2) * (y - x) ≤ |Real.cos y - Real.cos x| := fun x y hx hy hxy => by
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope Real.cos hxy
      Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
    rw [Real.deriv_cos] at hce
    have hdiff : Real.cos y - Real.cos x = -Real.sin c * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
      field_simp [hne] at hce; linarith
    have hc_mem : c ∈ Icc (a / 2) (Real.pi / 2) := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    have hsin_ge : Real.sin (a / 2) ≤ Real.sin c :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [hc_mem.1], hc_mem.2⟩ hc_mem.1
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < Real.sin c),
      abs_of_pos (sub_pos.mpr hxy)]
    exact mul_le_mul_of_nonneg_right hsin_ge (sub_pos.mpr hxy).le
  have hcos_mvt : Real.sin (a / 2) * |ρ - a| ≤ |Real.cos ρ - Real.cos a| := by
    rcases lt_trichotomy ρ a with hlt | heq | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, abs_sub_comm]
      exact hcos_mvt_pair ρ a (Ioo_subset_Icc_self hspec.1) ⟨by linarith, ha.le⟩ hlt
    · rw [heq]; simp
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact hcos_mvt_pair a ρ ⟨by linarith, ha.le⟩ (Ioo_subset_Icc_self hspec.1) hgt
  have hdiv : |ρ - a| ≤ (K_r / Real.sin (a / 2)) * |t| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsin_pos]
    linarith
  exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- Continuity of `regWeight` on the entire closed ball `‖z‖ ≤ 1 + ε`. -/
lemma regWeight_continuousOn_closedBall {d : ℕ}
    {ε ε₀ : ℝ} (hε : ε ≤ ε₀)
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) :
    ContinuousOn (regWeight E C m j) (Metric.closedBall 0 (1 + ε)) := by
  have hm_cont : ContinuousOn m (Icc 0 (1 + ε₀)) := hmSmooth.continuousOn
  have hg_cont : ContinuousOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)) :=
    fun r hr => (hm_cont r hr).rpow_const (Or.inl (hmPos r hr).ne')
  have hmaps : MapsTo (projNorm E) (Metric.closedBall 0 (1 + ε)) (Icc 0 (1 + ε₀)) := fun z hz => by
    have hzn : ‖z‖ ≤ 1 + ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact ⟨norm_nonneg _, (projNorm_le_norm_bbl E z).trans (hzn.trans (by linarith))⟩
  have hbase : ContinuousOn
      (fun z => (m (projNorm E z)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) + (j : ℝ) * Metric.infDist z C)
      (Metric.closedBall 0 (1 + ε)) :=
    (hg_cont.comp (continuous_projNorm E).continuousOn hmaps).add
      (continuousOn_const.mul (Metric.continuous_infDist_pt C).continuousOn)
  intro z hz
  have hzn : ‖z‖ ≤ 1 + ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  exact (hbase z hz).rpow_const (Or.inl (regWeight_base_pos hmPos j (hzn.trans (by linarith))).ne')

/-- Continuity of `ξ ↦ rhoRoot ξ t` for fixed `t ∈ [-δ, δ]`. -/
lemma continuous_rhoRoot {d : ℕ}
    {a ε : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h) {η : ℝ}
    (D : PolarBBLData o a ε h η)
    {t : ℝ} (ht : t ∈ Icc (-D.δ) D.δ) :
    Continuous (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 => rhoRoot ha0 ha ho D ξ t) := by
  have hS_sub : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ ({0}ᶜ : Set _) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hgrad_cont : ContinuousOn (sphericalGrad h) ({0}ᶜ) := by
    have hfd := (contDiffOn_radialZeroExt hh).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact (hdual.comp_contDiffOn hfd).continuousOn
  let F : Metric.sphere (0 : orthoSubspace o) 1 → ℝ → ℝ :=
    fun ξ ρ => radialRoot h η (polarPt o ξ ρ) t * Real.cos ρ
  have hF_cont_ξ : ∀ ρ : ℝ, Continuous (fun ξ => F ξ ρ) := fun ρ => by
    have hp : Continuous (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 => polarPt o ξ ρ) :=
      (continuous_polarPt o).comp (continuous_id.prodMk continuous_const)
    have h1 : Continuous (fun ξ => h (polarPt o ξ ρ)) := hh.continuous.comp hp
    have h2 : Continuous (fun ξ => ‖sphericalGrad h (polarPt o ξ ρ)‖ ^ 2 + η) :=
      ((hgrad_cont.comp_continuous hp (fun ξ => hS_sub (polarPt_mem_unitSphere ho ξ ρ))).norm.pow 2).add continuous_const
    have hrad : Continuous (fun ξ => radialRoot h η (polarPt o ξ ρ) t) :=
      (continuous_const.mul h1).add (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul h2)))
    exact hrad.mul continuous_const
  have hmvt : ∀ (ξ : Metric.sphere (0 : orthoSubspace o) 1) (x y : ℝ),
      x ∈ Icc (a / 2) (Real.pi / 2) → y ∈ Icc (a / 2) (Real.pi / 2) →
      D.c_slope * |x - y| ≤ |F ξ x - F ξ y| := fun ξ x y hx hy => by
    have hpair : ∀ u v : ℝ, u ∈ Icc (a / 2) (Real.pi / 2) → v ∈ Icc (a / 2) (Real.pi / 2) →
        u < v → D.c_slope * (v - u) ≤ |F ξ u - F ξ v| := fun u v hu hv huv => by
      have hcont_uv : ContinuousOn (F ξ) (Icc u v) := fun s hs =>
        let ⟨_, hd, _⟩ := D.hderiv_neg ξ t ht s ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
        hd.continuousAt.continuousWithinAt
      have hdiff_uv : DifferentiableOn ℝ (F ξ) (Ioo u v) := fun s hs =>
        let ⟨_, hd, _⟩ := D.hderiv_neg ξ t ht s ⟨hu.1.trans hs.1.le, hs.2.le.trans hv.2⟩
        hd.differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (F ξ) huv hcont_uv hdiff_uv
      obtain ⟨dval, hd, hle⟩ := D.hderiv_neg ξ t ht c ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
      rw [hd.deriv] at hce
      have hdiff : F ξ u - F ξ v = (-dval) * (v - u) := by
        have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
        field_simp [hne] at hce; linarith
      rw [hdiff, abs_of_pos (mul_pos (by linarith [D.hc_slope_pos]) (sub_pos.mpr huv))]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr huv).le
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      exact hpair x y hx hy hlt
    · simp
    · rw [abs_of_pos (sub_pos.mpr hgt), abs_sub_comm]
      exact hpair y x hy hx hgt
  rw [Metric.continuous_iff]
  intro ξ₀ ε' hε'
  have hspec₀ := rhoRoot_spec ha0 ha ho D ξ₀ ht
  set ρ₀ := rhoRoot ha0 ha ho D ξ₀ t
  have hcont₀ := Metric.continuous_iff.mp (hF_cont_ξ ρ₀) ξ₀ (D.c_slope * ε') (mul_pos D.hc_slope_pos hε')
  obtain ⟨r, hr_pos, hr_bound⟩ := hcont₀
  refine ⟨r, hr_pos, fun ξ hξ => ?_⟩
  have hspec := rhoRoot_spec ha0 ha ho D ξ ht
  set ρ := rhoRoot ha0 ha ho D ξ t
  have h1 := hmvt ξ ρ ρ₀ (Ioo_subset_Icc_self hspec.1) (Ioo_subset_Icc_self hspec₀.1)
  have h2 : F ξ ρ - F ξ ρ₀ = F ξ₀ ρ₀ - F ξ ρ₀ := by
    have : F ξ ρ = Real.cos a := hspec.2
    have : F ξ₀ ρ₀ = Real.cos a := hspec₀.2
    linarith
  rw [h2, abs_sub_comm (F ξ₀ ρ₀)] at h1
  have h3 : |F ξ ρ₀ - F ξ₀ ρ₀| < D.c_slope * ε' := by
    simpa [Real.dist_eq] using hr_bound ξ hξ
  rw [Real.dist_eq]
  nlinarith [D.hc_slope_pos]

/-- Exact derivative limit `(rhoRoot ξ t - a) / t → -cot(a) * h(rimMap o a ξ)` as `t → 0` (`t ≠ 0`). -/
lemma tendsto_rhoRoot_sub_div {d : ℕ}
    {a ε : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h) {η : ℝ} (hη : 0 < η)
    (D : PolarBBLData o a ε h η)
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) :
    Tendsto (fun t => (rhoRoot ha0 ha ho D ξ t - a) / t) (𝓝[≠] 0)
      (𝓝 (-Real.cot a * h (rimMap o a ξ))) := by
  obtain ⟨C_ρ, hC_ρ_pos, hlip⟩ := exists_rhoRoot_lip ha0 ha ho hh hη D
  have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hρ_tend : Tendsto (fun t => rhoRoot ha0 ha ho D ξ t) (𝓝[≠] 0) (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε' hε'
    have hm_pos : 0 < min D.δ (ε' / (2 * C_ρ)) := lt_min D.hδ_pos (div_pos hε' (by positivity))
    have hmem : Ioo (-min D.δ (ε' / (2 * C_ρ))) (min D.δ (ε' / (2 * C_ρ))) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr hm_pos) hm_pos
    filter_upwards [nhdsWithin_le_nhds hmem] with t ht
    have ht_cc : t ∈ Icc (-D.δ) D.δ :=
      ⟨(neg_le_neg (min_le_left _ _)).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have ht_abs : |t| < ε' / (2 * C_ρ) := abs_lt.mpr
      ⟨(neg_le_neg (min_le_right _ _)).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩
    rw [Real.dist_eq]
    have h1 := hlip ξ t ht_cc
    have h2 : C_ρ * |t| < ε' / 2 := by
      have hmul := mul_lt_mul_of_pos_left ht_abs hC_ρ_pos
      have heq : C_ρ * (ε' / (2 * C_ρ)) = ε' / 2 := by field_simp [hC_ρ_pos.ne']
      linarith
    linarith
  let q : ℝ → ℝ := fun ρ => if ρ = a then -Real.sin a else (Real.cos ρ - Real.cos a) / (ρ - a)
  have hq_cont : Tendsto q (𝓝 a) (𝓝 (-Real.sin a)) := by
    have hslope : Tendsto (slope Real.cos a) (𝓝[≠] a) (𝓝 (-Real.sin a)) :=
      hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_cos a)
    rw [Metric.tendsto_nhds] at hslope ⊢
    intro ε' hε'
    have h1 := hslope ε' hε'
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with ρ hρ
    by_cases hρa : ρ = a
    · rw [hρa]; simp [q, hε']
    · simp only [q, hρa, ↓reduceIte]
      simpa [slope_def_field] using hρ hρa
  have hq_tend : Tendsto (fun t => q (rhoRoot ha0 ha ho D ξ t)) (𝓝[≠] 0) (𝓝 (-Real.sin a)) :=
    hq_cont.comp hρ_tend
  have hS_sub : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ ({0}ᶜ : Set _) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hgrad_cont : ContinuousOn (sphericalGrad h) ({0}ᶜ) := by
    have hfd := (contDiffOn_radialZeroExt hh).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact (hdual.comp_contDiffOn hfd).continuousOn
  have hX_tend : Tendsto (fun t => polarPt o ξ (rhoRoot ha0 ha ho D ξ t)) (𝓝[≠] 0) (𝓝 (rimMap o a ξ)) :=
    ((continuous_polarPt o).comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hρ_tend
  have hh_tend : Tendsto (fun t => h (polarPt o ξ (rhoRoot ha0 ha ho D ξ t))) (𝓝[≠] 0) (𝓝 (h (rimMap o a ξ))) :=
    hh.continuous.continuousAt.tendsto.comp hX_tend
  have hG_tend : Tendsto (fun t => ‖sphericalGrad h (polarPt o ξ (rhoRoot ha0 ha ho D ξ t))‖ ^ 2 + η)
      (𝓝[≠] 0) (𝓝 (‖sphericalGrad h (rimMap o a ξ)‖ ^ 2 + η)) := by
    have hcont_at : ContinuousAt (fun z => ‖sphericalGrad h z‖ ^ 2 + η) (rimMap o a ξ) := by
      have hc := (hgrad_cont.continuousAt (isOpen_compl_singleton.mem_nhds
        (hS_sub (polarPt_mem_unitSphere ho ξ a)))).norm.pow 2
      exact hc.add continuousAt_const
    exact hcont_at.tendsto.comp hX_tend
  have hrad_slope : Tendsto (fun t => (1 - radialRoot h η (polarPt o ξ (rhoRoot ha0 ha ho D ξ t)) t) / t)
      (𝓝[≠] 0) (𝓝 (h (rimMap o a ξ))) := by
    have h2 : Tendsto (fun t => t * (‖sphericalGrad h (polarPt o ξ (rhoRoot ha0 ha ho D ξ t))‖ ^ 2 + η) /
        (1 + Real.sqrt (1 - t ^ 2 * (‖sphericalGrad h (polarPt o ξ (rhoRoot ha0 ha ho D ξ t))‖ ^ 2 + η))))
        (𝓝[≠] 0) (𝓝 (0 * (‖sphericalGrad h (rimMap o a ξ)‖ ^ 2 + η) / (1 + Real.sqrt (1 - 0 ^ 2 * (‖sphericalGrad h (rimMap o a ξ)‖ ^ 2 + η))))) := by
      have ht0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      refine (ht0.mul hG_tend).div ?_ (by norm_num)
      exact tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ((ht0.pow 2).mul hG_tend)))
    simp only [zero_mul, zero_div] at h2
    have hsum := hh_tend.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr D.hδ_pos) D.hδ_pos),
      self_mem_nhdsWithin] with t ht ht0
    have ht_cc : t ∈ Icc (-D.δ) D.δ := ⟨ht.1.le, ht.2.le⟩
    set X := polarPt o ξ (rhoRoot ha0 ha ho D ξ t)
    set G := ‖sphericalGrad h X‖ ^ 2 + η
    have hdisc : 0 ≤ 1 - t ^ 2 * G := by linarith [D.hdisc X (polarPt_mem_unitSphere ho ξ _) t ht_cc]
    have hden_pos : 0 < 1 + Real.sqrt (1 - t ^ 2 * G) := by linarith [Real.sqrt_nonneg (1 - t ^ 2 * G)]
    have hdiff_sqrt : 1 - Real.sqrt (1 - t ^ 2 * G) = t ^ 2 * G / (1 + Real.sqrt (1 - t ^ 2 * G)) := by
      rw [eq_div_iff hden_pos.ne']
      have hsq : (Real.sqrt (1 - t ^ 2 * G)) ^ 2 = 1 - t ^ 2 * G := Real.sq_sqrt hdisc
      nlinarith
    have ht_ne : t ≠ 0 := ht0
    unfold radialRoot
    calc h X + t * G / (1 + Real.sqrt (1 - t ^ 2 * G))
        = (t * h X + t ^ 2 * G / (1 + Real.sqrt (1 - t ^ 2 * G))) / t := by
          field_simp [ht_ne, hden_pos.ne']
      _ = (1 - (-t * h X + Real.sqrt (1 - t ^ 2 * G))) / t := by rw [← hdiff_sqrt]; ring
  have hcos_tend : Tendsto (fun t => Real.cos (rhoRoot ha0 ha ho D ξ t)) (𝓝[≠] 0) (𝓝 (Real.cos a)) :=
    Real.continuous_cos.continuousAt.tendsto.comp hρ_tend
  have hquot := (hrad_slope.mul hcos_tend).div hq_tend (neg_ne_zero.mpr hsin_pos.ne')
  have hlim_eq : h (rimMap o a ξ) * Real.cos a / -Real.sin a = -Real.cot a * h (rimMap o a ξ) := by
    rw [Real.cot_eq_cos_div_sin]; field_simp [hsin_pos.ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  have hq_ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), q (rhoRoot ha0 ha ho D ξ t) ≠ 0 :=
    hq_tend.eventually_ne (neg_ne_zero.mpr hsin_pos.ne')
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr D.hδ_pos) D.hδ_pos),
    self_mem_nhdsWithin, hq_ne] with t ht ht0 hqt_ne
  have ht_cc : t ∈ Icc (-D.δ) D.δ := ⟨ht.1.le, ht.2.le⟩
  have hspec := rhoRoot_spec ha0 ha ho D ξ ht_cc
  set ρ := rhoRoot ha0 ha ho D ξ t
  have hq_mul : q ρ * (ρ - a) = Real.cos ρ - Real.cos a := by
    by_cases hρa : ρ = a
    · rw [hρa]; simp [q]
    · simp only [q, hρa, ↓reduceIte]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr hρa)
  have hcos_eq : Real.cos ρ - Real.cos a = (1 - radialRoot h η (polarPt o ξ ρ) t) * Real.cos ρ := by
    linarith [hspec.2]
  have hmul_eq : q ρ * ((ρ - a) / t) = (1 - radialRoot h η (polarPt o ξ ρ) t) / t * Real.cos ρ := by
    have : q ρ * ((ρ - a) / t) = (q ρ * (ρ - a)) / t := by ring
    rw [this, hq_mul, hcos_eq]; ring
  change (1 - radialRoot h η (polarPt o ξ ρ) t) / t * Real.cos ρ / q ρ = (ρ - a) / t
  rw [div_eq_iff hqt_ne]; linarith


/-- Abstract continuity helper for `x ↦ ∫ u in 0..1, F x u` on a subset `s` (avoids `whnf` unfolding). -/
lemma continuousOn_intervalIntegral_01 {α : Type*} [TopologicalSpace α] {s : Set α}
    {F : α → ℝ → ℝ}
    (hF : ContinuousOn (fun p : α × ℝ => F p.1 p.2) (s ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => ∫ u in (0 : ℝ)..1, F x u) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  let G : s → ℝ → ℝ := fun x u => F x.1 (max 0 (min 1 u))
  have hclamp : Continuous (fun p : s × ℝ => (p.1.1, max 0 (min 1 p.2))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hc : Continuous (Function.uncurry G) :=
    hF.comp_continuous hclamp fun p => ⟨p.1.2, le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc 0 1
  refine hint.congr fun x => intervalIntegral.integral_congr fun u hu => ?_
  have hu' : u ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hu
  simp [G, min_eq_right hu'.2, max_eq_right hu'.1]

end BezdekCap
