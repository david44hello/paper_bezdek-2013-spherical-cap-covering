/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.S3SliceCoarea
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory Filter BigOperators
open scoped InnerProductSpace ENNReal NNReal Topology Pointwise

lemma projNorm_nonneg (E : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
    (X : EuclideanSpace ℝ (Fin 4)) : 0 ≤ projNorm E X :=
  norm_nonneg _

/-! ### Helper: `rimMeasure 3 o a` gives measure `0` to every hyperplane `{X | ⟪X, w⟫ = 0}` -/

/-- The linear isometry `bW.repr : o^⊥ ≃ₗᵢ ℝ^3` pushes `(subspaceVolume o^⊥).toSphere`
    to `volume.toSphere` on `S^2 ⊂ ℝ^3`. -/
lemma orthoComplement_toSphere_map_eq (o : EuclideanSpace ℝ (Fin 4))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin 4))))ᗮ
    let bW := orthoComplementBasis o ho
    let fS : Metric.sphere (0 : W) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun ξ => ⟨bW.repr ξ.1, by
        rw [mem_sphere_zero_iff_norm, bW.repr.norm_map, mem_sphere_zero_iff_norm.mp ξ.2]⟩
    Measure.map fS (subspaceVolume W).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  intro W bW fS
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have hrankW : Module.finrank ℝ W = 3 := finrank_ortho_unit o ho
  have hfS_meas : Measurable fS :=
    (bW.repr.continuous.comp continuous_subtype_val).measurable.subtype_mk
  ext s hs
  rw [Measure.map_apply hfS_meas hs,
    Measure.toSphere_apply' _ (hfS_meas hs),
    Measure.toSphere_apply' _ hs,
    hrankW, finrank_euclideanSpace_fin]
  congr 1
  have hmpW := orthoComplementBasis_measurePreserving o ho
  have hpre : bW.measurableEquiv ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      Ioo (0 : ℝ) 1 • (Subtype.val '' (fS ⁻¹' s)) := by
    ext y
    simp only [mem_preimage, Set.mem_smul, mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ht, _, ⟨⟨x, hx_sph⟩, hx_s, rfl⟩, htx⟩
      refine ⟨t, ht, bW.repr.symm x, ⟨⟨bW.repr.symm x, ?_⟩, ?_, rfl⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, bW.repr.symm.norm_map]
        exact mem_sphere_zero_iff_norm.mp hx_sph
      · show fS ⟨bW.repr.symm x, _⟩ ∈ s
        simpa [fS] using hx_s
      · apply bW.repr.injective
        rw [map_smul, bW.repr.apply_symm_apply]
        exact htx
    · rintro ⟨t, ht, _, ⟨⟨z, hz_sph⟩, hz_s, rfl⟩, rfl⟩
      refine ⟨t, ht, bW.repr z, ⟨⟨bW.repr z, ?_⟩, hz_s, rfl⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, bW.repr.norm_map]
        exact mem_sphere_zero_iff_norm.mp hz_sph
      · change t • bW.repr z = bW.repr (t • z)
        rw [map_smul]
  rw [← hpre]
  have hmeas_smul : MeasurableSet (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    have hEq : Ioo (0 : ℝ) 1 • (Subtype.val '' s) =
        Subtype.val '' (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) ⁻¹'
          (s ×ˢ Iio ⟨1, mem_Ioi.2 one_pos⟩)) := by
      ext x
      simp only [Set.mem_smul, mem_image, mem_Ioo, mem_preimage, mem_prod, mem_Iio]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨⟨y, hy_sph⟩, hy_s, rfl⟩, rfl⟩
        have htx_ne : t • y ≠ 0 := by
          intro h0; have := congrArg norm h0
          rw [norm_smul, Real.norm_of_nonneg ht0.le, mem_sphere_zero_iff_norm.mp hy_sph, mul_one, norm_zero] at this
          linarith
        refine ⟨⟨t • y, htx_ne⟩, ?_, rfl⟩
        have hsymm : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm (⟨y, hy_sph⟩, ⟨t, ht0⟩) =
            ⟨t • y, htx_ne⟩ := by ext; simp
        have happ := congrArg (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))) hsymm
        rw [Homeomorph.apply_symm_apply] at happ
        rw [← happ]
        exact ⟨hy_s, ht1⟩
      · rintro ⟨⟨x, hx_ne⟩, ⟨hx_s, hx_lt⟩, rfl⟩
        set p := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) ⟨x, hx_ne⟩
        have hx_eq : p.2.1 • (p.1 : EuclideanSpace ℝ (Fin 3)) = x := by
          simp [p, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
        refine ⟨p.2.1, ⟨p.2.2, hx_lt⟩, p.1.1, ⟨p.1, hx_s, rfl⟩, hx_eq⟩
    rw [hEq]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
      ((Homeomorph.measurableEmbedding _).measurable (hs.prod measurableSet_Iio))
  exact hmpW.measure_preimage hmeas_smul.nullMeasurableSet

lemma rimMeasure_hyperplane_eq_zero
    {o w : EuclideanSpace ℝ (Fin 4)}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    (hw : w ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) :
    rimMeasure 3 o a {X : EuclideanSpace ℝ (Fin 4) | ⟪X, w⟫_ℝ = 0} = 0 := by
  have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hw_norm : ‖w‖ = 1 := by simpa [unitSphere] using hw
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin 4))))ᗮ
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have hcl : IsClosed {X : EuclideanSpace ℝ (Fin 4) | ⟪X, w⟫_ℝ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  unfold rimMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (rimMap_measurable o a) hcl.measurableSet]
  suffices h0 : (subspaceVolume W).toSphere
      (rimMap o a ⁻¹' {X : EuclideanSpace ℝ (Fin 4) | ⟪X, w⟫_ℝ = 0}) = 0 by
    rw [h0, mul_zero]
  let wW : EuclideanSpace ℝ (Fin 4) := w - ⟪w, o⟫_ℝ • o
  have hwW_mem : wW ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [wW, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, ho_norm]
  by_cases hwW0 : wW = 0
  · have hpre : rimMap o a ⁻¹' {X : EuclideanSpace ℝ (Fin 4) | ⟪X, w⟫_ℝ = 0} = ∅ := by
      ext ξ
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, rimMap]
      have hw_eq : w = ⟪w, o⟫_ℝ • o := sub_eq_zero.mp hwW0
      have hwo_ne : ⟪w, o⟫_ℝ ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hw_eq; simp [hw_eq] at hw_norm
      have hξorth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), o⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
      rw [hw_eq, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq, ho_norm, hξorth]
      simp only [one_pow, mul_one, mul_zero, add_zero, RCLike.conj_to_real]
      exact mul_ne_zero hcos_pos.ne' hwo_ne
    rw [hpre, measure_empty]
  · let bW := orthoComplementBasis o ho
    let w3 : EuclideanSpace ℝ (Fin 3) := bW.repr ⟨wW, hwW_mem⟩
    have hw3_ne : w3 ≠ 0 := by
      intro h0
      have hsub : (⟨wW, hwW_mem⟩ : W) = 0 := bW.repr.injective (by rw [map_zero]; exact h0)
      exact hwW0 (congrArg Subtype.val hsub)
    let u3 : EuclideanSpace ℝ (Fin 3) := (‖w3‖)⁻¹ • w3
    have hu3 : u3 ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) := by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw3_ne)]
    let c0 : ℝ := -(Real.cos a * ⟪o, w⟫_ℝ) / (Real.sin a * ‖w3‖)
    let lat : Set (EuclideanSpace ℝ (Fin 3)) :=
      {y ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) | ⟪y, u3⟫_ℝ = c0}
    have hlat_meas : MeasurableSet lat := by
      have hcl' : IsClosed {y : EuclideanSpace ℝ (Fin 3) | ⟪y, u3⟫_ℝ = c0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact Metric.isClosed_sphere.measurableSet.inter hcl'.measurableSet
    have hlat0 : sphereMeasure 2 lat = 0 := by
      rw [← lintegral_indicator_one hlat_meas]
      change ∫⁻ X : EuclideanSpace ℝ (Fin (2 + 1)), lat.indicator (fun _ => (1 : ℝ≥0∞)) X ∂sphereMeasure 2 = 0
      rw [lintegral_sphereMeasure_polar (d := 2) (by omega) u3 hu3 (measurable_const.indicator hlat_meas)]
      have hinner0 : ∀ η : Metric.sphere (0 : (Submodule.span ℝ ({u3} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ) 1,
          ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal (Real.sin ρ ^ (2 - 1)) *
              lat.indicator (fun _ => (1 : ℝ≥0∞))
                (Real.cos ρ • u3 + Real.sin ρ • (η.1 : EuclideanSpace ℝ (Fin 3))) ∂volume = 0 := by
        intro η
        have hu3_norm : ‖u3‖ = 1 := by simpa [unitSphere] using hu3
        have hηorth : ⟪(η.1 : EuclideanSpace ℝ (Fin 3)), u3⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal_singleton_iff_inner_left).mp η.1.2
        have hdot : ∀ ρ : ℝ, ⟪Real.cos ρ • u3 + Real.sin ρ • (η.1 : EuclideanSpace ℝ (Fin 3)), u3⟫_ℝ =
            Real.cos ρ := by
          intro ρ
          rw [inner_add_left, inner_smul_left u3 u3 (Real.cos ρ),
            inner_smul_left (η.1 : EuclideanSpace ℝ (Fin 3)) u3 (Real.sin ρ),
            hηorth, real_inner_self_eq_norm_sq, hu3_norm]
          simp only [one_pow, mul_one, mul_zero, add_zero, RCLike.conj_to_real]
        have hsubsing : ({ρ ∈ Ioo (0 : ℝ) Real.pi | Real.cos ρ = c0}).Subsingleton := by
          intro ρ₁ h₁ ρ₂ h₂
          exact Real.strictAntiOn_cos.injOn ⟨h₁.1.1.le, h₁.1.2.le⟩ ⟨h₂.1.1.le, h₂.1.2.le⟩ (h₁.2.trans h₂.2.symm)
        have hnull : volume {ρ ∈ Ioo (0 : ℝ) Real.pi | Real.cos ρ = c0} = 0 :=
          hsubsing.countable.measure_zero volume
        have hae0 : ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
            ENNReal.ofReal (Real.sin ρ ^ (2 - 1)) *
              lat.indicator (fun _ => (1 : ℝ≥0∞))
                (Real.cos ρ • u3 + Real.sin ρ • (η.1 : EuclideanSpace ℝ (Fin 3))) = 0 := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          have hcompl : ∀ᵐ ρ ∂volume, ρ ∉ {ρ ∈ Ioo (0 : ℝ) Real.pi | Real.cos ρ = c0} := by
            rw [ae_iff]
            convert hnull using 2
            ext ρ; simp [and_assoc]
          filter_upwards [hcompl] with ρ hρ hρ_oo
          have hne : Real.cos ρ ≠ c0 := fun heq => hρ ⟨hρ_oo, heq⟩
          have hnot : (Real.cos ρ • u3 + Real.sin ρ • (η.1 : EuclideanSpace ℝ (Fin 3))) ∉ lat := by
            intro hmem; exact hne (by rw [← hdot ρ]; exact hmem.2)
          rw [indicator_of_notMem hnot, mul_zero]
        rw [lintegral_congr_ae hae0, lintegral_zero]
      simp_rw [hinner0]
      exact lintegral_zero
    -- Relate preimage in `S(W)` to `lat` via `orthoComplement_toSphere_map_eq`!
    let fS : Metric.sphere (0 : W) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun ξ => ⟨bW.repr ξ.1, by
        rw [mem_sphere_zero_iff_norm, bW.repr.norm_map, mem_sphere_zero_iff_norm.mp ξ.2]⟩
    have hfS_meas : Measurable fS :=
      (bW.repr.continuous.comp continuous_subtype_val).measurable.subtype_mk
    have hlat_sph_0 : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (Subtype.val ⁻¹' lat) = 0 := by
      unfold sphereMeasure at hlat0
      rwa [Measure.map_apply (measurableEmbedding_unitSphere_val 2).measurable hlat_meas] at hlat0
    have hsub : rimMap o a ⁻¹' {X : EuclideanSpace ℝ (Fin 4) | ⟪X, w⟫_ℝ = 0} ⊆
        fS ⁻¹' (Subtype.val ⁻¹' lat) := by
      intro ξ hξ
      simp only [mem_preimage, mem_ofPred_eq, rimMap] at hξ
      show bW.repr ξ.1 ∈ lat
      refine ⟨by rw [unitSphere, mem_sphere_zero_iff_norm, bW.repr.norm_map]; exact mem_sphere_zero_iff_norm.mp ξ.2, ?_⟩
      have hξorth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), o⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
      have hinner_w : ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), w⟫_ℝ = ⟪bW.repr ξ.1, w3⟫_ℝ := by
        have h1 : ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), wW⟫_ℝ = ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), w⟫_ℝ := by
          simp [wW, inner_sub_right, inner_smul_right, hξorth]
        rw [← h1]
        have h2 : ⟪bW.repr ξ.1, bW.repr ⟨wW, hwW_mem⟩⟫_ℝ = ⟪ξ.1, ⟨wW, hwW_mem⟩⟫_ℝ :=
          bW.repr.inner_map_map _ _
        exact h2.symm
      rw [inner_add_left, inner_smul_left, inner_smul_left, hinner_w] at hξ
      simp only [RCLike.conj_to_real] at hξ
      simp only [u3, c0, inner_smul_right]
      have hw3n : ‖w3‖ ≠ 0 := norm_ne_zero_iff.mpr hw3_ne
      field_simp [hsin_pos.ne', hw3n]
      linarith
    have hpre0 : (subspaceVolume W).toSphere (fS ⁻¹' (Subtype.val ⁻¹' lat)) = 0 := by
      have hmap := orthoComplement_toSphere_map_eq o ho
      have hms : MeasurableSet (Subtype.val ⁻¹' lat : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
        (measurableEmbedding_unitSphere_val 2).measurable hlat_meas
      rw [← Measure.map_apply hfS_meas hms]
      change (Measure.map fS (subspaceVolume W).toSphere) (Subtype.val ⁻¹' lat) = 0
      rw [hmap]
      exact hlat_sph_0
    exact measure_mono_null hsub hpre0

/-! ### Weighted cap measure and slice pushforward measure `ν_E` -/

/-- The weighted Borel measure `μ_K = (1 / 4π) * (3 s dV|_K + cot a * s dA|_A)` on `ℝ^4`. -/
def weightedCapMeasure (o : EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) (K : Set (EuclideanSpace ℝ (Fin 4))) :
    Measure (EuclideanSpace ℝ (Fin 4)) :=
  ENNReal.ofReal (1 / (4 * Real.pi)) •
    (ENNReal.ofReal 3 •
      ((sphereMeasure 3).restrict K).withDensity (fun X => ENNReal.ofReal (projNorm E X)) +
     ENNReal.ofReal (Real.cot a) •
      ((rimMeasure 3 o a).restrict (K ∩ sphericalCapRim o a)).withDensity
        (fun X => ENNReal.ofReal (projNorm E X)))

/-- Pushforward `ν_E` of `weightedCapMeasure` under the 2-plane angle `angleInPlane e₁ e₂`. -/
def sliceMeasure (o : EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
    (e₁ e₂ : EuclideanSpace ℝ (Fin 4)) (K : Set (EuclideanSpace ℝ (Fin 4))) : Measure ℝ :=
  Measure.map (angleInPlane e₁ e₂) (weightedCapMeasure o a E K)

lemma weightedCapMeasure_mono (o : EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin 4))} (hsub : K₁ ⊆ K₂) :
    weightedCapMeasure o a E K₁ ≤ weightedCapMeasure o a E K₂ := by
  refine Measure.le_iff.mpr fun s hs => ?_
  simp only [weightedCapMeasure, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    withDensity_apply _ hs]
  have h1 : ∫⁻ X in s, ENNReal.ofReal (projNorm E X) ∂((sphereMeasure 3).restrict K₁) ≤
      ∫⁻ X in s, ENNReal.ofReal (projNorm E X) ∂((sphereMeasure 3).restrict K₂) :=
    lintegral_mono' (Measure.restrict_mono le_rfl (Measure.restrict_mono hsub le_rfl)) le_rfl
  have h2 : ∫⁻ X in s, ENNReal.ofReal (projNorm E X) ∂((rimMeasure 3 o a).restrict (K₁ ∩ sphericalCapRim o a)) ≤
      ∫⁻ X in s, ENNReal.ofReal (projNorm E X) ∂((rimMeasure 3 o a).restrict (K₂ ∩ sphericalCapRim o a)) :=
    lintegral_mono' (Measure.restrict_mono le_rfl
      (Measure.restrict_mono (inter_subset_inter_left (sphericalCapRim o a) hsub) le_rfl)) le_rfl
  gcongr

lemma sliceMeasure_mono (o : EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
    (e₁ e₂ : EuclideanSpace ℝ (Fin 4))
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin 4))} (hsub : K₁ ⊆ K₂) :
    sliceMeasure o a E e₁ e₂ K₁ ≤ sliceMeasure o a E e₁ e₂ K₂ :=
  Measure.map_mono (weightedCapMeasure_mono o a E hsub) (angleInPlane_measurable e₁ e₂)

lemma weightedCapMeasure_isFiniteMeasure (o : EuclideanSpace ℝ (Fin 4))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) (a : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) (K : Set (EuclideanSpace ℝ (Fin 4))) :
    IsFiniteMeasure (weightedCapMeasure o a E K) := by
  have h1 : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 4))) [IsFiniteMeasure μ],
      (∀ᵐ X ∂μ, X ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) →
      IsFiniteMeasure (μ.withDensity (fun X => ENNReal.ofReal (projNorm E X))) := by
    intro μ _ hsupp
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ X, ENNReal.ofReal (projNorm E X) ∂μ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hsupp] with X hX
      have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
      have : projNorm E X ≤ 1 := (projNorm_le_norm E X).trans hXn.le
      exact ENNReal.ofReal_le_one.mpr this
    exact lt_of_le_of_lt hle (by simp [measure_lt_top])
  haveI : IsFiniteMeasure (((sphereMeasure 3).restrict K).withDensity (fun X => ENNReal.ofReal (projNorm E X))) :=
    h1 ((sphereMeasure 3).restrict K) (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure 3))
  haveI : IsFiniteMeasure (((rimMeasure 3 o a).restrict (K ∩ sphericalCapRim o a)).withDensity
      (fun X => ENNReal.ofReal (projNorm E X))) :=
    h1 ((rimMeasure 3 o a).restrict _) (ae_restrict_of_ae (ae_mem_unitSphere_rimMeasure o ho a))
  refine ⟨?_⟩
  unfold weightedCapMeasure
  simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩)

lemma sliceMeasure_isFiniteMeasure (o : EuclideanSpace ℝ (Fin 4))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) (a : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
    (e₁ e₂ : EuclideanSpace ℝ (Fin 4)) (K : Set (EuclideanSpace ℝ (Fin 4))) :
    IsFiniteMeasure (sliceMeasure o a E e₁ e₂ K) := by
  haveI := weightedCapMeasure_isFiniteMeasure o ho a E K
  unfold sliceMeasure
  exact Measure.isFiniteMeasure_map _ (angleInPlane e₁ e₂)

/-- Key pointwise identity for an orthonormal basis `(e₁, e₂)` of a 2-plane `E ⊂ ℝ^4`:
    `projNorm E X * cos (angleInPlane e₁ e₂ X) = ⟪X, e₁⟫` and
    `projNorm E X * sin (angleInPlane e₁ e₂ X) = ⟪X, e₂⟫` for ALL `X ∈ ℝ^4`! -/
lemma projNorm_mul_cos_sin_angleInPlane
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} (hE : Module.finrank ℝ E = 2)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (he₁E : e₁ ∈ E) (he₂E : e₂ ∈ E)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    (X : EuclideanSpace ℝ (Fin 4)) :
    projNorm E X * Real.cos (angleInPlane e₁ e₂ X) = ⟪X, e₁⟫_ℝ ∧
    projNorm E X * Real.sin (angleInPlane e₁ e₂ X) = ⟪X, e₂⟫_ℝ := by
  let z : ℂ := ⟨⟪X, e₁⟫_ℝ, ⟪X, e₂⟫_ℝ⟩
  have hnorm_z : ‖z‖ = projNorm E X := by
    let b := planeFrame hE e₁ e₂ he₁E he₂E he₁ he₂ h12
    -- `proj_E X = ⟪X, e₁⟫ • e₁ + ⟪X, e₂⟫ • e₂` since `{e₁, e₂}` is an orthonormal basis of `E`!
    let pE : EuclideanSpace ℝ (Fin 4) := ⟪X, e₁⟫_ℝ • e₁ + ⟪X, e₂⟫_ℝ • e₂
    have hpE_mem : pE ∈ E := E.add_mem (E.smul_mem _ he₁E) (E.smul_mem _ he₂E)
    have hX_sub : X - pE ∈ Eᗮ := by
      have hspan : Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin 4))) = E := by
        have hle : Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin 4))) ≤ E := by
          rw [Submodule.span_le]; intro y hy; rcases hy with rfl | rfl <;> assumption
        have ho2 : Orthonormal ℝ ![e₁, e₂] := ⟨fun i => by fin_cases i <;> assumption,
          fun i j hij => by
            fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact h12
            · rw [real_inner_comm]; exact h12
            · exact absurd rfl hij⟩
        have hfr : Module.finrank ℝ (Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin 4)))) = 2 := by
          have hrg : Set.range ![e₁, e₂] = ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin 4))) := by
            ext y; simp; tauto
          rw [← hrg, finrank_span_eq_card ho2.linearIndependent, Fintype.card_fin]
        exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, hE])
      rw [← hspan, Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.mem_span_pair] at hy
      rcases hy with ⟨c₁, c₂, rfl⟩
      have h1 : ⟪e₁, X - pE⟫_ℝ = 0 := by
        simp only [pE, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
          he₁, h12, real_inner_comm X e₁]
        ring
      have h2 : ⟪e₂, X - pE⟫_ℝ = 0 := by
        simp only [pE, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
          he₂, real_inner_comm e₁ e₂, h12, real_inner_comm X e₂]
        ring
      rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]
      simp
    have hproj_eq : (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin 4)) = pE := by
      have hdiff : (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin 4)) - pE ∈ E :=
        E.sub_mem (E.orthogonalProjectionOnto X).2 hpE_mem
      have hdiffO : (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin 4)) - pE ∈ Eᗮ := by
        have h1 : (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin 4)) - pE =
            (X - pE) - (X - (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin 4))) := by abel
        rw [h1]
        exact Eᗮ.sub_mem hX_sub (sub_proj_mem_orthogonal E X)
      have h0 : ⟪(E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin 4)) - pE,
          (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin 4)) - pE⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal E _).mp hdiffO _ hdiff
      rw [inner_self_eq_zero, sub_eq_zero] at h0
      exact h0
    have hsq_pE : ‖pE‖ ^ 2 = ⟪X, e₁⟫_ℝ ^ 2 + ⟪X, e₂⟫_ℝ ^ 2 := by
      simp only [pE]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₁, he₂, mul_one, mul_one, inner_smul_left, inner_smul_right, h12, sq_abs, sq_abs]
      simp
    have hsq_z : ‖z‖ ^ 2 = ⟪X, e₁⟫_ℝ ^ 2 + ⟪X, e₂⟫_ℝ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
    unfold projNorm
    rw [hproj_eq]
    nlinarith [norm_nonneg z, norm_nonneg pE]
  rw [← hnorm_z]
  unfold angleInPlane
  change ‖z‖ * Real.cos (Complex.arg z) = z.re ∧ ‖z‖ * Real.sin (Complex.arg z) = z.im
  by_cases hz : z = 0
  · simp [hz]
  · exact ⟨by rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)],
      by rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]⟩

/-- Integral against `weightedCapMeasure` expands cleanly into solid + rim integrals. -/
lemma integral_weightedCapMeasure {o : EuclideanSpace ℝ (Fin 4)}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    {g : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin 4)), |g X| ≤ C) :
    ∫ X, g X ∂(weightedCapMeasure o a E K) =
      (1 / (4 * Real.pi)) *
        (3 * (∫ X in K, projNorm E X * g X ∂(sphereMeasure 3)) +
         Real.cot a * (∫ X in K ∩ sphericalCapRim o a, projNorm E X * g X ∂(rimMeasure 3 o a))) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hcot : 0 ≤ Real.cot a := cot_nonneg_of_Ioc ha0 ha.le
  have hs_meas : Measurable (projNorm E) :=
    (continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).measurable
  have hint_wd : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 4))) [IsFiniteMeasure μ],
      (∀ᵐ X ∂μ, X ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) →
      Integrable g (μ.withDensity (fun X => ENNReal.ofReal (projNorm E X))) ∧
      ∫ X, g X ∂(μ.withDensity (fun X => ENNReal.ofReal (projNorm E X))) =
        ∫ X, projNorm E X * g X ∂μ := by
    intro μ _ hsupp
    have hle1 : ∀ᵐ X ∂μ, projNorm E X ≤ 1 := hsupp.mono fun X hX => by
      have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
      exact (projNorm_le_norm E X).trans hXn.le
    have hint_sg : Integrable (fun X => projNorm E X * g X) μ := by
      refine Integrable.mono' (integrable_const (max C 0))
        (hs_meas.mul hg_meas).aestronglyMeasurable ?_
      filter_upwards [hsupp, hle1] with X hX hX1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (projNorm_nonneg E X)]
      calc
        projNorm E X * |g X| ≤ 1 * max C 0 :=
          mul_le_mul hX1 ((hC X hX).trans (le_max_left C 0)) (abs_nonneg _) zero_le_one
        _ = max C 0 := one_mul _
    have hint_g : Integrable g (μ.withDensity (fun X => ENNReal.ofReal (projNorm E X))) := by
      change Integrable g (μ.withDensity (fun X => ((Real.toNNReal (projNorm E X) : ℝ≥0) : ℝ≥0∞)))
      rw [integrable_withDensity_iff_integrable_smul₀ hs_meas.real_toNNReal.aemeasurable]
      refine hint_sg.congr (Filter.Eventually.of_forall fun X => ?_)
      simp [NNReal.smul_def, Real.coe_toNNReal (projNorm E X) (projNorm_nonneg E X), smul_eq_mul]
    have heq : ∫ X, g X ∂(μ.withDensity (fun X => ENNReal.ofReal (projNorm E X))) =
        ∫ X, projNorm E X * g X ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul hs_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext X
      simp [ENNReal.toReal_ofReal (projNorm_nonneg E X), smul_eq_mul]
    exact ⟨hint_g, heq⟩
  obtain ⟨hi1, he1⟩ := hint_wd ((sphereMeasure 3).restrict K)
    (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure 3))
  obtain ⟨hi2, he2⟩ := hint_wd ((rimMeasure 3 o a).restrict (K ∩ sphericalCapRim o a))
    (ae_restrict_of_ae (ae_mem_unitSphere_rimMeasure o ho a))
  unfold weightedCapMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_add_measure (hi1.smul_measure ENNReal.ofReal_ne_top) (hi2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal hcot,
    smul_eq_mul, smul_eq_mul, he1, he2]

/-- Total mass of `sliceMeasure` equals `(1 / 4π) (3 ∫_K s dV + cot a ∫_A s dA)`. -/
lemma sliceMeasure_total_mass {o : EuclideanSpace ℝ (Fin 4)}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
    (e₁ e₂ : EuclideanSpace ℝ (Fin 4))
    (K : Set (EuclideanSpace ℝ (Fin 4))) :
    (sliceMeasure o a E e₁ e₂ K).real univ =
      (1 / (4 * Real.pi)) *
        (3 * (∫ X in K, projNorm E X ∂(sphereMeasure 3)) +
         Real.cot a * (∫ X in K ∩ sphericalCapRim o a, projNorm E X ∂(rimMeasure 3 o a))) := by
  have h1 : (sliceMeasure o a E e₁ e₂ K).real univ = ∫ _ : ℝ, (1 : ℝ) ∂(sliceMeasure o a E e₁ e₂ K) := by
    simp [integral_const]
  rw [h1, sliceMeasure, integral_map (angleInPlane_measurable e₁ e₂).aemeasurable aestronglyMeasurable_const,
    integral_weightedCapMeasure ho ha0 ha E K (g := fun _ => (1 : ℝ)) measurable_const
      ⟨1, fun _ _ => by norm_num⟩]
  simp

/-- Cosine and sine moments of `sliceMeasure` recover `(1 / 4π) ⟪Q(K), e₁⟫` and `(1 / 4π) ⟪Q(K), e₂⟫`. -/
lemma sliceMeasure_moments {o : EuclideanSpace ℝ (Fin 4)}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} (hE : Module.finrank ℝ E = 2)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (he₁E : e₁ ∈ E) (he₂E : e₂ ∈ E)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    (K : Set (EuclideanSpace ℝ (Fin 4))) :
    (∫ θ, Real.cos θ ∂(sliceMeasure o a E e₁ e₂ K) = (1 / (4 * Real.pi)) * ⟪QFunc o a K, e₁⟫_ℝ) ∧
    (∫ θ, Real.sin θ ∂(sliceMeasure o a E e₁ e₂ K) = (1 / (4 * Real.pi)) * ⟪QFunc o a K, e₂⟫_ℝ) := by
  have hintK : IntegrableOn (fun X : EuclideanSpace ℝ (Fin 4) => X) K (sphereMeasure 3) :=
    integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure 3) continuous_id.continuousOn K
  have hintA : IntegrableOn (fun X : EuclideanSpace ℝ (Fin 4) => X)
      (K ∩ sphericalCapRim o a) (rimMeasure 3 o a) :=
    integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho a) continuous_id.continuousOn _
  constructor
  · rw [sliceMeasure, integral_map (angleInPlane_measurable e₁ e₂).aemeasurable
      Real.continuous_cos.aestronglyMeasurable,
      integral_weightedCapMeasure ho ha0 ha E K
        (g := fun X => Real.cos (angleInPlane e₁ e₂ X))
        (Real.continuous_cos.measurable.comp (angleInPlane_measurable e₁ e₂))
        ⟨1, fun X _ => Real.abs_cos_le_one _⟩]
    have hpt : ∀ X, projNorm E X * Real.cos (angleInPlane e₁ e₂ X) = ⟪X, e₁⟫_ℝ :=
      fun X => (projNorm_mul_cos_sin_angleInPlane hE he₁E he₂E he₁ he₂ h12 X).1
    simp_rw [hpt]
    unfold QFunc
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_setIntegral_id hintK e₁,
      inner_setIntegral_id hintA e₁]
    simp
  · rw [sliceMeasure, integral_map (angleInPlane_measurable e₁ e₂).aemeasurable
      Real.continuous_sin.aestronglyMeasurable,
      integral_weightedCapMeasure ho ha0 ha E K
        (g := fun X => Real.sin (angleInPlane e₁ e₂ X))
        (Real.continuous_sin.measurable.comp (angleInPlane_measurable e₁ e₂))
        ⟨1, fun X _ => Real.abs_sin_le_one _⟩]
    have hpt : ∀ X, projNorm E X * Real.sin (angleInPlane e₁ e₂ X) = ⟪X, e₂⟫_ℝ :=
      fun X => (projNorm_mul_cos_sin_angleInPlane hE he₁E he₂E he₁ he₂ h12 X).2
    simp_rw [hpt]
    unfold QFunc
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_setIntegral_id hintK e₂,
      inner_setIntegral_id hintA e₂]
    simp

/-! ### Solid slice envelope bound via `lintegral_s3_toric_polar` + `s2_disk_second_moment` -/

/-- Exact 2-sphere slice integral for fixed `θ ∈ (-π, π)` and cap radius `r`:
    `sliceSolidInner b o θ r = ∫_{φ, β : X(θ, β, φ) ∈ B(o, r)} cos² β sin β dβ dφ`. -/
def sliceSolidInner (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (o : EuclideanSpace ℝ (Fin 4)) (θ r : ℝ) : ℝ :=
  (∫⁻ φ in Ioo (-Real.pi) Real.pi,
    ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) *
        (sphericalCap o r).indicator 1
          (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
      ∂volume ∂volume).toReal

/-- Express `∫_{B(o, r) ∩ θ⁻¹(S)} s(X) dV` as `∫ θ in S, sliceSolidInner b o θ r`
    for any measurable `S ⊆ Ioo (-π) π`! -/
lemma integral_cap_slice_eq_toric
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} (hE : Module.finrank ℝ E = 2)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (he₁E : e₁ ∈ E) (he₂E : e₂ ∈ E)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    (o : EuclideanSpace ℝ (Fin 4)) (r : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) (hSsub : S ⊆ Ioo (-Real.pi) Real.pi) :
    let b := planeFrame hE e₁ e₂ he₁E he₂E he₁ he₂ h12
    ∫ X in sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S, projNorm E X ∂(sphereMeasure 3) =
      ∫ θ in S, sliceSolidInner b o θ r ∂volume := by
  intro b
  have hb0 : b 0 = e₁ := by dsimp only [b, planeFrame]; simp
  have hb1 : b 1 = e₂ := by dsimp only [b, planeFrame]; simp
  have hcap_meas : MeasurableSet (sphericalCap o r) := by
    have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 4) | Real.cos r ≤ ⟪x, o⟫_ℝ} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet
  have hset_meas : MeasurableSet (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S) :=
    hcap_meas.inter (angleInPlane_measurable e₁ e₂ hS)
  have hint : IntegrableOn (projNorm E) (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S) (sphereMeasure 3) :=
    integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure 3)
      (continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).continuousOn _
  -- Rewrite via `lintegral` and `lintegral_s3_toric_polar b`!
  have hL : ENNReal.ofReal (∫ X in sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S, projNorm E X ∂(sphereMeasure 3)) =
      ∫⁻ X, (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S).indicator
        (fun X => ENNReal.ofReal (projNorm E X)) X ∂(sphereMeasure 3) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => norm_nonneg _),
      lintegral_indicator hset_meas]
  have hs_meas : Measurable (projNorm E) :=
    (continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).measurable
  rw [lintegral_s3_toric_polar b (hs_meas.ennreal_ofReal.indicator hset_meas)] at hL
  -- For `θ ∈ (-π, π)` and `β ∈ (0, π/2)`, `X = cos β • planeV e₁ e₂ θ + sin β • w(φ)` has
  -- `projNorm E X = cos β` and `angleInPlane e₁ e₂ X = θ`!
  have hpoint : ∀ θ ∈ Ioo (-Real.pi) Real.pi, ∀ φ ∈ Ioo (-Real.pi) Real.pi,
      ∀ β ∈ Ioo (0 : ℝ) (Real.pi / 2),
      let X := Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ
      projNorm E X = Real.cos β ∧ angleInPlane e₁ e₂ X = θ := by
    intro θ hθ φ _ β hβ X
    have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩
    have hb := orthonormal_iff_ite.mp b.orthonormal
    have hXe1 : ⟪X, e₁⟫_ℝ = Real.cos β * Real.cos θ := by
      rw [← hb0]
      simp [X, planeV, inner_add_left, inner_smul_left, hb]
    have hXe2 : ⟪X, e₂⟫_ℝ = Real.cos β * Real.sin θ := by
      rw [← hb1]
      simp [X, planeV, inner_add_left, inner_smul_left, hb]
    have hproj_eq : projNorm E X = Real.cos β := by
      have hcs := projNorm_mul_cos_sin_angleInPlane hE he₁E he₂E he₁ he₂ h12 X
      have hsq : projNorm E X ^ 2 = ⟪X, e₁⟫_ℝ ^ 2 + ⟪X, e₂⟫_ℝ ^ 2 := by
        have h1 := hcs.1; have h2 := hcs.2
        have htr := Real.cos_sq_add_sin_sq (angleInPlane e₁ e₂ X)
        calc
          projNorm E X ^ 2 = projNorm E X ^ 2 * (Real.cos (angleInPlane e₁ e₂ X) ^ 2 +
              Real.sin (angleInPlane e₁ e₂ X) ^ 2) := by rw [htr, mul_one]
          _ = (projNorm E X * Real.cos (angleInPlane e₁ e₂ X)) ^ 2 +
              (projNorm E X * Real.sin (angleInPlane e₁ e₂ X)) ^ 2 := by ring
          _ = ⟪X, e₁⟫_ℝ ^ 2 + ⟪X, e₂⟫_ℝ ^ 2 := by rw [h1, h2]
      rw [hXe1, hXe2] at hsq
      have hsq2 : projNorm E X ^ 2 = Real.cos β ^ 2 := by
        calc
          projNorm E X ^ 2 = Real.cos β ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by linarith
          _ = Real.cos β ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      nlinarith [projNorm_nonneg E X, hcos_pos]
    have hang : angleInPlane e₁ e₂ X = θ := by
      unfold angleInPlane
      rw [hXe1, hXe2]
      have hz : (⟨Real.cos β * Real.cos θ, Real.cos β * Real.sin θ⟩ : ℂ) =
          (Real.cos β : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
        rw [show Complex.cos (θ : ℂ) = (Real.cos θ : ℂ) from (Complex.ofReal_cos θ).symm,
          show Complex.sin (θ : ℂ) = (Real.sin θ : ℂ) from (Complex.ofReal_sin θ).symm]
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, mul_one, sub_zero, add_zero]
        · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero]
      rw [hz]
      exact Complex.arg_mul_cos_add_sin_mul_I hcos_pos ⟨hθ.1, hθ.2.le⟩
    exact ⟨hproj_eq, hang⟩
  -- Simplify the RHS of `hL` to `∫⁻ θ in S, ENNReal.ofReal (sliceSolidInner b o θ r)`!
  have hinner_lt : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      (∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) *
            (sphericalCap o r).indicator 1
              (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
          ∂volume ∂volume) ≠ ⊤ := by
    intro θ _
    have hle : (∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) *
            (sphericalCap o r).indicator 1
              (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
          ∂volume ∂volume) ≤
        ∫⁻ _ in Ioo (-Real.pi) Real.pi, ∫⁻ _ in Ioo (0 : ℝ) (Real.pi / 2), (1 : ℝ≥0∞) ∂volume ∂volume := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun φ _ => ?_)
      refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun β hβ => ?_)
      have h1 : Real.cos β ^ 2 * Real.sin β ≤ 1 := by
        have h1' : Real.cos β ^ 2 ≤ 1 := Real.cos_sq_le_one β
        have h2' : Real.sin β ≤ 1 := Real.sin_le_one β
        have h0 : 0 ≤ Real.sin β := (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).le
        nlinarith [sq_nonneg (Real.cos β)]
      have h2 : (sphericalCap o r).indicator (1 : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞)
          (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ≤ 1 := by
        by_cases hm : (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∈ sphericalCap o r
        · simp [indicator_of_mem hm]
        · simp [indicator_of_notMem hm]
      calc
        ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) * _ ≤ 1 * 1 :=
          mul_le_mul' (ENNReal.ofReal_le_one.mpr h1) h2
        _ = 1 := one_mul 1
    refine ne_of_lt (lt_of_le_of_lt hle ?_)
    simp [Real.volume_Ioo, ENNReal.mul_lt_top]
  have hR_eq :
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal (Real.cos β * Real.sin β) *
              (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S).indicator
                (fun X => ENNReal.ofReal (projNorm E X))
                (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
            ∂volume ∂volume ∂volume =
      ∫⁻ θ in S, ENNReal.ofReal (sliceSolidInner b o θ r) ∂volume := by
    have hcongr : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        (∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal (Real.cos β * Real.sin β) *
              (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S).indicator
                (fun X => ENNReal.ofReal (projNorm E X))
                (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
            ∂volume ∂volume) =
        S.indicator (fun θ => ENNReal.ofReal (sliceSolidInner b o θ r)) θ := by
      intro θ hθ
      by_cases hθS : θ ∈ S
      · rw [indicator_of_mem hθS, sliceSolidInner, ENNReal.ofReal_toReal (hinner_lt θ hθ)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
        refine setLIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
        obtain ⟨hp, ha⟩ := hpoint θ hθ φ hφ β hβ
        have hcos0 : 0 ≤ Real.cos β := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).le
        have hsin0 : 0 ≤ Real.sin β := (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).le
        by_cases hm : (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∈ sphericalCap o r
        · have hm2 : (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∈
              sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S := ⟨hm, by simp [ha, hθS]⟩
          rw [indicator_of_mem hm2, indicator_of_mem hm, Pi.one_apply, mul_one, hp,
            ← ENNReal.ofReal_mul (mul_nonneg hcos0 hsin0)]
          congr 1; ring
        · have hm2 : (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∉
              sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S := fun h => hm h.1
          rw [indicator_of_notMem hm2, indicator_of_notMem hm, mul_zero, mul_zero]
      · rw [indicator_of_notMem hθS]
        have hz : ∀ φ ∈ Ioo (-Real.pi) Real.pi,
            ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
              ENNReal.ofReal (Real.cos β * Real.sin β) *
                (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S).indicator
                  (fun X => ENNReal.ofReal (projNorm E X))
                  (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∂volume = 0 := by
          intro φ hφ
          have h0 : ∀ β ∈ Ioo (0 : ℝ) (Real.pi / 2),
              ENNReal.ofReal (Real.cos β * Real.sin β) *
                (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S).indicator
                  (fun X => ENNReal.ofReal (projNorm E X))
                  (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) = 0 := by
            intro β hβ
            obtain ⟨_, ha⟩ := hpoint θ hθ φ hφ β hβ
            have hm2 : (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∉
                sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' S := fun h => hθS (by simpa [ha] using h.2)
            rw [indicator_of_notMem hm2, mul_zero]
          rw [setLIntegral_congr_fun measurableSet_Ioo h0, lintegral_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioo hz, lintegral_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      setLIntegral_indicator hS, inter_eq_left.mpr hSsub]
  rw [hR_eq] at hL
  -- Now convert `∫⁻ θ in S, ofReal (sliceSolidInner b o θ r)` back to Bochner integral!
  have hmeas_inner : Measurable (fun θ => sliceSolidInner b o θ r) := by
    unfold sliceSolidInner
    refine Measurable.ennreal_toReal ?_
    have hm3 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (Real.cos p.2 ^ 2 * Real.sin p.2) *
          (sphericalCap o r).indicator 1
            (Real.cos p.2 • planeV (b 0) (b 1) p.1.1 + Real.sin p.2 • planeV (b 2) (b 3) p.1.2)) := by
      refine (((Real.continuous_cos.pow 2).mul Real.continuous_sin).measurable.comp measurable_snd |>.ennreal_ofReal).mul ?_
      refine (measurable_const.indicator hcap_meas).comp ?_
      have hc : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          Real.cos p.2 • planeV (b 0) (b 1) p.1.1 + Real.sin p.2 • planeV (b 2) (b 3) p.1.2) := by
        unfold planeV; fun_prop
      exact hc.measurable
    exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hm3)
  have hint_inner : IntegrableOn (fun θ => sliceSolidInner b o θ r) S volume := by
    have hS_lt : volume S < ⊤ :=
      lt_of_le_of_lt (measure_mono hSsub) (by simp [Real.volume_Ioo])
    refine Integrable.mono' (integrableOn_const (C := Real.pi ^ 2) hS_lt.ne)
      hmeas_inner.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem hS fun θ _ => ?_
    unfold sliceSolidInner
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : (∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) *
            (sphericalCap o r).indicator 1
              (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
          ∂volume ∂volume) ≤ ENNReal.ofReal (Real.pi ^ 2) := by
      have h1 : (∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) *
              (sphericalCap o r).indicator 1
                (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
            ∂volume ∂volume) ≤
          ∫⁻ _ in Ioo (-Real.pi) Real.pi, ∫⁻ _ in Ioo (0 : ℝ) (Real.pi / 2), (1 : ℝ≥0∞) ∂volume ∂volume := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun φ _ => ?_)
        refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun β hβ => ?_)
        have hb1' : Real.cos β ^ 2 * Real.sin β ≤ 1 := by
          have := Real.cos_sq_le_one β
          have := Real.sin_le_one β
          have h0 := (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).le
          nlinarith [sq_nonneg (Real.cos β)]
        have hb2' : (sphericalCap o r).indicator (1 : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞)
            (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ≤ 1 := by
          by_cases hm : (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∈ sphericalCap o r
          · simp [indicator_of_mem hm]
          · simp [indicator_of_notMem hm]
        calc
          ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) * _ ≤ 1 * 1 :=
            mul_le_mul' (ENNReal.ofReal_le_one.mpr hb1') hb2'
          _ = 1 := one_mul 1
      refine h1.trans ?_
      simp only [setLIntegral_one, setLIntegral_const, Real.volume_Ioo, sub_zero, sub_neg_eq_add]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
    exact (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hle)
  have hR_boch : ENNReal.ofReal (∫ θ in S, sliceSolidInner b o θ r ∂volume) =
      ∫⁻ θ in S, ENNReal.ofReal (sliceSolidInner b o θ r) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal hint_inner (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have heq_enn := hL.trans hR_boch.symm
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => ENNReal.toReal_nonneg)).mp heq_enn

/-- 2D circle polar integral on the unit circle `S(W0)` of a 2D subspace `W0 ⊂ ℝ^3`. -/
private lemma lintegral_toSphere_dim2
    (W0 : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (hrankW0 : Module.finrank ℝ W0 = 2)
    (bW0 : OrthonormalBasis (Fin 2) ℝ W0)
    (q : W0 → ℝ≥0∞) (hq : Measurable q) :
    ∫⁻ ξ : Metric.sphere (0 : W0) 1, q ξ.1 ∂(subspaceVolume W0).toSphere =
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, q (Real.cos φ • bW0 0 + Real.sin φ • bW0 1) ∂volume := by
  have : (subspaceVolume W0).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W0
  have hmpW0 : MeasurePreserving bW0.measurableEquiv (subspaceVolume W0) volume := by
    let : MeasureSpace W0 := ⟨subspaceVolume W0⟩
    have : (volume : Measure W0).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W0
    exact bW0.measurePreserving_measurableEquiv
  let F2 : W0 → ℝ≥0∞ := (Metric.ball (0 : W0) 1 \ {0}).indicator (fun y => q ((‖y‖)⁻¹ • y))
  have hF2m : Measurable F2 :=
    (hq.comp ((measurable_norm.inv).smul measurable_id)).indicator
      (measurableSet_ball.diff (measurableSet_singleton 0))
  have hc2 : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal t ∂volume = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
      have hpow : ∫ x in (0 : ℝ)..1, x ^ 1 = 1 / 2 := by rw [integral_pow]; norm_num
      simpa [pow_one] using congrArg ENNReal.ofReal hpow
    · exact continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ht.1.le
  have hc2_ne0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hc2_top : ENNReal.ofReal (1 / 2 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have : Nontrivial W0 := Module.nontrivial_of_finrank_pos (by rw [hrankW0]; omega)
  have hL : ∫⁻ y : W0, F2 y ∂(subspaceVolume W0) =
      ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ ξ : Metric.sphere (0 : W0) 1, q ξ.1 ∂(subspaceVolume W0).toSphere := by
    have h0 : ∫⁻ y : W0, F2 y ∂(subspaceVolume W0) =
        ∫⁻ y : ({(0 : W0)}ᶜ : Set W0), F2 y.1 ∂((subspaceVolume W0).comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F2, restrict_compl_singleton]
    rw [h0]
    have hmp := (subspaceVolume W0).measurePreserving_homeomorphUnitSphereProd
    have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun p : Metric.sphere (0 : W0) 1 × Ioi (0 : ℝ) => F2 ((homeomorphUnitSphereProd W0).symm p).1)
    have hsimp : (fun y : ({(0 : W0)}ᶜ : Set W0) =>
        F2 ((homeomorphUnitSphereProd W0).symm (homeomorphUnitSphereProd W0 y)).1) =
        fun y => F2 y.1 := by ext y; simp
    rw [hsimp] at hcomp; rw [hcomp]
    have hFm : Measurable (fun p : Metric.sphere (0 : W0) 1 × Ioi (0 : ℝ) =>
        F2 ((homeomorphUnitSphereProd W0).symm p).1) :=
      hF2m.comp (continuous_subtype_val.comp (homeomorphUnitSphereProd W0).symm.continuous).measurable
    rw [lintegral_prod _ hFm.aemeasurable, hrankW0]
    have hin : ∀ ξ : Metric.sphere (0 : W0) 1,
        ∫⁻ t : Ioi (0 : ℝ), F2 ((homeomorphUnitSphereProd W0).symm (ξ, t)).1 ∂Measure.volumeIoiPow (2 - 1) =
        ENNReal.ofReal (1 / 2 : ℝ) * q ξ.1 := by
      intro ξ
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀]
      · simp only [Pi.mul_apply]
        have hsy : (fun a : Ioi (0 : ℝ) => ENNReal.ofReal (a.1 ^ (2 - 1)) *
            F2 ((homeomorphUnitSphereProd W0).symm (ξ, a)).1) =
            fun a : Ioi (0 : ℝ) => ENNReal.ofReal a.1 * F2 (a.1 • ξ.1) := by ext a; simp
        rw [hsy, lintegral_subtype_comap measurableSet_Ioi (fun t : ℝ => ENNReal.ofReal t * F2 (t • ξ.1))]
        have hrew : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * F2 (t • ξ.1) ∂volume =
            ∫⁻ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal t * q ξ.1) t ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have htpos : 0 < t := ht
          have hnorm : ‖t • ξ.1‖ = t := by
            rw [norm_smul, Real.norm_of_nonneg htpos.le, mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
          by_cases ht1 : t < 1
          · have hmem : t • ξ.1 ∈ Metric.ball (0 : W0) 1 \ {0} := by
              refine ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact ht1, ?_⟩
              intro h0; have := congrArg norm (mem_singleton_iff.mp h0); rw [hnorm, norm_zero] at this; linarith
            have hunit : (‖t • ξ.1‖)⁻¹ • (t • ξ.1) = ξ.1 := by
              rw [hnorm, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
            show ENNReal.ofReal t * (Metric.ball 0 1 \ {0}).indicator (fun y => q ((‖y‖)⁻¹ • y)) (t • ξ.1) = _
            rw [indicator_of_mem hmem, hunit, indicator_of_mem (show t ∈ Ioo 0 1 from ⟨htpos, ht1⟩)]
          · have hnot : t • ξ.1 ∉ Metric.ball (0 : W0) 1 \ {0} := by
              intro hmem; have hb := hmem.1; rw [Metric.mem_ball, dist_zero_right, hnorm] at hb; exact ht1 hb
            show ENNReal.ofReal t * (Metric.ball 0 1 \ {0}).indicator (fun y => q ((‖y‖)⁻¹ • y)) (t • ξ.1) = _
            rw [indicator_of_notMem hnot, mul_zero, indicator_of_notMem (fun h : t ∈ Ioo 0 1 => ht1 h.2)]
        have hinter_r : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := inter_eq_left.mpr (fun _ hx => hx.1)
        rw [hrew, setLIntegral_indicator measurableSet_Ioo, hinter_r,
          lintegral_mul_const _ ENNReal.measurable_ofReal, hc2]
      · exact (measurable_subtype_coe.pow_const _).ennreal_ofReal.aemeasurable
      · exact (hFm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [hin]
    rw [lintegral_const_mul' _ _ hc2_top]
  have hR : ∫⁻ y : W0, F2 y ∂(subspaceVolume W0) =
      ENNReal.ofReal (1 / 2 : ℝ) *
        ∫⁻ φ in Ioo (-Real.pi) Real.pi, q (Real.cos φ • bW0 0 + Real.sin φ • bW0 1) ∂volume := by
    let e2m : ℝ × ℝ ≃ᵐ W0 :=
      (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm).trans
        ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).trans bW0.measurableEquiv.symm)
    have he2_mp : MeasurePreserving e2m volume (subspaceVolume W0) := by
      have m1 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm)
          volume volume := by
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
        exact (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_funUnique (Fin 1) ℝ).symm
      exact (((hmpW0.symm bW0.measurableEquiv).comp (PiLp.volume_preserving_toLp (Fin 2))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm).comp m1
    have he2_apply : ∀ p : ℝ × ℝ, e2m p = p.1 • bW0 0 + p.2 • bW0 1 := by
      intro p; apply bW0.repr.injective; ext i
      have h1 : bW0.repr (e2m p) = WithLp.toLp 2 (Fin.cons p.1 (fun _ : Fin 1 => p.2)) := by
        change bW0.repr (bW0.repr.symm (WithLp.toLp 2
          (Fin.insertNth (α := fun _ : Fin 2 => ℝ) 0 p.1 (fun _ => p.2)))) = _
        rw [bW0.repr.apply_symm_apply, Fin.insertNth_zero]; simp
      rw [h1, map_add, map_smul, map_smul, bW0.repr_self, bW0.repr_self]
      fin_cases i <;> simp [EuclideanSpace.single, Pi.single_apply]
    rw [← he2_mp.lintegral_comp_emb e2m.measurableEmbedding]
    simp_rw [he2_apply]
    rw [← lintegral_comp_polarCoord_symm]
    simp only [polarCoord_target, polarCoord_symm_apply]
    have hP2 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 • F2 ((p.1 * Real.cos p.2) • bW0 0 + (p.1 * Real.sin p.2) • bW0 1)) := by
      refine (measurable_fst.ennreal_ofReal).mul (hF2m.comp ?_)
      have hc : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2) • bW0 0 + (p.1 * Real.sin p.2) • bW0 1) := by fun_prop
      exact hc.measurable
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hP2.aemeasurable,
      lintegral_lintegral_swap hP2.aemeasurable, ← lintegral_const_mul' _ _ hc2_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    have hunit : ‖Real.cos φ • bW0 0 + Real.sin φ • bW0 1‖ = 1 := by
      rw [← bW0.repr.norm_map, map_add, map_smul, map_smul, bW0.repr_self, bW0.repr_self]
      have hsq : ‖Real.cos φ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.sin φ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, EuclideanSpace.single, Pi.single_apply, Real.cos_sq_add_sin_sq]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    have hrew : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal t • F2 ((t * Real.cos φ) • bW0 0 + (t * Real.sin φ) • bW0 1) ∂volume =
        ∫⁻ t in Ioi (0 : ℝ),
          (Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal t * q (Real.cos φ • bW0 0 + Real.sin φ • bW0 1)) t ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htpos : 0 < t := ht
      have hvec : (t * Real.cos φ) • bW0 0 + (t * Real.sin φ) • bW0 1 =
          t • (Real.cos φ • bW0 0 + Real.sin φ • bW0 1) := by rw [smul_add, smul_smul, smul_smul]
      rw [hvec, smul_eq_mul]
      have hnorm : ‖t • (Real.cos φ • bW0 0 + Real.sin φ • bW0 1)‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg htpos.le, hunit, mul_one]
      by_cases ht1 : t < 1
      · have hmem : t • (Real.cos φ • bW0 0 + Real.sin φ • bW0 1) ∈ Metric.ball (0 : W0) 1 \ {0} := by
          refine ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact ht1, ?_⟩
          intro h0; have := congrArg norm (mem_singleton_iff.mp h0); rw [hnorm, norm_zero] at this; linarith
        have hscal : (‖t • (Real.cos φ • bW0 0 + Real.sin φ • bW0 1)‖)⁻¹ •
            (t • (Real.cos φ • bW0 0 + Real.sin φ • bW0 1)) = Real.cos φ • bW0 0 + Real.sin φ • bW0 1 := by
          rw [hnorm, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
        show ENNReal.ofReal t * (Metric.ball 0 1 \ {0}).indicator (fun y => q ((‖y‖)⁻¹ • y)) _ = _
        rw [indicator_of_mem hmem, hscal, indicator_of_mem (show t ∈ Ioo 0 1 from ⟨htpos, ht1⟩)]
      · have hnot : t • (Real.cos φ • bW0 0 + Real.sin φ • bW0 1) ∉ Metric.ball (0 : W0) 1 \ {0} := by
          intro hmem; have hb := hmem.1; rw [Metric.mem_ball, dist_zero_right, hnorm] at hb; exact ht1 hb
        show ENNReal.ofReal t * (Metric.ball 0 1 \ {0}).indicator (fun y => q ((‖y‖)⁻¹ • y)) _ = _
        rw [indicator_of_notMem hnot, mul_zero, indicator_of_notMem (fun h : t ∈ Ioo 0 1 => ht1 h.2)]
    have hinter_r : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := inter_eq_left.mpr (fun _ hx => hx.1)
    rw [hrew, setLIntegral_indicator measurableSet_Ioo, hinter_r,
      lintegral_mul_const _ ENNReal.measurable_ofReal, hc2]
  exact (ENNReal.mul_right_inj hc2_ne0 hc2_top).mp (hL.symm.trans hR)

/-- Second moment `∫_{P_r} ⟪y, e0⟫² dA₂` of a spherical cap on `S^2` equals `capSliceEnvelope`. -/
private lemma s2_cap_second_moment_eq_envelope
    {o e₁ e₂ : EuclideanSpace ℝ (Fin 4)} (θ : ℝ)
    {o3 e0 : EuclideanSpace ℝ (Fin 3)}
    (he0_unit : e0 ∈ unitSphere (EuclideanSpace ℝ (Fin 3)))
    (ho3_norm : ‖o3‖ = Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2))
    (ho3_e0 : ⟪o3, e0⟫_ℝ = ⟪planeV e₁ e₂ θ, o⟫_ℝ)
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.pi / 2) :
    ∫ y in {y ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) | Real.cos r ≤ ⟪y, o3⟫_ℝ},
      ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2) = capSliceEnvelope o e₁ e₂ θ r := by
  set cu : ℝ := Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2) with hcu_def
  have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith, hr⟩
  by_cases hcu : cu ≤ Real.cos r
  · have henv : capSliceEnvelope o e₁ e₂ θ r = 0 := by
      simp [capSliceEnvelope, ← hcu_def, hcu]
    rw [henv]
    have hsubsing : ({y ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) | Real.cos r ≤ ⟪y, o3⟫_ℝ}).Subsingleton := by
      intro y₁ hy₁ y₂ hy₂
      have hy1n : ‖y₁‖ = 1 := by simpa [unitSphere] using hy₁.1
      have hy2n : ‖y₂‖ = 1 := by simpa [unitSphere] using hy₂.1
      have h1 : ⟪y₁, o3⟫_ℝ ≤ cu := by
        rw [← ho3_norm]
        exact (real_inner_le_norm y₁ o3).trans (by rw [hy1n, one_mul])
      have h2 : ⟪y₂, o3⟫_ℝ ≤ cu := by
        rw [← ho3_norm]
        exact (real_inner_le_norm y₂ o3).trans (by rw [hy2n, one_mul])
      have heq_cu : cu = Real.cos r := le_antisymm hcu (hy₁.2.trans h1)
      have h1_eq : ⟪y₁, o3⟫_ℝ = ‖o3‖ := by rw [ho3_norm]; linarith [hy₁.2]
      have h2_eq : ⟪y₂, o3⟫_ℝ = ‖o3‖ := by rw [ho3_norm]; linarith [hy₂.2]
      have ho3_pos : 0 < ‖o3‖ := by rw [ho3_norm, heq_cu]; exact hcos_pos
      have hsq1 : ‖‖o3‖ • y₁ - o3‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ho3_pos.le, hy1n, mul_one,
          inner_smul_left, RCLike.conj_to_real, h1_eq]; ring
      have hsq2 : ‖‖o3‖ • y₂ - o3‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ho3_pos.le, hy2n, mul_one,
          inner_smul_left, RCLike.conj_to_real, h2_eq]; ring
      have hy1_eq : ‖o3‖ • y₁ = o3 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq1))
      have hy2_eq : ‖o3‖ • y₂ = o3 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq2))
      exact smul_right_injective _ ho3_pos.ne' (hy1_eq.trans hy2_eq.symm)
    have hmeas0 : sphereMeasure 2 {y ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) | Real.cos r ≤ ⟪y, o3⟫_ℝ} = 0 := by
      rcases hsubsing.eq_empty_or_singleton with hempty | ⟨y₀, hy₀⟩
      · rw [hempty, measure_empty]
      · rw [hy₀]
        have hne_top : Submodule.span ℝ ({y₀} : Set (EuclideanSpace ℝ (Fin 3))) ≠ ⊤ := by
          intro htop
          have h1 := finrank_span_le_card (R := ℝ) ({y₀} : Set (EuclideanSpace ℝ (Fin 3)))
          rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
          simp at h1
        exact measure_mono_null
          (show ({y₀} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
            (Submodule.span ℝ ({y₀} : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) from
            singleton_subset_iff.mpr (Submodule.subset_span rfl))
          (sphereMeasure_submodule_eq_zero (d := 2) _ hne_top)
    rw [setIntegral_measure_zero _ hmeas0]
  · push Not at hcu
    have hcu_pos : 0 < cu := lt_trans hcos_pos hcu
    let oHat : EuclideanSpace ℝ (Fin 3) := cu⁻¹ • o3
    have hoHat : oHat ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) := by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hcu_pos.le), ho3_norm, inv_mul_cancel₀ hcu_pos.ne']
    let h_ang : ℝ := Real.arccos (Real.cos r / cu)
    have ht_mem : Real.cos r / cu ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [div_nonneg hcos_pos.le hcu_pos.le], (div_le_one hcu_pos).mpr hcu.le⟩
    have hh0 : 0 ≤ h_ang := Real.arccos_nonneg _
    have hh : h_ang ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (div_nonneg hcos_pos.le hcu_pos.le)
    have hcos_h : Real.cos h_ang = Real.cos r / cu := Real.cos_arccos ht_mem.1 ht_mem.2
    have hset_eq : {y ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) | Real.cos r ≤ ⟪y, o3⟫_ℝ} =
        sphericalCap oHat h_ang := by
      ext y
      simp only [sphericalCap, mem_ofPred_eq, hcos_h, oHat, inner_smul_right]
      constructor
      · rintro ⟨hy, hle⟩
        refine ⟨hy, ?_⟩
        rw [div_le_iff₀ hcu_pos, inv_mul_eq_div, mul_comm, mul_div_cancel₀ _ hcu_pos.ne']
        exact hle
      · rintro ⟨hy, hle⟩
        refine ⟨hy, ?_⟩
        rw [div_le_iff₀ hcu_pos, inv_mul_eq_div, mul_comm, mul_div_cancel₀ _ hcu_pos.ne'] at hle
        exact hle
    rw [hset_eq, s2_disk_second_moment hoHat he0_unit hh0 hh, hcos_h]
    have hoHat_e0 : ⟪oHat, e0⟫_ℝ = ⟪planeV e₁ e₂ θ, o⟫_ℝ / cu := by
      simp only [oHat, inner_smul_left, RCLike.conj_to_real, ho3_e0, inv_mul_eq_div]
    rw [hoHat_e0]
    simp [capSliceEnvelope, ← hcu_def, not_le.mpr hcu]

/-- Comparing `sliceSolidInner b o θ r` with our exact 2-sphere disk moment `capSliceEnvelope`:
    both `sliceSolidInner b o θ r ≤ capSliceEnvelope o e₁ e₂ θ r` AND
    `0 ≤ sliceSolidInner b o θ r₂ - sliceSolidInner b o θ r₁ ≤ capSliceEnvelope o e₁ e₂ θ r₂ - capSliceEnvelope o e₁ e₂ θ r₁`
    for `0 < r₁ ≤ r₂ < π/2`! -/
lemma sliceSolidInner_le_and_diff_le
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} (hE : Module.finrank ℝ E = 2)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (he₁E : e₁ ∈ E) (he₂E : e₂ ∈ E)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    (θ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr12 : r₁ ≤ r₂) (hr₂ : r₂ < Real.pi / 2) :
    let b := planeFrame hE e₁ e₂ he₁E he₂E he₁ he₂ h12
    sliceSolidInner b o θ r₁ ≤ capSliceEnvelope o e₁ e₂ θ r₁ ∧
    0 ≤ sliceSolidInner b o θ r₂ - sliceSolidInner b o θ r₁ ∧
    sliceSolidInner b o θ r₂ - sliceSolidInner b o θ r₁ ≤
      capSliceEnvelope o e₁ e₂ θ r₂ - capSliceEnvelope o e₁ e₂ θ r₁ := by
  intro b
  have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hb0 : b 0 = e₁ := by dsimp only [b, planeFrame]; simp
  have hb1 : b 1 = e₂ := by dsimp only [b, planeFrame]; simp
  have hb := orthonormal_iff_ite.mp b.orthonormal
  -- Define the isometric embedding `ι : ℝ^3 → ℝ^4` onto `u(θ)^⊥` sending
  -- `e₀ ↦ planeV e₁ e₂ θ`, `e₁' ↦ b 2`, `e₂' ↦ b 3`!
  let vθ : EuclideanSpace ℝ (Fin 4) := planeV e₁ e₂ θ
  let uθ : EuclideanSpace ℝ (Fin 4) := planeU e₁ e₂ θ
  have hvθ_norm : ‖vθ‖ = 1 := planeV_norm he₁ he₂ h12 θ
  have huθ_norm : ‖uθ‖ = 1 := planeU_norm he₁ he₂ h12 θ
  have hvu_orth : ⟪vθ, uθ⟫_ℝ = 0 := planeV_inner_planeU he₁ he₂ h12 θ
  have hb2_norm : ‖b 2‖ = 1 := b.orthonormal.1 2
  have hb3_norm : ‖b 3‖ = 1 := b.orthonormal.1 3
  have hb23 : ⟪b 2, b 3⟫_ℝ = 0 := by simpa using hb 2 3
  have hv2 : ⟪vθ, b 2⟫_ℝ = 0 := by
    simp only [vθ, planeV, inner_add_left, inner_smul_left]
    rw [← hb0, ← hb1]; simp [show ⟪b 0, b 2⟫_ℝ = 0 by simpa using hb 0 2,
      show ⟪b 1, b 2⟫_ℝ = 0 by simpa using hb 1 2]
  have hv3 : ⟪vθ, b 3⟫_ℝ = 0 := by
    simp only [vθ, planeV, inner_add_left, inner_smul_left]
    rw [← hb0, ← hb1]; simp [show ⟪b 0, b 3⟫_ℝ = 0 by simpa using hb 0 3,
      show ⟪b 1, b 3⟫_ℝ = 0 by simpa using hb 1 3]
  have hu2 : ⟪uθ, b 2⟫_ℝ = 0 := by
    simp only [uθ, planeU, inner_add_left, inner_smul_left]
    rw [← hb0, ← hb1]; simp [show ⟪b 0, b 2⟫_ℝ = 0 by simpa using hb 0 2,
      show ⟪b 1, b 2⟫_ℝ = 0 by simpa using hb 1 2]
  have hu3 : ⟪uθ, b 3⟫_ℝ = 0 := by
    simp only [uθ, planeU, inner_add_left, inner_smul_left]
    rw [← hb0, ← hb1]; simp [show ⟪b 0, b 3⟫_ℝ = 0 by simpa using hb 0 3,
      show ⟪b 1, b 3⟫_ℝ = 0 by simpa using hb 1 3]
  -- Define `o3 : ℝ^3` with coordinates `(⟪vθ, o⟫, ⟪b 2, o⟫, ⟪b 3, o⟫)` and `e0 : ℝ^3 := (1, 0, 0)`!
  let o3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![⟪vθ, o⟫_ℝ, ⟪b 2, o⟫_ℝ, ⟪b 3, o⟫_ℝ]
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  have he0_unit : e0 ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) := by
    rw [unitSphere, mem_sphere_zero_iff_norm]
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e0, Fin.sum_univ_three]
    nlinarith [norm_nonneg e0]
  -- Compute `‖o3‖ = √(1 - ⟪uθ, o⟫²)` (`= cu`)!
  let cu : ℝ := Real.sqrt (1 - ⟪uθ, o⟫_ℝ ^ 2)
  have ho3_norm : ‖o3‖ = cu := by
    -- `{vθ, uθ, b 2, b 3}` is an orthonormal basis of `ℝ^4`!
    have horth4 : Orthonormal ℝ ![vθ, uθ, b 2, b 3] := by
      refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hvu_orth
      · exact hv2
      · exact hv3
      · rw [real_inner_comm]; exact hvu_orth
      · exact absurd rfl hij
      · exact hu2
      · exact hu3
      · rw [real_inner_comm]; exact hv2
      · rw [real_inner_comm]; exact hu2
      · exact absurd rfl hij
      · exact hb23
      · rw [real_inner_comm]; exact hv3
      · rw [real_inner_comm]; exact hu3
      · rw [real_inner_comm]; exact hb23
      · exact absurd rfl hij
    have hparseval : ⟪vθ, o⟫_ℝ ^ 2 + ⟪uθ, o⟫_ℝ ^ 2 + ⟪b 2, o⟫_ℝ ^ 2 + ⟪b 3, o⟫_ℝ ^ 2 = 1 := by
      -- Since `dim ℝ^4 = 4`, `![vθ, uθ, b 2, b 3]` is an orthonormal basis of `ℝ^4`!
      have hspan : Submodule.span ℝ (Set.range ![vθ, uθ, b 2, b 3]) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card horth4.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
      have hbot : (Submodule.span ℝ (Set.range ![vθ, uθ, b 2, b 3]))ᗮ = ⊥ := by
        rw [hspan, Submodule.top_orthogonal_eq_bot]
      let b4 := OrthonormalBasis.mkOfOrthogonalEqBot horth4 hbot
      have hp : ‖b4.repr o‖ ^ 2 = ‖o‖ ^ 2 := by rw [b4.repr.norm_map]
      rw [ho_norm, one_pow, EuclideanSpace.norm_sq_eq] at hp
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, b4.repr_apply_apply] at hp
      have h0 : b4 0 = vθ := by simp [b4]
      have h1 : b4 1 = uθ := by simp [b4]
      have h2 : b4 2 = b 2 := by simp [b4]
      have h3 : b4 3 = b 3 := by simp [b4]
      rw [h0, h1, h2, h3] at hp
      linarith
    have hsq3 : ‖o3‖ ^ 2 = 1 - ⟪uθ, o⟫_ℝ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, o3, Real.norm_eq_abs, sq_abs]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg o3), hsq3]
  -- Key polar identity on `S^2` around `e0`:
  -- For ANY measurable `P : Set (EuclideanSpace ℝ (Fin 3))` (`P ⊆ unitSphere`):
  -- `∫⁻ φ ∈ (-π, π), ∫⁻ β ∈ (0, π/2), ofReal (cos² β sin β) * P.indicator 1 (cos β • e0 + sin β • (cos φ • e1' + sin φ • e2'))`
  -- `= ∫⁻ y in P ∩ {y | 0 < ⟪y, e0⟫}, ofReal (⟪y, e0⟫²) ∂(sphereMeasure 2)`!
  have hs2_bridge : ∀ (r : ℝ),
      let P_r : Set (EuclideanSpace ℝ (Fin 3)) :=
        {y ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) | Real.cos r ≤ ⟪y, o3⟫_ℝ}
      sliceSolidInner b o θ r =
        ∫ y in P_r ∩ {y : EuclideanSpace ℝ (Fin 3) | 0 < ⟪y, e0⟫_ℝ}, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2) := by
    intro r P_r
    have hP_meas : MeasurableSet P_r := by
      have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 3) | Real.cos r ≤ ⟪y, o3⟫_ℝ} :=
        isClosed_le continuous_const (continuous_id.inner continuous_const)
      exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet
    have hpos_meas : MeasurableSet {y : EuclideanSpace ℝ (Fin 3) | 0 < ⟪y, e0⟫_ℝ} :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
    have hint_rhs : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) => ⟪y, e0⟫_ℝ ^ 2)
        (P_r ∩ {y | 0 < ⟪y, e0⟫_ℝ}) (sphereMeasure 2) :=
      integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure 2)
        ((continuous_id.inner continuous_const).continuousOn.pow 2) _
    -- Compute `ENNReal.ofReal (RHS)` via `lintegral_sphereMeasure_polar (d := 2)` around `e0`!
    have hRHS_enn : ENNReal.ofReal
        (∫ y in P_r ∩ {y : EuclideanSpace ℝ (Fin 3) | 0 < ⟪y, e0⟫_ℝ}, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2)) =
        ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) *
              (sphericalCap o r).indicator 1
                (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
            ∂volume ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_rhs (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        ← lintegral_indicator (hP_meas.inter hpos_meas)]
      have hgm : Measurable ((P_r ∩ {y | 0 < ⟪y, e0⟫_ℝ}).indicator
          (fun y : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (⟪y, e0⟫_ℝ ^ 2))) :=
        (((continuous_id.inner continuous_const).pow 2).measurable.ennreal_ofReal).indicator
          (hP_meas.inter hpos_meas)
      rw [lintegral_sphereMeasure_polar (d := 2) (by omega) e0 he0_unit hgm]
      -- Parameterize `S(e0^⊥)` by `φ ∈ (-π, π)` using `e1' = (0, 1, 0), e2' = (0, 0, 1)`!
      let W0 := (Submodule.span ℝ ({e0} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ
      have : (subspaceVolume W0).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W0
      let e1' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (1 : ℝ), 0]
      let e2' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, (1 : ℝ)]
      have he1'_W : e1' ∈ W0 := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        simp [EuclideanSpace.inner_eq_star_dotProduct, e1', e0, Fin.sum_univ_three]
      have he2'_W : e2' ∈ W0 := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        simp [EuclideanSpace.inner_eq_star_dotProduct, e2', e0, Fin.sum_univ_three]
      -- Build the explicit orthonormal basis `bW0 : Fin 2 → W0` = `![⟨e1', _⟩, ⟨e2', _⟩]`!
      have horthW0 : Orthonormal ℝ (![(⟨e1', he1'_W⟩ : W0), ⟨e2', he2'_W⟩]) := by
        refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · fin_cases i
          · change ‖e1'‖ = 1
            have : ‖e1'‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e1', Fin.sum_univ_three]
            nlinarith [norm_nonneg e1']
          · change ‖e2'‖ = 1
            have : ‖e2'‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e2', Fin.sum_univ_three]
            nlinarith [norm_nonneg e2']
        · fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · change ⟪e1', e2'⟫_ℝ = 0
            simp [EuclideanSpace.inner_eq_star_dotProduct, e1', e2', Fin.sum_univ_three]
          · change ⟪e2', e1'⟫_ℝ = 0
            simp [EuclideanSpace.inner_eq_star_dotProduct, e1', e2', Fin.sum_univ_three]
          · exact absurd rfl hij
      have hrankW0 : Module.finrank ℝ W0 = 2 := finrank_ortho_unit e0 he0_unit
      have hbotW0 : (Submodule.span ℝ (Set.range ![(⟨e1', he1'_W⟩ : W0), ⟨e2', he2'_W⟩]))ᗮ = ⊥ := by
        have htop : Submodule.span ℝ (Set.range ![(⟨e1', he1'_W⟩ : W0), ⟨e2', he2'_W⟩]) = ⊤ := by
          refine Submodule.eq_top_of_finrank_eq ?_
          rw [finrank_span_eq_card horthW0.linearIndependent, Fintype.card_fin, hrankW0]
        rw [htop, Submodule.top_orthogonal_eq_bot]
      let bW0 : OrthonormalBasis (Fin 2) ℝ W0 := OrthonormalBasis.mkOfOrthogonalEqBot horthW0 hbotW0
      have hbW0_0 : (bW0 0 : EuclideanSpace ℝ (Fin 3)) = e1' := by simp [bW0]
      have hbW0_1 : (bW0 1 : EuclideanSpace ℝ (Fin 3)) = e2' := by simp [bW0]
      have hcirc : ∀ (q : W0 → ℝ≥0∞), Measurable q →
          ∫⁻ ξ : Metric.sphere (0 : W0) 1, q ξ.1 ∂(subspaceVolume W0).toSphere =
          ∫⁻ φ in Ioo (-Real.pi) Real.pi, q (Real.cos φ • bW0 0 + Real.sin φ • bW0 1) ∂volume :=
        lintegral_toSphere_dim2 W0 hrankW0 bW0
      have hqm : Measurable (fun y : W0 =>
          ∫⁻ β in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal (Real.sin β ^ (2 - 1)) *
              (P_r ∩ {z | 0 < ⟪z, e0⟫_ℝ}).indicator
                (fun z => ENNReal.ofReal (⟪z, e0⟫_ℝ ^ 2))
                (Real.cos β • e0 + Real.sin β • (y : EuclideanSpace ℝ (Fin 3))) ∂volume) :=
        Measurable.lintegral_prod_right'
          (f := fun p : W0 × ℝ =>
            ENNReal.ofReal (Real.sin p.2 ^ (2 - 1)) *
              (P_r ∩ {z | 0 < ⟪z, e0⟫_ℝ}).indicator
                (fun z => ENNReal.ofReal (⟪z, e0⟫_ℝ ^ 2))
                (Real.cos p.2 • e0 + Real.sin p.2 • (p.1 : EuclideanSpace ℝ (Fin 3))))
          (by
            refine (((Real.continuous_sin.pow (2 - 1)).measurable.comp measurable_snd).ennreal_ofReal).mul ?_
            refine hgm.comp ?_
            have hc : Continuous (fun p : W0 × ℝ =>
                Real.cos p.2 • e0 + Real.sin p.2 • (p.1 : EuclideanSpace ℝ (Fin 3))) := by fun_prop
            exact hc.measurable)
      rw [hcirc _ hqm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      -- Restrict `β ∈ Ioo 0 π` to `β ∈ Ioo 0 (π/2)` using `0 < ⟪y, e0⟫ = cos β`, and match `P_r` with `sphericalCap o r`!
      have hsub_β : Ioo (0 : ℝ) (Real.pi / 2) ⊆ Ioo (0 : ℝ) Real.pi :=
        fun β hβ => ⟨hβ.1, by linarith [hβ.2, Real.pi_pos]⟩
      have hcongr_β : ∀ β ∈ Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin β ^ (2 - 1)) *
            (P_r ∩ {z | 0 < ⟪z, e0⟫_ℝ}).indicator
              (fun z => ENNReal.ofReal (⟪z, e0⟫_ℝ ^ 2))
              (Real.cos β • e0 + Real.sin β • ((Real.cos φ • bW0 0 + Real.sin φ • bW0 1 : W0) : EuclideanSpace ℝ (Fin 3))) =
          (Ioo (0 : ℝ) (Real.pi / 2)).indicator (fun β =>
            ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) *
              (sphericalCap o r).indicator 1
                (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)) β := by
        intro β hβ
        let y3 : EuclideanSpace ℝ (Fin 3) :=
          Real.cos β • e0 + Real.sin β • ((Real.cos φ • bW0 0 + Real.sin φ • bW0 1 : W0) : EuclideanSpace ℝ (Fin 3))
        let x4 : EuclideanSpace ℝ (Fin 4) :=
          Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ
        have hy3_eq : y3 = WithLp.toLp 2 ![Real.cos β, Real.sin β * Real.cos φ, Real.sin β * Real.sin φ] := by
          ext i
          simp only [y3, Submodule.coe_add, Submodule.coe_smul, hbW0_0, hbW0_1]
          fin_cases i <;> simp [e0, e1', e2']
        have hy3_e0 : ⟪y3, e0⟫_ℝ = Real.cos β := by
          rw [hy3_eq]
          simp [EuclideanSpace.inner_eq_star_dotProduct, e0, Fin.sum_univ_three]
        have hy3_norm : ‖y3‖ = 1 := by
          have hsq : ‖y3‖ ^ 2 = 1 := by
            rw [hy3_eq, EuclideanSpace.norm_sq_eq]
            simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
            have h1 := Real.cos_sq_add_sin_sq φ
            have h2 := Real.cos_sq_add_sin_sq β
            nlinarith
          rw [← Real.sqrt_sq (norm_nonneg y3), hsq, Real.sqrt_one]
        have hx4_norm : ‖x4‖ = 1 := by
          have hw_n : ‖planeV (b 2) (b 3) φ‖ = 1 := planeV_norm hb2_norm hb3_norm hb23 φ
          have hvw_o : ⟪planeV (b 0) (b 1) θ, planeV (b 2) (b 3) φ⟫_ℝ = 0 := by
            rw [hb0, hb1]
            show ⟪vθ, Real.cos φ • b 2 + Real.sin φ • b 3⟫_ℝ = 0
            rw [inner_add_right, inner_smul_right, inner_smul_right, hv2, hv3]; simp
          have hsq : ‖x4‖ ^ 2 = 1 := by
            simp only [x4]
            rw [norm_add_sq_real, norm_smul, norm_smul, show ‖planeV (b 0) (b 1) θ‖ = 1 by rw [hb0, hb1]; exact hvθ_norm,
              hw_n, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right, hvw_o]
            simp [Real.cos_sq_add_sin_sq]
          rw [← Real.sqrt_sq (norm_nonneg x4), hsq, Real.sqrt_one]
        have hdot_eq : ⟪y3, o3⟫_ℝ = ⟪x4, o⟫_ℝ := by
          have hL3 : ⟪y3, o3⟫_ℝ = Real.cos β * ⟪vθ, o⟫_ℝ +
              Real.sin β * Real.cos φ * ⟪b 2, o⟫_ℝ + Real.sin β * Real.sin φ * ⟪b 3, o⟫_ℝ := by
            rw [hy3_eq, EuclideanSpace.inner_eq_star_dotProduct]
            simp [o3, Fin.sum_univ_three, dotProduct]
            ring
          have hR4 : ⟪x4, o⟫_ℝ = Real.cos β * ⟪vθ, o⟫_ℝ +
              Real.sin β * (Real.cos φ * ⟪b 2, o⟫_ℝ + Real.sin φ * ⟪b 3, o⟫_ℝ) := by
            have hxw : x4 = Real.cos β • vθ + Real.sin β • (Real.cos φ • b 2 + Real.sin φ • b 3) := by
              simp only [x4, vθ, planeV, hb0, hb1]
            rw [hxw, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
              real_inner_smul_left, real_inner_smul_left]
          rw [hL3, hR4]; ring
        by_cases hβhalf : β ∈ Ioo (0 : ℝ) (Real.pi / 2)
        · have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [hβhalf.1, Real.pi_pos], hβhalf.2⟩
          have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
          rw [indicator_of_mem hβhalf]
          have hiff : y3 ∈ P_r ∩ {z | 0 < ⟪z, e0⟫_ℝ} ↔ x4 ∈ sphericalCap o r := by
            simp only [mem_inter_iff, P_r, sphericalCap, unitSphere, mem_ofPred_eq,
              mem_sphere_zero_iff_norm, hy3_norm, hx4_norm, hy3_e0, hcos_pos, hdot_eq, true_and, and_true]
          by_cases hx : x4 ∈ sphericalCap o r
          · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx, Pi.one_apply, mul_one,
              hy3_e0, show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← ENNReal.ofReal_mul hsin_pos.le, mul_comm]
          · rw [indicator_of_notMem (fun h => hx (hiff.mp h)), indicator_of_notMem hx, mul_zero, mul_zero]
        · rw [indicator_of_notMem hβhalf]
          have hcos_le : Real.cos β ≤ 0 := by
            have hge : Real.pi / 2 ≤ β := by
              by_contra hlt; push Not at hlt; exact hβhalf ⟨hβ.1, hlt⟩
            exact Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hβ.2, Real.pi_pos])
          have hnot : y3 ∉ P_r ∩ {z | 0 < ⟪z, e0⟫_ℝ} := by
            intro h; have : 0 < Real.cos β := by simpa [hy3_e0] using h.2
            linarith
          rw [indicator_of_notMem hnot, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_β,
        setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr hsub_β]
    unfold sliceSolidInner
    rw [← hRHS_enn, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  -- Now apply `hs2_bridge` to `r₁` and `r₂`, and bound `P_{r₁}` and `P_{r₂} \ P_{r₁}` by `s2_disk_second_moment`!
  rw [hs2_bridge r₁, hs2_bridge r₂]
  let P1 : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) | Real.cos r₁ ≤ ⟪y, o3⟫_ℝ}
  let P2 : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) | Real.cos r₂ ≤ ⟪y, o3⟫_ℝ}
  let Hpos : Set (EuclideanSpace ℝ (Fin 3)) := {y | 0 < ⟪y, e0⟫_ℝ}
  have hcos_le : Real.cos r₂ ≤ Real.cos r₁ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hr₁.le, by linarith⟩ ⟨by linarith, by linarith⟩ hr12
  have hP12 : P1 ⊆ P2 := fun y hy => ⟨hy.1, hcos_le.trans hy.2⟩
  have hP1_meas : MeasurableSet P1 := by
    have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 3) | Real.cos r₁ ≤ ⟪y, o3⟫_ℝ} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet
  have hP2_meas : MeasurableSet P2 := by
    have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 3) | Real.cos r₂ ≤ ⟪y, o3⟫_ℝ} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet
  have hH_meas : MeasurableSet Hpos :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hint_fn : ∀ S, IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) => ⟪y, e0⟫_ℝ ^ 2) S (sphereMeasure 2) :=
    fun S => integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure 2)
      ((continuous_id.inner continuous_const).continuousOn.pow 2) S
  -- Evaluate `∫_{P_r} ⟪y, e0⟫² dA₂ = capSliceEnvelope o e₁ e₂ θ r` for any `0 < r < π/2`!
  have hPr_eq : ∀ {r : ℝ}, 0 < r → r < Real.pi / 2 →
      ∫ y in {y ∈ unitSphere (EuclideanSpace ℝ (Fin 3)) | Real.cos r ≤ ⟪y, o3⟫_ℝ},
        ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2) = capSliceEnvelope o e₁ e₂ θ r := fun hr0 hr =>
    s2_cap_second_moment_eq_envelope θ he0_unit ho3_norm
      (by simp [EuclideanSpace.inner_eq_star_dotProduct, o3, e0, Fin.sum_univ_three, vθ]) hr0 hr
  have h1_le : ∫ y in P1 ∩ Hpos, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2) ≤
      ∫ y in P1, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2) :=
    setIntegral_mono_set (hint_fn P1) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall inter_subset_left)
  have hdiff_eq1 : (∫ y in P2 ∩ Hpos, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2)) -
      (∫ y in P1 ∩ Hpos, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2)) =
      ∫ y in (P2 \ P1) ∩ Hpos, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2) := by
    have hunion : P2 ∩ Hpos = (P1 ∩ Hpos) ∪ ((P2 \ P1) ∩ Hpos) := by
      ext y; simp only [mem_union, mem_inter_iff, mem_diff]
      constructor
      · intro ⟨h2, hh⟩
        by_cases h1 : y ∈ P1
        · exact Or.inl ⟨h1, hh⟩
        · exact Or.inr ⟨⟨h2, h1⟩, hh⟩
      · rintro (⟨h1, hh⟩ | ⟨⟨h2, _⟩, hh⟩)
        · exact ⟨hP12 h1, hh⟩
        · exact ⟨h2, hh⟩
    have hdisj : Disjoint (P1 ∩ Hpos) ((P2 \ P1) ∩ Hpos) := by
      rw [Set.disjoint_left]; intro y hy1 hy2; exact hy2.1.2 hy1.1
    rw [hunion, setIntegral_union hdisj ((hP2_meas.diff hP1_meas).inter hH_meas)
      (hint_fn _) (hint_fn _)]
    ring
  have hdiff_eq2 : (∫ y in P2, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2)) -
      (∫ y in P1, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2)) =
      ∫ y in P2 \ P1, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2) := by
    have hunion : P2 = P1 ∪ (P2 \ P1) := (union_sdiff_cancel hP12).symm
    have hdisj : Disjoint P1 (P2 \ P1) := disjoint_sdiff_self_right
    have hsplit : ∫ y in P2, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2) =
        (∫ y in P1, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2)) +
        (∫ y in P2 \ P1, ⟪y, e0⟫_ℝ ^ 2 ∂(sphereMeasure 2)) := by
      conv_lhs => rw [hunion]
      exact setIntegral_union hdisj (hP2_meas.diff hP1_meas) (hint_fn _) (hint_fn _)
    linarith
  rw [← hPr_eq hr₁ (lt_of_le_of_lt hr12 hr₂), ← hPr_eq (lt_of_lt_of_le hr₁ hr12) hr₂,
    hdiff_eq1, hdiff_eq2]
  exact ⟨h1_le, integral_nonneg fun _ => sq_nonneg _,
    setIntegral_mono_set (hint_fn _) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall inter_subset_left)⟩

/-! ### Finite-difference limit: `sliceMeasure (B(o, a)) (Ioo θ₁ θ₂) ≤ (1/2) * (θ₂ - θ₁)` -/

/-- The critical angle set `{θ ∈ (-π, π) | √(1 - ⟪u(θ), o⟫²) = cos a}` has Lebesgue measure `0`. -/
lemma ae_cu_ne_cos_a
    {o e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (ho : ‖o‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) :
    ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2) ≠ Real.cos a := by
  have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  let c₁ : ℝ := ⟪e₁, o⟫_ℝ
  let c₂ : ℝ := ⟪e₂, o⟫_ℝ
  have hu_dot : ∀ θ : ℝ, ⟪planeU e₁ e₂ θ, o⟫_ℝ = -Real.sin θ * c₁ + Real.cos θ * c₂ := by
    intro θ; simp [planeU, inner_add_left, inner_smul_left, c₁, c₂]
  by_cases hc0 : c₁ = 0 ∧ c₂ = 0
  · refine Filter.Eventually.of_forall fun θ => ?_
    rw [hu_dot, hc0.1, hc0.2]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one]
    have hlt : Real.cos a < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha0.le, by linarith⟩ ha0
    rw [Real.cos_zero] at hlt
    exact ne_of_gt hlt
  · -- Write `(-sin θ * c₁ + cos θ * c₂) = R * cos (θ - φ₀)` with `R = √(c₁² + c₂²) > 0`!
    let R : ℝ := Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
    have hR_pos : 0 < R := by
      refine Real.sqrt_pos.mpr ?_
      by_contra hle; push Not at hle
      have h1 : c₁ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
      have h2 : c₂ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
      exact hc0 ⟨h1, h2⟩
    let φ₀ : ℝ := Complex.arg (⟨c₂, -c₁⟩ : ℂ)
    have htrig : ∀ θ : ℝ, ⟪planeU e₁ e₂ θ, o⟫_ℝ = R * Real.cos (θ - φ₀) := by
      intro θ
      let z : ℂ := ⟨c₂, -c₁⟩
      have hz_norm : ‖z‖ = R := by
        rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
        simp [z, R, add_comm, sq]
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact hR_pos.ne')
      have hcosφ : R * Real.cos φ₀ = c₂ := by
        rw [← hz_norm, Complex.cos_arg hz_ne, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz_ne)]
      have hsinφ : R * Real.sin φ₀ = -c₁ := by
        rw [← hz_norm, Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz_ne)]
      rw [hu_dot, Real.cos_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_comm R (Real.cos θ),
        mul_comm R (Real.sin θ), mul_assoc, mul_assoc, hcosφ, hsinφ]
      ring
    -- Every solution of `√(1 - (R cos (θ - φ₀))²) = cos a` satisfies `cos (θ - φ₀) = ± (sin a / R)`!
    -- On any bounded interval `(-π, π)`, `cos (θ - φ₀) = s` has only FINITELY many solutions (at most 2 per period `2π`)!
    have hfin_cos : ∀ s : ℝ, ({θ ∈ Ioo (-Real.pi) Real.pi | Real.cos (θ - φ₀) = s}).Countable := by
      intro s
      -- Split `(-π - φ₀, π - φ₀)` into finitely many intervals of length `π` where `cos` is injective!
      -- Even simpler: cover `ℝ` by countably many intervals `[k * π, (k + 1) * π]` (`k : ℤ`), on each of which `cos` is injective!
      have hsub : {θ ∈ Ioo (-Real.pi) Real.pi | Real.cos (θ - φ₀) = s} ⊆
          ⋃ k : ℤ, {θ : ℝ | (k : ℝ) * Real.pi ≤ θ - φ₀ ∧ θ - φ₀ ≤ ((k : ℝ) + 1) * Real.pi ∧
            Real.cos (θ - φ₀) = s} := by
        intro θ hθ
        refine mem_iUnion.mpr ⟨⌊(θ - φ₀) / Real.pi⌋, ?_⟩
        have hfl := Int.floor_le ((θ - φ₀) / Real.pi)
        have hlt := Int.lt_floor_add_one ((θ - φ₀) / Real.pi)
        refine ⟨(le_div_iff₀ Real.pi_pos).mp hfl, ((div_lt_iff₀ Real.pi_pos).mp hlt).le, hθ.2⟩
      refine (Set.countable_iUnion fun k : ℤ => ?_).mono hsub
      refine Set.Subsingleton.countable ?_
      intro θ₁ h₁ θ₂ h₂
      have ht₁ : θ₁ - φ₀ - (k : ℝ) * Real.pi ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [h₁.1], by linarith [h₁.2.1]⟩
      have ht₂ : θ₂ - φ₀ - (k : ℝ) * Real.pi ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [h₂.1], by linarith [h₂.2.1]⟩
      have hshift : ∀ x : ℝ, Real.cos (x - (k : ℝ) * Real.pi) = (-1 : ℝ) ^ (-k) * Real.cos x := by
        intro x
        rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, Real.cos_add_int_mul_pi]
      have heq_cos : Real.cos (θ₁ - φ₀ - (k : ℝ) * Real.pi) = Real.cos (θ₂ - φ₀ - (k : ℝ) * Real.pi) := by
        rw [hshift (θ₁ - φ₀), hshift (θ₂ - φ₀), h₁.2.2, h₂.2.2]
      have heq_t := Real.injOn_cos ht₁ ht₂ heq_cos
      linarith
    have hsub : {θ ∈ Ioo (-Real.pi) Real.pi | Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2) = Real.cos a} ⊆
        {θ ∈ Ioo (-Real.pi) Real.pi | Real.cos (θ - φ₀) = Real.sin a / R} ∪
        {θ ∈ Ioo (-Real.pi) Real.pi | Real.cos (θ - φ₀) = -(Real.sin a / R)} := by
      intro θ ⟨hθ, heq⟩
      have hsq : 1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 = Real.cos a ^ 2 := by
        have hnn : 0 ≤ 1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 := by
          have hun := planeU_norm he₁ he₂ h12 θ
          have := abs_real_inner_le_norm (planeU e₁ e₂ θ) o
          rw [hun, ho, mul_one] at this
          nlinarith [sq_abs ⟪planeU e₁ e₂ θ, o⟫_ℝ, abs_nonneg ⟪planeU e₁ e₂ θ, o⟫_ℝ]
        rw [← Real.sq_sqrt hnn, heq]
      have hsin_sq : ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 = Real.sin a ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq a]
      rw [htrig θ] at hsin_sq
      have hfac : (R * Real.cos (θ - φ₀) - Real.sin a) * (R * Real.cos (θ - φ₀) + Real.sin a) = 0 := by
        linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact ⟨hθ, by field_simp [hR_pos.ne']; linarith⟩
      · right; exact ⟨hθ, by field_simp [hR_pos.ne']; linarith⟩
    have hcount : ({θ ∈ Ioo (-Real.pi) Real.pi | Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2) = Real.cos a}).Countable :=
      ((hfin_cos _).union (hfin_cos _)).mono hsub
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hnull := hcount.measure_zero volume
    have hcompl : ∀ᵐ θ ∂volume, θ ∉ {θ ∈ Ioo (-Real.pi) Real.pi | Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2) = Real.cos a} := by
      rw [ae_iff]
      convert hnull using 2
      ext θ; simp [and_assoc]
    filter_upwards [hcompl] with θ hθ hθ_oo heq
    exact hθ ⟨hθ_oo, heq⟩

/-- Coarea and continuity properties of the radial cap slice integrals `F(r)` and `φ(r)`. -/
private lemma cap_slice_radial_properties
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} (hE : Module.finrank ℝ E = 2)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (he₁E : e₁ ∈ E) (he₂E : e₂ ∈ E)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    {θ₁ θ₂ : ℝ} (hθ12 : θ₁ < θ₂) :
    let J : Set ℝ := Ioo θ₁ θ₂
    let F : ℝ → ℝ := fun r =>
      ∫ X in sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J, projNorm E X ∂(sphereMeasure 3)
    let φ : ℝ → ℝ := fun r =>
      ∫ X in sphericalCapRim o r ∩ angleInPlane e₁ e₂ ⁻¹' J, projNorm E X ∂(rimMeasure 3 o r)
    (∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v < Real.pi / 2 → IntegrableOn φ (Ioc u v) volume) ∧
    (∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₂ < Real.pi / 2 → F r₂ - F r₁ = ∫ ρ in r₁..r₂, φ ρ) ∧
    ContinuousAt φ a := by
  intro J F φ
  have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin 4))))ᗮ
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have hrim_unit_all : ∀ ρ : ℝ, ∀ ξ : Metric.sphere (0 : W) 1,
      rimMap o ρ ξ ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) := by
    intro ρ ξ
    have hξnorm : ‖(ξ.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hξorth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), o⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
    rw [unitSphere, mem_sphere_zero_iff_norm]
    have hsq : ‖rimMap o ρ ξ‖ ^ 2 = 1 := by
      simp only [rimMap]
      rw [norm_add_sq_real, norm_smul, norm_smul, ho_norm, hξnorm, mul_one, mul_one,
        inner_smul_left, inner_smul_right, real_inner_comm, hξorth]
      simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (rimMap o ρ ξ)]
  have hrim_ind_nn : ∀ ρ : ℝ, ∀ ξ : Metric.sphere (0 : W) 1,
      0 ≤ (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ) := by
    intro ρ ξ
    by_cases hJ : rimMap o ρ ξ ∈ angleInPlane e₁ e₂ ⁻¹' J
    · rw [indicator_of_mem hJ]; exact projNorm_nonneg E _
    · rw [indicator_of_notMem hJ]
  have hrim_ind_le1 : ∀ ρ : ℝ, ∀ ξ : Metric.sphere (0 : W) 1,
      ‖(angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ)‖ ≤ 1 := by
    intro ρ ξ
    by_cases hJ : rimMap o ρ ξ ∈ angleInPlane e₁ e₂ ⁻¹' J
    · rw [indicator_of_mem hJ, Real.norm_eq_abs, abs_of_nonneg (projNorm_nonneg E _)]
      have hnorm : ‖rimMap o ρ ξ‖ = 1 := by simpa [unitSphere] using hrim_unit_all ρ ξ
      exact (projNorm_le_norm E _).trans hnorm.le
    · rw [indicator_of_notMem hJ, norm_zero]; exact zero_le_one
  have hint_W_all : ∀ ρ : ℝ, Integrable (fun ξ : Metric.sphere (0 : W) 1 =>
      (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ))
      (subspaceVolume W).toSphere := by
    intro ρ
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_
      (Filter.Eventually.of_forall (hrim_ind_le1 ρ))
    exact (((continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).measurable.indicator
      (angleInPlane_measurable e₁ e₂ measurableSet_Ioo)).comp (rimMap_measurable o ρ)).aestronglyMeasurable
  have hφ_eq_W : ∀ ρ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      φ ρ = Real.sin ρ ^ 2 *
        ∫ ξ : Metric.sphere (0 : W) 1,
          (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ)
          ∂(subspaceVolume W).toSphere := by
    intro ρ hρ
    have hrim_meas : MeasurableSet (sphericalCapRim o ρ) := measurableSet_sphericalCapRim o ρ
    have hset_meas : MeasurableSet (sphericalCapRim o ρ ∩ angleInPlane e₁ e₂ ⁻¹' J) :=
      hrim_meas.inter (angleInPlane_measurable e₁ e₂ measurableSet_Ioo)
    have hint_φ : IntegrableOn (projNorm E) (sphericalCapRim o ρ ∩ angleInPlane e₁ e₂ ⁻¹' J) (rimMeasure 3 o ρ) :=
      integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho ρ)
        (continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).continuousOn _
    have h1 : ENNReal.ofReal (φ ρ) =
        ∫⁻ X, (sphericalCapRim o ρ ∩ angleInPlane e₁ e₂ ⁻¹' J).indicator
          (fun X => ENNReal.ofReal (projNorm E X)) X ∂(rimMeasure 3 o ρ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_φ (Filter.Eventually.of_forall fun _ => projNorm_nonneg E _),
        ← lintegral_indicator hset_meas]
    have hms : Measurable ((sphericalCapRim o ρ ∩ angleInPlane e₁ e₂ ⁻¹' J).indicator
        (fun X => ENNReal.ofReal (projNorm E X))) :=
      ((continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).measurable.ennreal_ofReal).indicator hset_meas
    unfold rimMeasure at h1
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hms (rimMap_measurable o ρ)] at h1
    have hrim_mem : ∀ ξ : Metric.sphere (0 : W) 1, rimMap o ρ ξ ∈ sphericalCapRim o ρ := by
      intro ξ
      have hξorth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), o⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
      refine ⟨hrim_unit_all ρ ξ, ?_⟩
      simp [rimMap, inner_add_left, inner_smul_left, hξorth, ho_norm]
    have hcongr_ξ : ∀ ξ : Metric.sphere (0 : W) 1,
        (sphericalCapRim o ρ ∩ angleInPlane e₁ e₂ ⁻¹' J).indicator
          (fun X => ENNReal.ofReal (projNorm E X)) (rimMap o ρ ξ) =
        ENNReal.ofReal ((angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ)) := by
      intro ξ
      by_cases hJ : rimMap o ρ ξ ∈ angleInPlane e₁ e₂ ⁻¹' J
      · rw [indicator_of_mem (s := sphericalCapRim o ρ ∩ angleInPlane e₁ e₂ ⁻¹' J) ⟨hrim_mem ξ, hJ⟩,
          indicator_of_mem hJ]
      · rw [indicator_of_notMem (s := sphericalCapRim o ρ ∩ angleInPlane e₁ e₂ ⁻¹' J) (fun h => hJ h.2),
          indicator_of_notMem hJ, ENNReal.ofReal_zero]
    simp_rw [hcongr_ξ] at h1
    have h2 : ENNReal.ofReal (Real.sin ρ ^ 2 *
        ∫ ξ : Metric.sphere (0 : W) 1,
          (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ)
          ∂(subspaceVolume W).toSphere) =
        ENNReal.ofReal (Real.sin ρ ^ (3 - 1)) *
        ∫⁻ ξ : Metric.sphere (0 : W) 1,
          ENNReal.ofReal ((angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ))
          ∂(subspaceVolume W).toSphere := by
      rw [ENNReal.ofReal_mul (sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal (hint_W_all ρ) (Filter.Eventually.of_forall (hrim_ind_nn ρ))]
    have hnn1 : 0 ≤ φ ρ := integral_nonneg fun _ => projNorm_nonneg E _
    have hnn2 : 0 ≤ Real.sin ρ ^ 2 * ∫ ξ : Metric.sphere (0 : W) 1,
        (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ)
        ∂(subspaceVolume W).toSphere :=
      mul_nonneg (sq_nonneg _) (integral_nonneg (hrim_ind_nn ρ))
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp (h1.trans h2.symm)
  have hφ_int_Ioc : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v < Real.pi / 2 →
      IntegrableOn φ (Ioc u v) volume := by
    intro u v hu huv hv
    have hme : Measurable (fun ρ : ℝ =>
        (∫⁻ ξ : Metric.sphere (0 : W) 1,
          ENNReal.ofReal (Real.sin ρ ^ 2) *
            ENNReal.ofReal ((angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ))
          ∂(subspaceVolume W).toSphere).toReal) := by
      refine Measurable.ennreal_toReal (Measurable.lintegral_prod_left'
        (f := fun p : Metric.sphere (0 : W) 1 × ℝ =>
          ENNReal.ofReal (Real.sin p.2 ^ 2) *
            ENNReal.ofReal ((angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o p.2 p.1))) ?_)
      refine (((Real.continuous_sin.pow 2).measurable.comp measurable_snd).ennreal_ofReal).mul ?_
      refine (((continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).measurable.indicator
        (angleInPlane_measurable e₁ e₂ measurableSet_Ioo)).comp ?_).ennreal_ofReal
      have hc : Continuous (fun p : Metric.sphere (0 : W) 1 × ℝ =>
          Real.cos p.2 • o + Real.sin p.2 • (p.1.1 : EuclideanSpace ℝ (Fin 4))) := by fun_prop
      exact hc.measurable
    refine Integrable.mono' (integrableOn_const (C := 4 * Real.pi) (by simp [Real.volume_Ioc])) ?_ ?_
    · refine hme.aestronglyMeasurable.congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ => ?_
      dsimp only
      rw [hφ_eq_W ρ ⟨lt_of_le_of_lt hu hρ.1, lt_of_le_of_lt hρ.2 hv⟩,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (hint_W_all ρ) (Filter.Eventually.of_forall (hrim_ind_nn ρ)),
        ← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.toReal_ofReal]
      exact mul_nonneg (sq_nonneg _) (integral_nonneg (hrim_ind_nn ρ))
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ => ?_
      rw [hφ_eq_W ρ ⟨lt_of_le_of_lt hu hρ.1, lt_of_le_of_lt hρ.2 hv⟩, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg (hrim_ind_nn ρ)))]
      have hconst : ∫ _ : Metric.sphere (0 : W) 1, (1 : ℝ) ∂(subspaceVolume W).toSphere = 4 * Real.pi := by
        rw [integral_const, smul_eq_mul, mul_one, Measure.real,
          subspaceVolume_toSphere_univ_d3 o ho, ENNReal.toReal_ofReal (by positivity)]
      have hle_int : ∫ ξ : Metric.sphere (0 : W) 1,
          (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ)
          ∂(subspaceVolume W).toSphere ≤ 4 * Real.pi := by
        rw [← hconst]
        refine integral_mono (hint_W_all ρ) (integrable_const 1) fun ξ => ?_
        have h1 := hrim_ind_le1 ρ ξ
        rw [Real.norm_eq_abs, abs_of_nonneg (hrim_ind_nn ρ ξ)] at h1
        exact h1
      calc
        Real.sin ρ ^ 2 * _ ≤ 1 * (4 * Real.pi) :=
          mul_le_mul (Real.sin_sq_le_one ρ) hle_int (integral_nonneg (hrim_ind_nn ρ)) zero_le_one
        _ = 4 * Real.pi := one_mul _
  have hF_diff_eq : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₂ < Real.pi / 2 →
      F r₂ - F r₁ = ∫ ρ in r₁..r₂, φ ρ := by
    intro r₁ r₂ hr1 hr12 hr2
    have hF_int : ∀ {r : ℝ}, 0 < r → r < Real.pi / 2 →
        F r = ∫ ρ in (0 : ℝ)..r, φ ρ := by
      intro r hr0 hr
      have hcap_meas : MeasurableSet (sphericalCap o r) := by
        have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 4) | Real.cos r ≤ ⟪x, o⟫_ℝ} :=
          isClosed_le continuous_const (continuous_id.inner continuous_const)
        exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet
      have hset_meas : MeasurableSet (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J) :=
        hcap_meas.inter (angleInPlane_measurable e₁ e₂ measurableSet_Ioo)
      have hint_F : IntegrableOn (projNorm E) (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J) (sphereMeasure 3) :=
        integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure 3)
          (continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).continuousOn _
      have h1 : ENNReal.ofReal (F r) =
          ∫⁻ X, (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J).indicator
            (fun X => ENNReal.ofReal (projNorm E X)) X ∂(sphereMeasure 3) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_F (Filter.Eventually.of_forall fun _ => projNorm_nonneg E _),
          ← lintegral_indicator hset_meas]
      have hms : Measurable ((sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J).indicator
          (fun X => ENNReal.ofReal (projNorm E X))) :=
        ((continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).measurable.ennreal_ofReal).indicator hset_meas
      rw [lintegral_sphereMeasure_polar (d := 3) (by omega) o ho hms] at h1
      have hprod_m : Measurable (fun p : Metric.sphere (0 : W) 1 × ℝ =>
          ENNReal.ofReal (Real.sin p.2 ^ (3 - 1)) *
            (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J).indicator
              (fun X => ENNReal.ofReal (projNorm E X)) (rimMap o p.2 p.1)) := by
        refine (((Real.continuous_sin.pow 2).measurable.comp measurable_snd).ennreal_ofReal).mul (hms.comp ?_)
        have hc : Continuous (fun p : Metric.sphere (0 : W) 1 × ℝ =>
            Real.cos p.2 • o + Real.sin p.2 • (p.1.1 : EuclideanSpace ℝ (Fin 4))) := by fun_prop
        exact hc.measurable
      rw [lintegral_lintegral_swap hprod_m.aemeasurable] at h1
      have hsub_r : Ioc (0 : ℝ) r ⊆ Ioo (0 : ℝ) Real.pi := fun ρ hρ => ⟨hρ.1, by linarith [hρ.2, hr]⟩
      have hρ_congr : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi,
          (∫⁻ ξ : Metric.sphere (0 : W) 1,
            ENNReal.ofReal (Real.sin ρ ^ (3 - 1)) *
              (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J).indicator
                (fun X => ENNReal.ofReal (projNorm E X))
                (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin 4))) ∂(subspaceVolume W).toSphere) =
          (Ioc (0 : ℝ) r).indicator (fun ρ => ENNReal.ofReal (φ ρ)) ρ := by
        intro ρ hρ
        have hrim_dot : ∀ ξ : Metric.sphere (0 : W) 1, ⟪rimMap o ρ ξ, o⟫_ℝ = Real.cos ρ := by
          intro ξ
          have hξorth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), o⟫_ℝ = 0 :=
            (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
          simp [rimMap, inner_add_left, inner_smul_left, hξorth, ho_norm]
        by_cases hρr : ρ ∈ Ioc (0 : ℝ) r
        · rw [indicator_of_mem hρr, hφ_eq_W ρ ⟨hρr.1, lt_of_le_of_lt hρr.2 hr⟩,
            ENNReal.ofReal_mul (sq_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          rw [ofReal_integral_eq_lintegral_ofReal (hint_W_all ρ) (Filter.Eventually.of_forall (hrim_ind_nn ρ))]
          refine lintegral_congr fun ξ => ?_
          have hcap : rimMap o ρ ξ ∈ sphericalCap o r := by
            refine ⟨hrim_unit_all ρ ξ, ?_⟩
            rw [hrim_dot ξ]
            exact Real.strictAntiOn_cos.antitoneOn ⟨hρ.1.le, hρ.2.le⟩ ⟨hr0.le, by linarith⟩ hρr.2
          change (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J).indicator
            (fun X => ENNReal.ofReal (projNorm E X)) (rimMap o ρ ξ) = _
          by_cases hJ : rimMap o ρ ξ ∈ angleInPlane e₁ e₂ ⁻¹' J
          · rw [indicator_of_mem (s := sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J) ⟨hcap, hJ⟩,
              indicator_of_mem hJ]
          · rw [indicator_of_notMem (s := sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J) (fun h => hJ h.2),
              indicator_of_notMem hJ, ENNReal.ofReal_zero]
        · rw [indicator_of_notMem hρr]
          have hgt : r < ρ := by
            by_contra hle; push Not at hle; exact hρr ⟨hρ.1, hle⟩
          have hcos_lt : Real.cos ρ < Real.cos r :=
            Real.strictAntiOn_cos ⟨hr0.le, by linarith⟩ ⟨hρ.1.le, hρ.2.le⟩ hgt
          have hzero : ∀ ξ : Metric.sphere (0 : W) 1,
              ENNReal.ofReal (Real.sin ρ ^ (3 - 1)) *
                (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J).indicator
                  (fun X => ENNReal.ofReal (projNorm E X))
                  (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin 4))) = 0 := by
            intro ξ
            have hnot : rimMap o ρ ξ ∉ sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J := by
              intro hm; have hle := hm.1.2; rw [hrim_dot ξ] at hle; linarith
            change ENNReal.ofReal (Real.sin ρ ^ (3 - 1)) *
              (sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J).indicator
                (fun X => ENNReal.ofReal (projNorm E X)) (rimMap o ρ ξ) = 0
            rw [indicator_of_notMem hnot, mul_zero]
          rw [lintegral_congr hzero, lintegral_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hρ_congr,
        setLIntegral_indicator measurableSet_Ioc, inter_eq_left.mpr hsub_r] at h1
      have h2 : ENNReal.ofReal (∫ ρ in (0 : ℝ)..r, φ ρ) =
          ∫⁻ ρ in Ioc (0 : ℝ) r, ENNReal.ofReal (φ ρ) ∂volume := by
        rw [intervalIntegral.integral_of_le hr0.le,
          ofReal_integral_eq_lintegral_ofReal (hφ_int_Ioc le_rfl hr0.le hr)
            (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => projNorm_nonneg E _)]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => projNorm_nonneg E _)
        (intervalIntegral.integral_nonneg hr0.le fun _ _ => integral_nonneg fun _ => projNorm_nonneg E _)).mp
        (h1.trans h2.symm)
    have h1 := hF_int hr1 (lt_of_le_of_lt hr12 hr2)
    have h2 := hF_int (lt_of_lt_of_le hr1 hr12) hr2
    rw [h1, h2]
    have hi1 : IntervalIntegrable φ volume 0 r₁ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr1.le).mpr
        (hφ_int_Ioc le_rfl hr1.le (lt_of_le_of_lt hr12 hr2))
    have hi2 : IntervalIntegrable φ volume r₁ r₂ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr12).mpr
        (hφ_int_Ioc hr1.le hr12 hr2)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    ring
  have hφ_cont : ContinuousAt φ a := by
    have hopen : Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝 a := isOpen_Ioo.mem_nhds ⟨ha0, ha⟩
    have hev : φ =ᶠ[𝓝 a] fun ρ =>
        Real.sin ρ ^ 2 * ∫ ξ : Metric.sphere (0 : W) 1,
          (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ)
          ∂(subspaceVolume W).toSphere := by
      filter_upwards [hopen] with ρ hρ
      exact hφ_eq_W ρ hρ
    refine ContinuousAt.congr ?_ hev.symm
    refine ((Real.continuous_sin.pow 2).continuousAt).mul ?_
    have hnull_W : ∀ w : EuclideanSpace ℝ (Fin 4), w ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) →
        (subspaceVolume W).toSphere (rimMap o a ⁻¹' {X : EuclideanSpace ℝ (Fin 4) | ⟪X, w⟫_ℝ = 0}) = 0 := by
      intro w hw
      have h0 := rimMeasure_hyperplane_eq_zero ho hw ha0 ha
      have hcl : IsClosed {X : EuclideanSpace ℝ (Fin 4) | ⟪X, w⟫_ℝ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      unfold rimMeasure at h0
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (rimMap_measurable o a) hcl.measurableSet,
        mul_eq_zero] at h0
      have hsin_pos : 0 < Real.sin a ^ (3 - 1) := pow_pos (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)) _
      exact h0.resolve_left (ENNReal.ofReal_pos.mpr hsin_pos).ne'
    have he2_unit : e₂ ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) := by
      rw [unitSphere, mem_sphere_zero_iff_norm]; exact he₂
    have hu1_unit : planeU e₁ e₂ θ₁ ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) := by
      rw [unitSphere, mem_sphere_zero_iff_norm]; exact planeU_norm he₁ he₂ h12 θ₁
    have hu2_unit : planeU e₁ e₂ θ₂ ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) := by
      rw [unitSphere, mem_sphere_zero_iff_norm]; exact planeU_norm he₁ he₂ h12 θ₂
    have hae_good : ∀ᵐ ξ ∂(subspaceVolume W).toSphere,
        ⟪rimMap o a ξ, e₂⟫_ℝ ≠ 0 ∧
        ⟪rimMap o a ξ, planeU e₁ e₂ θ₁⟫_ℝ ≠ 0 ∧
        ⟪rimMap o a ξ, planeU e₁ e₂ θ₂⟫_ℝ ≠ 0 := by
      have ha1 : ∀ᵐ ξ ∂(subspaceVolume W).toSphere, ⟪rimMap o a ξ, e₂⟫_ℝ ≠ 0 := by
        rw [ae_iff]; simpa using hnull_W e₂ he2_unit
      have ha2 : ∀ᵐ ξ ∂(subspaceVolume W).toSphere, ⟪rimMap o a ξ, planeU e₁ e₂ θ₁⟫_ℝ ≠ 0 := by
        rw [ae_iff]; simpa using hnull_W (planeU e₁ e₂ θ₁) hu1_unit
      have ha3 : ∀ᵐ ξ ∂(subspaceVolume W).toSphere, ⟪rimMap o a ξ, planeU e₁ e₂ θ₂⟫_ℝ ≠ 0 := by
        rw [ae_iff]; simpa using hnull_W (planeU e₁ e₂ θ₂) hu2_unit
      filter_upwards [ha1, ha2, ha3] with ξ h1 h2 h3
      exact ⟨h1, h2, h3⟩
    refine continuousAt_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · refine Filter.Eventually.of_forall fun ρ => ?_
      exact (((continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).measurable.indicator
        (angleInPlane_measurable e₁ e₂ measurableSet_Ioo)).comp (rimMap_measurable o ρ)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ρ => Filter.Eventually.of_forall (hrim_ind_le1 ρ)
    · filter_upwards [hae_good] with ξ ⟨hne2, hnu1, hnu2⟩
      have hrim_cont : Continuous (fun ρ : ℝ => rimMap o ρ ξ) := by unfold rimMap; fun_prop
      have hZ_cont : Continuous (fun ρ : ℝ => (⟨⟪rimMap o ρ ξ, e₁⟫_ℝ, ⟪rimMap o ρ ξ, e₂⟫_ℝ⟩ : ℂ)) := by
        have hc : Continuous (fun ρ : ℝ =>
            (⟪rimMap o ρ ξ, e₁⟫_ℝ : ℂ) + (⟪rimMap o ρ ξ, e₂⟫_ℝ : ℂ) * Complex.I) := by fun_prop
        convert hc using 1; funext ρ; apply Complex.ext <;> simp
      have hZ_slit : (⟨⟪rimMap o a ξ, e₁⟫_ℝ, ⟪rimMap o a ξ, e₂⟫_ℝ⟩ : ℂ) ∈ Complex.slitPlane :=
        Or.inr hne2
      have hang_cont : ContinuousAt (fun ρ => angleInPlane e₁ e₂ (rimMap o ρ ξ)) a :=
        ContinuousAt.comp (g := Complex.arg)
          (f := fun ρ => (⟨⟪rimMap o ρ ξ, e₁⟫_ℝ, ⟪rimMap o ρ ξ, e₂⟫_ℝ⟩ : ℂ))
          (Complex.continuousAt_arg hZ_slit) (hZ_cont.continuousAt (x := a))
      have hne_θ1 : angleInPlane e₁ e₂ (rimMap o a ξ) ≠ θ₁ := by
        intro heq
        have hcs := projNorm_mul_cos_sin_angleInPlane hE he₁E he₂E he₁ he₂ h12 (rimMap o a ξ)
        rw [heq] at hcs
        have : ⟪rimMap o a ξ, planeU e₁ e₂ θ₁⟫_ℝ = 0 := by
          simp only [planeU, inner_add_right, inner_smul_right, ← hcs.1, ← hcs.2]
          ring
        exact hnu1 this
      have hne_θ2 : angleInPlane e₁ e₂ (rimMap o a ξ) ≠ θ₂ := by
        intro heq
        have hcs := projNorm_mul_cos_sin_angleInPlane hE he₁E he₂E he₁ he₂ h12 (rimMap o a ξ)
        rw [heq] at hcs
        have : ⟪rimMap o a ξ, planeU e₁ e₂ θ₂⟫_ℝ = 0 := by
          simp only [planeU, inner_add_right, inner_smul_right, ← hcs.1, ← hcs.2]
          ring
        exact hnu2 this
      by_cases hJ : angleInPlane e₁ e₂ (rimMap o a ξ) ∈ J
      · have hev_J : ∀ᶠ ρ in 𝓝 a, angleInPlane e₁ e₂ (rimMap o ρ ξ) ∈ J :=
          hang_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hJ)
        have hev_fn : (fun ρ => (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ)) =ᶠ[𝓝 a]
            fun ρ => projNorm E (rimMap o ρ ξ) := by
          filter_upwards [hev_J] with ρ hρ
          exact indicator_of_mem (s := angleInPlane e₁ e₂ ⁻¹' J) hρ _
        exact ((continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).comp hrim_cont).continuousAt.congr hev_fn.symm
      · have hnot_cl : angleInPlane e₁ e₂ (rimMap o a ξ) ∉ closure J := by
          rw [closure_Ioo hθ12.ne]; rintro ⟨h1, h2⟩
          exact hJ ⟨lt_of_le_of_ne h1 hne_θ1.symm, lt_of_le_of_ne h2 hne_θ2⟩
        have hev_out : ∀ᶠ ρ in 𝓝 a, angleInPlane e₁ e₂ (rimMap o ρ ξ) ∉ J := by
          have : (closure J)ᶜ ∈ 𝓝 (angleInPlane e₁ e₂ (rimMap o a ξ)) :=
            isClosed_closure.isOpen_compl.mem_nhds hnot_cl
          filter_upwards [hang_cont.preimage_mem_nhds this] with ρ hρ hmem
          exact hρ (subset_closure hmem)
        have hev_fn : (fun ρ => (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) (rimMap o ρ ξ)) =ᶠ[𝓝 a]
            fun _ => (0 : ℝ) := by
          filter_upwards [hev_out] with ρ hρ
          exact indicator_of_notMem (s := angleInPlane e₁ e₂ ⁻¹' J) hρ _
        exact continuousAt_const.congr hev_fn.symm
  exact ⟨hφ_int_Ioc, hF_diff_eq, hφ_cont⟩

/-- Master density bound on every open interval `Ioo θ₁ θ₂ ⊆ Ioo (-π) π`:
    `sliceMeasure o a E e₁ e₂ (sphericalCap o a) (Ioo θ₁ θ₂) ≤ ENNReal.ofReal (1 / 2) * volume (Ioo θ₁ θ₂)`. -/
theorem full_cap_interval_le_half_length
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} (hE : Module.finrank ℝ E = 2)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (he₁E : e₁ ∈ E) (he₂E : e₂ ∈ E)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    {θ₁ θ₂ : ℝ} (hθ1 : -Real.pi < θ₁) (hθ12 : θ₁ < θ₂) (hθ2 : θ₂ < Real.pi) :
    sliceMeasure o a E e₁ e₂ (sphericalCap o a) (Ioo θ₁ θ₂) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * volume (Ioo θ₁ θ₂) := by
  have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hcot_pos : 0 < Real.cot a := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩)
      (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith))
  let J : Set ℝ := Ioo θ₁ θ₂
  have hJsub : J ⊆ Ioo (-Real.pi) Real.pi := fun θ hθ => ⟨lt_trans hθ1 hθ.1, lt_trans hθ.2 hθ2⟩
  let b := planeFrame hE e₁ e₂ he₁E he₂E he₁ he₂ h12
  -- Define `F(r) := ∫_{B(o, r) ∩ θ⁻¹(J)} s dV` and `φ(r) := ∫_{∂B(o, r) ∩ θ⁻¹(J)} s dA_r`!
  let F : ℝ → ℝ := fun r =>
    ∫ X in sphericalCap o r ∩ angleInPlane e₁ e₂ ⁻¹' J, projNorm E X ∂(sphereMeasure 3)
  let φ : ℝ → ℝ := fun r =>
    ∫ X in sphericalCapRim o r ∩ angleInPlane e₁ e₂ ⁻¹' J, projNorm E X ∂(rimMeasure 3 o r)
  -- Express `sliceMeasure (B(o, a)) J` as `ofReal ((3 F(a) + cot a * φ(a)) / (4π))`!
  have hslice_val : sliceMeasure o a E e₁ e₂ (sphericalCap o a) J =
      ENNReal.ofReal ((1 / (4 * Real.pi)) * (3 * F a + Real.cot a * φ a)) := by
    have hreal : (sliceMeasure o a E e₁ e₂ (sphericalCap o a)).real J =
        (1 / (4 * Real.pi)) * (3 * F a + Real.cot a * φ a) := by
      have h1 : (sliceMeasure o a E e₁ e₂ (sphericalCap o a)).real J =
          ∫ θ, J.indicator (fun _ => (1 : ℝ)) θ ∂(sliceMeasure o a E e₁ e₂ (sphericalCap o a)) := by
        rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one]
      rw [h1, sliceMeasure, integral_map (angleInPlane_measurable e₁ e₂).aemeasurable
        (aestronglyMeasurable_const.indicator measurableSet_Ioo)]
      have hg_meas : Measurable (fun X => J.indicator (fun _ => (1 : ℝ)) (angleInPlane e₁ e₂ X)) :=
        (measurable_const.indicator measurableSet_Ioo).comp (angleInPlane_measurable e₁ e₂)
      rw [integral_weightedCapMeasure ho ha0 ha E (sphericalCap o a) hg_meas
        ⟨1, fun X _ => by by_cases h : angleInPlane e₁ e₂ X ∈ J <;> simp [h]⟩]
      have hA_eq : sphericalCap o a ∩ sphericalCapRim o a = sphericalCapRim o a :=
        inter_eq_right.mpr fun X hX => ⟨hX.1, le_of_eq hX.2.symm⟩
      rw [hA_eq]
      congr 1; congr 1
      · congr 1
        have hrew : ∀ X, projNorm E X * J.indicator (fun _ => (1 : ℝ)) (angleInPlane e₁ e₂ X) =
            (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) X := fun X => by
          by_cases h : angleInPlane e₁ e₂ X ∈ J <;> simp [h]
        simp_rw [hrew]
        rw [setIntegral_indicator (angleInPlane_measurable e₁ e₂ measurableSet_Ioo)]
      · congr 1
        have hrew : ∀ X, projNorm E X * J.indicator (fun _ => (1 : ℝ)) (angleInPlane e₁ e₂ X) =
            (angleInPlane e₁ e₂ ⁻¹' J).indicator (projNorm E) X := fun X => by
          by_cases h : angleInPlane e₁ e₂ X ∈ J <;> simp [h]
        simp_rw [hrew]
        rw [setIntegral_indicator (angleInPlane_measurable e₁ e₂ measurableSet_Ioo)]
    have := sliceMeasure_isFiniteMeasure o ho a E e₁ e₂ (sphericalCap o a)
    have hfin : sliceMeasure o a E e₁ e₂ (sphericalCap o a) J ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin, ← Measure.real, hreal]
  rw [hslice_val, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  -- Suffices to show `3 * F a + cot a * φ a ≤ 2 * π * (θ₂ - θ₁)`!
  suffices hmain : 3 * F a + Real.cot a * φ a ≤ 2 * Real.pi * (θ₂ - θ₁) by
    have hpi : 0 < 4 * Real.pi := by positivity
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hpi]
    linarith
  obtain ⟨hφ_int_Ioc, hF_diff_eq, hφ_cont⟩ :=
    cap_slice_radial_properties ho ha0 ha hE he₁E he₂E he₁ he₂ h12 hθ12
  -- Step 3: Right derivative of `F` at `a` equals `φ a`, i.e., `(F(a + 1/(n+M)) - F(a)) / (1/(n+M)) → φ a`!
  let a₁ : ℝ := (a + Real.pi / 2) / 2
  have ha_a1 : a < a₁ := by simp only [a₁]; linarith
  have ha1_pi : a₁ < Real.pi / 2 := by simp only [a₁]; linarith
  have hcos_a1 : 0 < Real.cos a₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1_pi⟩
  let δ : ℕ → ℝ := fun n => (a₁ - a) / ((n : ℝ) + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n => div_pos (by linarith) (by positivity)
  have hδ_lt : ∀ n, a + δ n < a₁ := fun n => by
    have h1 : δ n < a₁ - a := by
      simp only [δ]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
    linarith
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δ, div_eq_mul_inv] using h1.const_mul (a₁ - a)
  have hLHS_tend : Tendsto (fun n => 3 * F a + Real.cot a * ((F (a + δ n) - F a) / δ n))
      atTop (𝓝 (3 * F a + Real.cot a * φ a)) := by
    refine tendsto_const_nhds.add (Tendsto.const_mul (Real.cot a) ?_)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_tend η hη_pos
    refine ⟨N, fun n hn => ?_⟩
    have hδn_lt : δ n < η := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at this
      exact this
    rw [hF_diff_eq ha0 (by linarith [hδ_pos n]) (lt_trans (hδ_lt n) ha1_pi)]
    have hconst : ∫ _ in a..(a + δ n), φ a = δ n * φ a := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hφ_int_loc : IntervalIntegrable φ volume a (a + δ n) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hδ_pos n])).mpr
        (hφ_int_Ioc ha0.le (by linarith [hδ_pos n]) (lt_trans (hδ_lt n) ha1_pi))
    rw [Real.dist_eq]
    have hsub : (∫ ρ in a..(a + δ n), φ ρ) / δ n - φ a =
        (∫ ρ in a..(a + δ n), (φ ρ - φ a)) / δ n := by
      rw [intervalIntegral.integral_sub hφ_int_loc intervalIntegrable_const, hconst]
      field_simp [(hδ_pos n).ne']
    rw [hsub, abs_div, abs_of_pos (hδ_pos n)]
    have hbound : |∫ ρ in a..(a + δ n), (φ ρ - φ a)| ≤ (ε / 2) * δ n := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ n)
        (C := ε / 2) (f := fun ρ => φ ρ - φ a) fun ρ hρ => by
          rw [uIoc_of_le (by linarith [hδ_pos n])] at hρ
          have hdist : dist ρ a < η := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hρ.1])]; linarith [hρ.2]
          exact (hη hdist).le
      simpa [Real.norm_eq_abs, abs_of_pos (hδ_pos n)] using hle
    calc
      |∫ ρ in a..(a + δ n), (φ ρ - φ a)| / δ n ≤ ((ε / 2) * δ n) / δ n :=
        div_le_div_of_nonneg_right hbound (hδ_pos n).le
      _ = ε / 2 := mul_div_cancel_right₀ _ (hδ_pos n).ne'
      _ < ε := half_lt_self hε
  -- Step 4: Upper bound each term `3 F a + cot a * (F(a + δ n) - F a) / δ n` by `∫ θ in J, G_n θ`,
  -- and take `n → ∞` via Dominated Convergence!
  let G : ℕ → ℝ → ℝ := fun n θ =>
    3 * capSliceEnvelope o e₁ e₂ θ a +
      Real.cot a * ((capSliceEnvelope o e₁ e₂ θ (a + δ n) - capSliceEnvelope o e₁ e₂ θ a) / δ n)
  have hG_meas : ∀ n, Measurable (G n) := fun n => by
    have henv_m : ∀ r, Measurable (fun θ => capSliceEnvelope o e₁ e₂ θ r) := fun r => by
      unfold capSliceEnvelope diskMoment planeU planeV
      have hc_cu : Continuous (fun θ => Real.sqrt (1 - ⟪(-Real.sin θ) • e₁ + Real.cos θ • e₂, o⟫_ℝ ^ 2)) := by fun_prop
      have hc_v : Continuous (fun θ => ⟪Real.cos θ • e₁ + Real.sin θ • e₂, o⟫_ℝ) := by fun_prop
      refine Measurable.ite (isClosed_le hc_cu continuous_const).measurableSet measurable_const ?_
      fun_prop
    exact (measurable_const.mul (henv_m a)).add
      (measurable_const.mul (((henv_m (a + δ n)).sub (henv_m a)).div_const (δ n)))
  let Mbound : ℝ := 3 * (4 * Real.pi) + Real.cot a * (2 * Real.pi / Real.cos a₁)
  have hG_bound : ∀ n, ∀ᵐ θ ∂(volume.restrict J), ‖G n θ‖ ≤ Mbound := fun n => by
    refine Filter.Eventually.of_forall fun θ => ?_
    have hdiff := capSliceEnvelope_diff_le ho_norm he₁ he₂ h12 (θ := θ) ha0
      (by linarith [hδ_pos n]) (lt_trans (hδ_lt n) ha1_pi)
    have henv_nn : 0 ≤ capSliceEnvelope o e₁ e₂ θ a := by
      have h0 := (sliceSolidInner_le_and_diff_le hE he₁E he₂E he₁ he₂ h12 ho θ ha0 le_rfl ha).1
      exact le_trans ENNReal.toReal_nonneg h0
    have henv_le : capSliceEnvelope o e₁ e₂ θ a ≤ 4 * Real.pi := by
      dsimp only [capSliceEnvelope]
      split_ifs with hle
      · positivity
      · push Not at hle
        let cu := Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)
        have hcu_pos : 0 < cu := lt_trans (Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩) hle
        have ht0 : 0 ≤ Real.cos a / cu := div_nonneg (Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩).le hcu_pos.le
        have ht1 : Real.cos a / cu ≤ 1 := (div_le_one hcu_pos).mpr hle.le
        have hc_sq : (⟪planeV e₁ e₂ θ, o⟫_ℝ / cu) ^ 2 ≤ 1 := by
          have hvn := planeV_norm he₁ he₂ h12 θ
          have hun := planeU_norm he₁ he₂ h12 θ
          have hvu := planeV_inner_planeU he₁ he₂ h12 θ
          have hsum_le : ⟪planeV e₁ e₂ θ, o⟫_ℝ ^ 2 + ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 ≤ 1 := by
            let r := o - ⟪planeV e₁ e₂ θ, o⟫_ℝ • planeV e₁ e₂ θ - ⟪planeU e₁ e₂ θ, o⟫_ℝ • planeU e₁ e₂ θ
            have hsq : 0 ≤ ‖r‖ ^ 2 := sq_nonneg _
            have hexp : ‖r‖ ^ 2 = 1 - ⟪planeV e₁ e₂ θ, o⟫_ℝ ^ 2 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 := by
              simp only [r, sub_eq_add_neg]; rw [norm_add_sq_real, norm_add_sq_real]
              simp only [norm_neg, norm_smul, Real.norm_eq_abs, hvn, hun, ho_norm, mul_one, one_pow,
                inner_add_left, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
                real_inner_comm o (planeV e₁ e₂ θ), real_inner_comm o (planeU e₁ e₂ θ), hvu, sq_abs, RCLike.conj_to_real]
              ring
            linarith
          have hcu_sq : cu ^ 2 = 1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg ⟪planeV e₁ e₂ θ, o⟫_ℝ])
          rw [div_pow, hcu_sq, div_le_one (by nlinarith [hcu_pos])]; linarith
        have hbd := diskMoment_deriv_bound ht0 ht1 hc_sq
        have h2nn : 0 ≤ (Real.cos a / cu) * (2 * Real.pi * (Real.cos a / cu) ^ 2 * (⟪planeV e₁ e₂ θ, o⟫_ℝ / cu) ^ 2 +
            Real.pi * (1 - (Real.cos a / cu) ^ 2) * (1 - (⟪planeV e₁ e₂ θ, o⟫_ℝ / cu) ^ 2)) := by
          have ht2 : 0 ≤ 1 - (Real.cos a / cu) ^ 2 := by nlinarith
          have hc2 : 0 ≤ 1 - (⟪planeV e₁ e₂ θ, o⟫_ℝ / cu) ^ 2 := by linarith
          positivity
        linarith [Real.pi_pos]
    have hdiff_le_a1 : (capSliceEnvelope o e₁ e₂ θ (a + δ n) - capSliceEnvelope o e₁ e₂ θ a) / δ n ≤
        2 * Real.pi / Real.cos a₁ := by
      have hcos_mono : Real.cos a₁ ≤ Real.cos (a + δ n) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hδ_pos n], by linarith [hδ_lt n, ha1_pi]⟩
          ⟨by linarith, by linarith⟩ (hδ_lt n).le
      have h1 : (capSliceEnvelope o e₁ e₂ θ (a + δ n) - capSliceEnvelope o e₁ e₂ θ a) / δ n ≤
          2 * Real.pi / Real.cos (a + δ n) := by
        rw [div_le_iff₀ (hδ_pos n)]
        simpa [add_sub_cancel_left] using hdiff.2
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hcos_a1 hcos_mono)
    have hGn_nn : 0 ≤ G n θ :=
      add_nonneg (mul_nonneg (by norm_num) henv_nn)
        (mul_nonneg hcot_pos.le (div_nonneg hdiff.1 (hδ_pos n).le))
    rw [Real.norm_eq_abs, abs_of_nonneg hGn_nn]
    dsimp only [G, Mbound]
    nlinarith [hcot_pos]
  -- Pointwise bound: for a.e. `θ ∈ J`, `G n θ` converges to `G_lim θ ≤ 2π`!
  let Glim : ℝ → ℝ := fun θ =>
    let cu := Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)
    if cu ≤ Real.cos a then 0
    else
      let c := ⟪planeV e₁ e₂ θ, o⟫_ℝ / cu
      let t := Real.cos a / cu
      3 * capSliceEnvelope o e₁ e₂ θ a +
        Real.cot a * ((Real.sin a / cu) * (2 * Real.pi * t ^ 2 * c ^ 2 + Real.pi * (1 - t ^ 2) * (1 - c ^ 2)))
  have hG_tend : ∀ᵐ θ ∂(volume.restrict J), Tendsto (fun n => G n θ) atTop (𝓝 (Glim θ)) ∧ Glim θ ≤ 2 * Real.pi := by
    have hae_ne : ∀ᵐ θ ∂(volume.restrict J), Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2) ≠ Real.cos a :=
      ae_restrict_of_ae_restrict_of_subset hJsub (ae_cu_ne_cos_a ho_norm he₁ he₂ h12 ha0 ha)
    filter_upwards [hae_ne] with θ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `cu < cos a`: eventually `cu < cos (a + δ n)` so `G n θ = 0`!
      have hlim0 : Glim θ = 0 := by simp [Glim, hlt.le]
      rw [hlim0]
      refine ⟨?_, by positivity⟩
      have hopen : IsOpen {x : ℝ | Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2) < Real.cos x} :=
        isOpen_lt continuous_const Real.continuous_cos
      have ha_tend : Tendsto (fun n => a + δ n) atTop (𝓝 a) := by
        simpa using tendsto_const_nhds.add hδ_tend
      have hmem : ∀ᶠ n in atTop, Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2) < Real.cos (a + δ n) :=
        ha_tend.eventually (hopen.mem_nhds hlt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem] with n hn
      have h1 : capSliceEnvelope o e₁ e₂ θ a = 0 := by simp [capSliceEnvelope, hlt.le]
      have h2 : capSliceEnvelope o e₁ e₂ θ (a + δ n) = 0 := by simp [capSliceEnvelope, hn.le]
      simp [G, h1, h2]
    · -- `cu > cos a`: use `capSliceEnvelope_hasDerivAt_of_gt`!
      obtain ⟨hd, hbd⟩ := capSliceEnvelope_hasDerivAt_of_gt ho_norm he₁ he₂ h12 ha0 ha hgt
      have hlim_eq : Glim θ = 3 * capSliceEnvelope o e₁ e₂ θ a +
          Real.cot a * ((Real.sin a / Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)) *
            (2 * Real.pi * (Real.cos a / Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)) ^ 2 *
              (⟪planeV e₁ e₂ θ, o⟫_ℝ / Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)) ^ 2 +
            Real.pi * (1 - (Real.cos a / Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)) ^ 2) *
              (1 - (⟪planeV e₁ e₂ θ, o⟫_ℝ / Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)) ^ 2))) := by
        simp [Glim, not_le.mpr hgt]
      rw [hlim_eq]
      refine ⟨?_, hbd⟩
      have hδ_nhds : Tendsto δ atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tend (Filter.Eventually.of_forall hδ_pos)
      have hslope := hd.tendsto_slope_zero_right.comp hδ_nhds
      simp only [Function.comp_def, slope_def_field, vsub_eq_sub, vadd_eq_add, smul_eq_mul,
        inv_mul_eq_div] at hslope
      exact tendsto_const_nhds.add (hslope.const_mul (Real.cot a))
  have hRHS_tend : Tendsto (fun n => ∫ θ in J, G n θ ∂volume) atTop (𝓝 (∫ θ in J, Glim θ ∂volume)) :=
    tendsto_integral_of_dominated_convergence (fun _ => Mbound)
      (fun n => (hG_meas n).aestronglyMeasurable) (integrableOn_const (by simp [J, Real.volume_Ioo]))
      hG_bound (hG_tend.mono fun _ h => h.1)
  -- For every `n`, `3 F a + cot a * (F(a + δ n) - F a) / δ n ≤ ∫ θ in J, G n θ`!
  have hstep_le : ∀ n, 3 * F a + Real.cot a * ((F (a + δ n) - F a) / δ n) ≤ ∫ θ in J, G n θ ∂volume := by
    intro n
    have hFa : F a = ∫ θ in J, sliceSolidInner b o θ a ∂volume :=
      integral_cap_slice_eq_toric hE he₁E he₂E he₁ he₂ h12 o a measurableSet_Ioo hJsub
    have hFb : F (a + δ n) = ∫ θ in J, sliceSolidInner b o θ (a + δ n) ∂volume :=
      integral_cap_slice_eq_toric hE he₁E he₂E he₁ he₂ h12 o (a + δ n) measurableSet_Ioo hJsub
    have hint_s : ∀ r, IntegrableOn (fun θ => sliceSolidInner b o θ r) J volume := fun r => by
      have h1 := integral_cap_slice_eq_toric hE he₁E he₂E he₁ he₂ h12 o r measurableSet_Ioo hJsub
      -- Prove integrability cleanly via `0 ≤ sliceSolidInner ≤ capSliceEnvelope ≤ 4π` (Wait: `G n` is integrable!)
      refine Integrable.mono' (integrableOn_const (C := Real.pi ^ 2) (by simp [J, Real.volume_Ioo])) ?_ ?_
      · unfold sliceSolidInner
        have hcap_m : MeasurableSet (sphericalCap o r) := by
          have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 4) | Real.cos r ≤ ⟪x, o⟫_ℝ} :=
            isClosed_le continuous_const (continuous_id.inner continuous_const)
          exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet
        have hm3 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal (Real.cos p.2 ^ 2 * Real.sin p.2) *
              (sphericalCap o r).indicator 1
                (Real.cos p.2 • planeV (b 0) (b 1) p.1.1 + Real.sin p.2 • planeV (b 2) (b 3) p.1.2)) := by
          refine (((Real.continuous_cos.pow 2).mul Real.continuous_sin).measurable.comp measurable_snd |>.ennreal_ofReal).mul ?_
          refine (measurable_const.indicator hcap_m).comp ?_
          have hc : Continuous (fun p : (ℝ × ℝ) × ℝ =>
              Real.cos p.2 • planeV (b 0) (b 1) p.1.1 + Real.sin p.2 • planeV (b 2) (b 3) p.1.2) := by
            unfold planeV; fun_prop
          exact hc.measurable
        exact (Measurable.ennreal_toReal (Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hm3))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun θ => ?_
        unfold sliceSolidInner
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        -- Bounded by `π²`!
        have hle : (∫⁻ φ in Ioo (-Real.pi) Real.pi,
            ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
              ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) *
                (sphericalCap o r).indicator 1
                  (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
              ∂volume ∂volume) ≤ ENNReal.ofReal (Real.pi ^ 2) := by
          have h1' : (∫⁻ φ in Ioo (-Real.pi) Real.pi,
              ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
                ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) *
                  (sphericalCap o r).indicator 1
                    (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
                ∂volume ∂volume) ≤
              ∫⁻ _ in Ioo (-Real.pi) Real.pi, ∫⁻ _ in Ioo (0 : ℝ) (Real.pi / 2), (1 : ℝ≥0∞) ∂volume ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun φ _ => ?_)
            refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun β hβ => ?_)
            have hb1 : Real.cos β ^ 2 * Real.sin β ≤ 1 := by
              have := Real.cos_sq_le_one β; have := Real.sin_le_one β
              have h0 := (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).le
              nlinarith [sq_nonneg (Real.cos β)]
            have hb2 : (sphericalCap o r).indicator (1 : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞)
                (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ≤ 1 := by
              by_cases hm : (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∈ sphericalCap o r
              · simp [indicator_of_mem hm]
              · simp [indicator_of_notMem hm]
            calc
              ENNReal.ofReal (Real.cos β ^ 2 * Real.sin β) * _ ≤ 1 * 1 :=
                mul_le_mul' (ENNReal.ofReal_le_one.mpr hb1) hb2
              _ = 1 := one_mul 1
          refine h1'.trans ?_
          simp only [setLIntegral_one, setLIntegral_const, Real.volume_Ioo, sub_zero, sub_neg_eq_add]
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    have hGn_int : IntegrableOn (G n) J volume :=
      Integrable.mono' (integrableOn_const (C := Mbound) (by simp [J, Real.volume_Ioo]))
        (hG_meas n).aestronglyMeasurable (hG_bound n)
    have hLHS_split : ∫ θ in J, (3 * sliceSolidInner b o θ a +
        Real.cot a * ((sliceSolidInner b o θ (a + δ n) - sliceSolidInner b o θ a) / δ n)) ∂volume =
        3 * F a + Real.cot a * ((F (a + δ n) - F a) / δ n) := by
      have h1 : IntegrableOn (fun θ => 3 * sliceSolidInner b o θ a) J volume := (hint_s a).const_mul 3
      have h2 : IntegrableOn (fun θ => Real.cot a * ((sliceSolidInner b o θ (a + δ n) - sliceSolidInner b o θ a) / δ n)) J volume :=
        (((hint_s (a + δ n)).sub (hint_s a)).div_const (δ n)).const_mul (Real.cot a)
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_div,
        integral_sub (hint_s (a + δ n)) (hint_s a), hFa, hFb]
    rw [← hLHS_split]
    refine integral_mono_ae
      (((hint_s a).const_mul 3).add ((((hint_s (a + δ n)).sub (hint_s a)).div_const (δ n)).const_mul (Real.cot a)))
      hGn_int (Filter.Eventually.of_forall fun θ => ?_)
    have hbd := sliceSolidInner_le_and_diff_le hE he₁E he₂E he₁ he₂ h12 ho θ ha0
      (by linarith [hδ_pos n]) (lt_trans (hδ_lt n) ha1_pi)
    dsimp only [G]
    have h1 := mul_le_mul_of_nonneg_left hbd.1 (by norm_num : (0 : ℝ) ≤ 3)
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbd.2.2 (hδ_pos n).le) hcot_pos.le
    linarith
  have hlim_le : 3 * F a + Real.cot a * φ a ≤ ∫ θ in J, Glim θ ∂volume :=
    le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (Filter.Eventually.of_forall hstep_le)
  have hint_Glim : IntegrableOn Glim J volume := by
    refine Integrable.mono' (integrableOn_const (C := Mbound) (by simp [J, Real.volume_Ioo])) ?_ ?_
    · exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hG_meas n).aestronglyMeasurable)
        (hG_tend.mono fun _ h => h.1)
    · filter_upwards [hG_tend, ae_all_iff.mpr hG_bound] with θ hθ hbd
      exact le_of_tendsto hθ.1.norm (Filter.Eventually.of_forall fun n => hbd n)
  have hGlim_le : ∫ θ in J, Glim θ ∂volume ≤ 2 * Real.pi * (θ₂ - θ₁) := by
    have hconst : ∫ _ in J, (2 * Real.pi : ℝ) ∂volume = 2 * Real.pi * (θ₂ - θ₁) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]
    rw [← hconst]
    exact integral_mono_ae hint_Glim (integrableOn_const (by simp [J, Real.volume_Ioo]))
      (hG_tend.mono fun _ h => h.2)
  exact hlim_le.trans hGlim_le

/-! ### Riemann-sum integral bound for continuous `g ≥ 0` from open-interval density `≤ 1/2` -/

/-- If a finite measure `μ` on `ℝ` satisfies `μ (Ioo θ₁ θ₂) ≤ (1/2) * vol(Ioo θ₁ θ₂)` for all
    `Ioo θ₁ θ₂ ⊆ Ioo (-π) π`, then for any `[u, v] ⊆ [0, π]` (`u < v`) with `μ {u} = μ {v} = 0`
    and any continuous `g ≥ 0` on `[u, v]`, `∫ θ in Icc u v, g θ ∂μ ≤ (1 / 2) * ∫ θ in u..v, g θ`. -/
theorem integral_continuous_le_half_of_Ioo_bound
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hIoo : ∀ θ₁ θ₂ : ℝ, -Real.pi < θ₁ → θ₁ < θ₂ → θ₂ < Real.pi →
      μ (Ioo θ₁ θ₂) ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume (Ioo θ₁ θ₂))
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) (hv : v ≤ Real.pi)
    (hμu : μ {u} = 0) (hμv : μ {v} = 0)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc u v)) (hg_nn : ∀ θ ∈ Icc u v, 0 ≤ g θ) :
    ∫ θ in Icc u v, g θ ∂μ ≤ (1 / 2 : ℝ) * ∫ θ in u..v, g θ := by
  -- First, any interior singleton `{t}` (`-π < t < π`) has `μ {t} = 0`!
  have hsing : ∀ t ∈ Ioo (-Real.pi) Real.pi, μ {t} = 0 := by
    intro t ht
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    let δ : ℝ := min (min (t - (-Real.pi)) (Real.pi - t)) (ε : ℝ) / 2
    have hδ_pos : 0 < δ := by
      have h1 : 0 < t - (-Real.pi) := by linarith [ht.1]
      have h2 : 0 < Real.pi - t := by linarith [ht.2]
      have h3 : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      positivity
    have ht1 : -Real.pi < t - δ := by
      have : δ ≤ (t - (-Real.pi)) / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
      linarith [ht.1]
    have ht2 : t + δ < Real.pi := by
      have : δ ≤ (Real.pi - t) / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
      linarith [ht.2]
    have hsub : ({t} : Set ℝ) ⊆ Ioo (t - δ) (t + δ) :=
      singleton_subset_iff.mpr ⟨by linarith, by linarith⟩
    calc
      μ {t} ≤ μ (Ioo (t - δ) (t + δ)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume (Ioo (t - δ) (t + δ)) := hIoo (t - δ) (t + δ) ht1 (by linarith) ht2
      _ = ENNReal.ofReal δ := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        have : δ ≤ (ε : ℝ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        linarith [NNReal.coe_nonneg ε]
  -- Now prove `∫ in Icc u v, g ∂μ ≤ (1/2) * ∫ u..v, g + ε` for every `ε > 0` via uniform continuity on `[u, v]`!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have huc : UniformContinuousOn g (Icc u v) := isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  have hη_pos : 0 < ε / (v - u) := div_pos hε (sub_pos.mpr huv)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (v - u)) hη_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((v - u) / δ)
  have hNpos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (sub_pos.mpr huv) hδ_pos]
  let h : ℝ := (v - u) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr huv) (Nat.cast_pos.mpr hNpos)
  have hh_lt : h < δ := by
    simp only [h]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  let x : ℕ → ℝ := fun k => u + (k : ℝ) * h
  have hx0 : x 0 = u := by simp [x]
  have hxN : x N = v := by
    simp only [x, h]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNpos.ne')]
    ring
  have hx_mem : ∀ k ≤ N, x k ∈ Icc u v := fun k hk => by
    have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    refine ⟨by simp only [x]; nlinarith [hh_pos, hk0], ?_⟩
    have : x k ≤ x N := by simp only [x]; nlinarith [hh_pos]
    rwa [hxN] at this
  -- Split `∫ in Icc u v, g ∂μ` into `∑ k ∈ Finset.range N, ∫ in Ioo (x k) (x (k + 1)), g ∂μ`!
  -- Because the `N + 1` partition points `{x 0, ..., x N}` have `μ`-measure `0`!
  have hpts0 : ∀ k ≤ N, μ {x k} = 0 := fun k hk => by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
    · rw [hx0]; exact hμu
    · rcases eq_or_lt_of_le hk with rfl | hkN
      · rw [hxN]; exact hμv
      · refine hsing (x k) ⟨?_, ?_⟩
        · have : u < x k := by simp only [x]; nlinarith [hh_pos, (Nat.cast_pos.mpr hk0 : (0 : ℝ) < k)]
          linarith [Real.pi_pos]
        · have : x k < x N := by simp only [x]; nlinarith [hh_pos, (Nat.cast_lt.mpr hkN : (k : ℝ) < N)]
          linarith [hxN]
  have hIoo_sub : ∀ k < N, Ioo (x k) (x (k + 1)) ⊆ Icc u v := fun k hk θ hθ =>
    ⟨le_trans (hx_mem k hk.le).1 hθ.1.le, le_trans hθ.2.le (hx_mem (k + 1) hk).2⟩
  have hIcc_ae : Icc u v =ᵐ[μ] ⋃ k ∈ Finset.range N, Ioo (x k) (x (k + 1)) := by
    have hsub1 : (⋃ k ∈ Finset.range N, Ioo (x k) (x (k + 1))) ⊆ Icc u v :=
      iUnion₂_subset fun k hk => hIoo_sub k (Finset.mem_range.mp hk)
    have hsub2 : Icc u v \ (⋃ k ∈ Finset.range N, Ioo (x k) (x (k + 1))) ⊆
        ⋃ k ∈ Finset.range (N + 1), ({x k} : Set ℝ) := by
      intro θ ⟨hθ, hnot⟩
      -- Find `k = ⌊(θ - u) / h⌋ ≤ N`
      by_cases hθv : θ = v
      · exact mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self N)) (by rw [hxN]; exact hθv)
      · have hlt_v : θ < v := lt_of_le_of_ne hθ.2 hθv
        have hq0 : 0 ≤ (θ - u) / h := div_nonneg (sub_nonneg.mpr hθ.1) hh_pos.le
        have hqN : (θ - u) / h < (N : ℝ) := by
          rw [div_lt_iff₀ hh_pos]
          have : (N : ℝ) * h = v - u := by simp only [h]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNpos.ne')
          linarith
        let k : ℕ := ⌊(θ - u) / h⌋₊
        have hk_lt : k < N := by
          have : (k : ℝ) ≤ (θ - u) / h := Nat.floor_le hq0
          exact Nat.cast_lt.mp (lt_of_le_of_lt this hqN)
        have hxk_le : x k ≤ θ := by
          have := (le_div_iff₀ hh_pos).mp (Nat.floor_le hq0)
          simp only [x]; linarith
        have hlt_xk1 : θ < x (k + 1) := by
          have := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((θ - u) / h))
          simp only [x, Nat.cast_add, Nat.cast_one]; linarith
        rcases eq_or_lt_of_le hxk_le with hEq | hgt
        · exact mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk_lt)) hEq.symm
        · exfalso
          exact hnot (mem_biUnion (Finset.mem_range.mpr hk_lt) ⟨hgt, hlt_xk1⟩)
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have h0 : μ (⋃ k ∈ Finset.range (N + 1), ({x k} : Set ℝ)) = 0 :=
        (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k hk =>
          hpts0 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      exact measure_mono_null hsub2 h0
    · rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty]
  have hdisj : PairwiseDisjoint (Finset.range N : Set ℕ) (fun k => Ioo (x k) (x (k + 1))) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro θ hθi hθj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : x (i + 1) ≤ x j := by
        simp only [x]; nlinarith [hh_pos, (Nat.cast_le.mpr hlt : ((i + 1 : ℕ) : ℝ) ≤ j)]
      linarith [hθi.2, hθj.1]
    · have : x (j + 1) ≤ x i := by
        simp only [x]; nlinarith [hh_pos, (Nat.cast_le.mpr hgt : ((j + 1 : ℕ) : ℝ) ≤ i)]
      linarith [hθj.2, hθi.1]
  have hg_int_μ : IntegrableOn g (Icc u v) μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    exact Integrable.mono' (integrableOn_const (C := C) (by simp))
      (hg_cont.aestronglyMeasurable measurableSet_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  have hLHS_sum : ∫ θ in Icc u v, g θ ∂μ =
      ∑ k ∈ Finset.range N, ∫ θ in Ioo (x k) (x (k + 1)), g θ ∂μ := by
    rw [setIntegral_congr_set hIcc_ae,
      integral_biUnion_finset (Finset.range N) (fun k _ => measurableSet_Ioo) hdisj
        (fun k hk => hg_int_μ.mono_set (hIoo_sub k (Finset.mem_range.mp hk)))]
  -- Also split `∫ u..v, g` into `∑ k ∈ Finset.range N, ∫ x k..x (k + 1), g`!
  have hRHS_sum : ∫ θ in u..v, g θ = ∑ k ∈ Finset.range N, ∫ θ in (x k)..(x (k + 1)), g θ := by
    rw [← hx0, ← hxN]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk =>
      (hg_cont.mono (by
        rw [uIcc_of_le (by simp only [x, Nat.cast_add, Nat.cast_one]; linarith)]
        exact fun θ hθ => ⟨le_trans (hx_mem k hk.le).1 hθ.1, le_trans hθ.2 (hx_mem (k + 1) hk).2⟩)).intervalIntegrable).symm
  -- On each piece `k < N`, for every `θ ∈ Ioo (x k) (x (k + 1))`, `g θ ≤ g (x k) + ε / (v - u)`,
  -- and for every `θ ∈ Icc (x k) (x (k + 1))`, `g (x k) - ε / (v - u) ≤ g θ`!
  -- Wait: use `ε / (2 * (v - u))` or simpler: `g θ ≤ g (x k) + ε / (v - u)` gives
  -- `∫ in Ioo, g ∂μ ≤ (g(x k) + η) * (h/2)` and `g(x k) * h ≤ ∫ x_k..x_{k+1} g + η * h`,
  -- so `∫ in Ioo, g ∂μ ≤ (1/2) ∫ x_k..x_{k+1} g + η * h`, summing to `(1/2) ∫ u..v g + η * (v - u) = (1/2) ∫ u..v g + ε`!!
  have hpiece : ∀ k ∈ Finset.range N,
      ∫ θ in Ioo (x k) (x (k + 1)), g θ ∂μ ≤
        (1 / 2 : ℝ) * (∫ θ in (x k)..(x (k + 1)), g θ) + (ε / (v - u)) * h := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hxk_lt : x k < x (k + 1) := by simp only [x, Nat.cast_add, Nat.cast_one]; linarith
    have hlen : x (k + 1) - x k = h := by simp only [x, Nat.cast_add, Nat.cast_one]; ring
    have hμ_le : μ.real (Ioo (x k) (x (k + 1))) ≤ (1 / 2 : ℝ) * h := by
      have hx1 : -Real.pi < x k := by linarith [(hx_mem k hkN.le).1, Real.pi_pos]
      have hx2_le : x (k + 1) ≤ Real.pi := (hx_mem (k + 1) hkN).2.trans hv
      -- Approximate `Ioo (x k) (x (k + 1))` from inside by `Ioo (x k) (x (k + 1) - h / (m + 2))` (works even if `x (k + 1) = π`!)
      let seq : ℕ → Set ℝ := fun m => Ioo (x k) (x (k + 1) - h / ((m : ℝ) + 2))
      have hmono : Monotone seq := fun m₁ m₂ hm =>
        Ioo_subset_Ioo_right (by
          have h1 : h / ((m₂ : ℝ) + 2) ≤ h / ((m₁ : ℝ) + 2) :=
            div_le_div_of_nonneg_left hh_pos.le (by positivity) (by gcongr)
          linarith)
      have hunion : (⋃ m : ℕ, seq m) = Ioo (x k) (x (k + 1)) := by
        ext θ
        simp only [mem_iUnion, seq, mem_Ioo]
        constructor
        · rintro ⟨m, h1, h2⟩
          exact ⟨h1, lt_trans h2 (by linarith [div_pos hh_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2)])⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨m, hm⟩ := exists_nat_gt (h / (x (k + 1) - θ))
          refine ⟨m, h1, ?_⟩
          have hpos' : 0 < x (k + 1) - θ := sub_pos.mpr h2
          have hlt : h / ((m : ℝ) + 2) < x (k + 1) - θ := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hpos').mp hm
            nlinarith
          linarith
      have hterm : ∀ m : ℕ, μ (seq m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * h) := fun m => by
        have hsub_pos : 0 < h / ((m : ℝ) + 2) := div_pos hh_pos (by positivity)
        have hlt_right : x (k + 1) - h / ((m : ℝ) + 2) < Real.pi := by linarith
        have hlt_mid : x k < x (k + 1) - h / ((m : ℝ) + 2) := by
          have : h / ((m : ℝ) + 2) < h := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          linarith
        have h1 := hIoo (x k) (x (k + 1) - h / ((m : ℝ) + 2)) hx1 hlt_mid hlt_right
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)] at h1
        exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith))
      have hle_enn : μ (Ioo (x k) (x (k + 1))) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * h) := by
        rw [← hunion, hmono.measure_iUnion]
        exact iSup_le hterm
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn
    have hupper : ∀ θ ∈ Ioo (x k) (x (k + 1)), g θ ≤ g (x k) + ε / (v - u) := by
      intro θ hθ
      have hdist : dist θ (x k) < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hθ.1)]
        linarith [hθ.2, hlen, hh_lt]
      have hd := hδ θ (hIoo_sub k hkN hθ) (x k) (hx_mem k hkN.le) hdist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    have hlower : ∀ θ ∈ Icc (x k) (x (k + 1)), g (x k) - ε / (v - u) ≤ g θ := by
      intro θ hθ
      have hdist : dist θ (x k) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1)]
        linarith [hθ.2, hlen, hh_lt]
      have hmem : θ ∈ Icc u v := ⟨le_trans (hx_mem k hkN.le).1 hθ.1, le_trans hθ.2 (hx_mem (k + 1) hkN).2⟩
      have hd := hδ θ hmem (x k) (hx_mem k hkN.le) hdist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hA : ∫ θ in Ioo (x k) (x (k + 1)), g θ ∂μ ≤ (g (x k) + ε / (v - u)) * ((1 / 2 : ℝ) * h) := by
      have hconst : ∫ _ in Ioo (x k) (x (k + 1)), (g (x k) + ε / (v - u)) ∂μ =
          (g (x k) + ε / (v - u)) * μ.real (Ioo (x k) (x (k + 1))) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hle1 : ∫ θ in Ioo (x k) (x (k + 1)), g θ ∂μ ≤
          (g (x k) + ε / (v - u)) * μ.real (Ioo (x k) (x (k + 1))) := by
        rw [← hconst]
        exact setIntegral_mono_on (hg_int_μ.mono_set (hIoo_sub k hkN))
          (integrableOn_const (by simp)) measurableSet_Ioo hupper
      have hnn : 0 ≤ g (x k) + ε / (v - u) := add_nonneg (hg_nn (x k) (hx_mem k hkN.le)) hη_pos.le
      exact hle1.trans (mul_le_mul_of_nonneg_left hμ_le hnn)
    have hB : (g (x k) - ε / (v - u)) * h ≤ ∫ θ in (x k)..(x (k + 1)), g θ := by
      have hconst : ∫ _ in (x k)..(x (k + 1)), (g (x k) - ε / (v - u)) = (g (x k) - ε / (v - u)) * h := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hxk_lt.le intervalIntegrable_const ?_ hlower
      exact (hg_cont.mono (by
        rw [uIcc_of_le hxk_lt.le]
        exact fun θ hθ => ⟨le_trans (hx_mem k hkN.le).1 hθ.1, le_trans hθ.2 (hx_mem (k + 1) hkN).2⟩)).intervalIntegrable
    linarith
  rw [hLHS_sum, hRHS_sum, Finset.mul_sum]
  calc
    ∑ k ∈ Finset.range N, ∫ θ in Ioo (x k) (x (k + 1)), g θ ∂μ
      ≤ ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) * (∫ θ in (x k)..(x (k + 1)), g θ) + (ε / (v - u)) * h) :=
        Finset.sum_le_sum hpiece
    _ = ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * (∫ θ in (x k)..(x (k + 1)), g θ) +
        (N : ℝ) * ((ε / (v - u)) * h) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * (∫ θ in (x k)..(x (k + 1)), g θ) + ε := by
        congr 1
        simp only [h]
        have hvu : v - u ≠ 0 := (sub_pos.mpr huv).ne'
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
        field_simp [hvu, hNne]

end BezdekCap


