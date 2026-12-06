/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Hypotheses
public import BezdekCap.Proofs.SphereMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory Filter BigOperators
open scoped InnerProductSpace ContDiff Topology Pointwise

/-! ### Helper: `sphereMeasure` and `rimMeasure` support, measurability, and integrability -/

lemma isClosed_of_isClosedSphericallyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} (hK : IsClosedSphericallyConvex K) :
    IsClosed K := by
  rcases hK with ⟨C, _, hC, _, _, rfl⟩
  exact hC.1.inter Metric.isClosed_sphere

lemma measurableSet_of_isClosedSphericallyConvex {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsClosedSphericallyConvex K) :
    MeasurableSet K :=
  (isClosed_of_isClosedSphericallyConvex hK).measurableSet

lemma measurableSet_sphericalCapRim {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ) :
    MeasurableSet (sphericalCapRim o a) := by
  have hcl : IsClosed {x : EuclideanSpace ℝ (Fin (d + 1)) | ⟪x, o⟫_ℝ = Real.cos a} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet

lemma ae_mem_unitSphere_sphereMeasure (d : ℕ) :
    ∀ᵐ X ∂(sphereMeasure d), X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
  unfold sphereMeasure unitSphere
  rw [ae_iff]
  change (Measure.map Subtype.val volume.toSphere) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)ᶜ = 0
  rw [Measure.map_apply (measurableEmbedding_unitSphere_val d).measurable
    Metric.isClosed_sphere.measurableSet.compl]
  have hpre : (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → _) ⁻¹'
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)ᶜ = ∅ := by
    ext X; simp
  rw [hpre, measure_empty]

lemma ae_mem_sphericalCapRim_rimMeasure {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (a : ℝ) :
    ∀ᵐ X ∂(rimMeasure d o a), X ∈ sphericalCapRim o a := by
  have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hrim_meas : MeasurableSet (sphericalCapRim o a) := measurableSet_sphericalCapRim o a
  unfold rimMeasure
  rw [ae_iff, Measure.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (Real.sin a ^ (d - 1)) *
      (Measure.map (rimMap o a) (subspaceVolume (Submodule.span ℝ ({o} : Set _))ᗮ).toSphere)
        (sphericalCapRim o a)ᶜ = 0
  rw [Measure.map_apply (rimMap_measurable o a) hrim_meas.compl]
  have hpre : rimMap o a ⁻¹' (sphericalCapRim o a)ᶜ = ∅ := by
    ext ξ
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not,
      sphericalCapRim, unitSphere, mem_ofPred_eq, mem_sphere_zero_iff_norm, rimMap]
    have hξnorm : ‖(ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ξ.2
    have hξorth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), o⟫_ℝ = 0 := by
      have hmem := ξ.1.2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      exact hmem
    constructor
    · have hsq : ‖Real.cos a • o + Real.sin a • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, ho_norm, hξnorm, mul_one, mul_one,
          inner_smul_left, inner_smul_right, real_inner_comm, hξorth]
        simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (Real.cos a • o + Real.sin a • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))]
    · rw [inner_add_left, inner_smul_left, inner_smul_left, hξorth, real_inner_self_eq_norm_sq, ho_norm]
      simp
  rw [hpre, measure_empty, mul_zero]

lemma ae_mem_unitSphere_rimMeasure {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (a : ℝ) :
    ∀ᵐ X ∂(rimMeasure d o a), X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) :=
  (ae_mem_sphericalCapRim_rimMeasure o ho a).mono fun _ h => h.1

lemma integrableOn_of_continuousOn_unitSphere {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure (EuclideanSpace ℝ (Fin (d + 1)))} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ X ∂μ, X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {g : EuclideanSpace ℝ (Fin (d + 1)) → F}
    (hg : ContinuousOn g (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    IntegrableOn g K μ := by
  have hcomp : IsCompact (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := isCompact_sphere 0 1
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg
  refine Integrable.mono' (integrable_const C) ?_ ?_
  · have hmeas : AEStronglyMeasurable g (μ.restrict (unitSphere (EuclideanSpace ℝ (Fin (d + 1))))) :=
      hg.aestronglyMeasurable Metric.isClosed_sphere.measurableSet
    have hEq : μ.restrict (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) = μ :=
      Measure.restrict_eq_self_of_ae_mem hsupp
    rw [hEq] at hmeas
    exact hmeas.mono_measure Measure.restrict_le_self
  · exact (ae_restrict_of_ae hsupp).mono fun X hX => hC X hX

/-- Helper: `⟪∫ X in S, X ∂μ, v⟫ = ∫ X in S, ⟪X, v⟫ ∂μ`. -/
lemma inner_setIntegral_id {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin (d + 1)))}
    {S : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hint : IntegrableOn (fun X : EuclideanSpace ℝ (Fin (d + 1)) => X) S μ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪∫ X in S, X ∂μ, v⟫_ℝ = ∫ X in S, ⟪X, v⟫_ℝ ∂μ := by
  have h := (innerSL ℝ v).integral_comp_comm hint
  simp only [innerSL_apply_apply] at h
  rw [real_inner_comm, ← h]
  congr 1; ext X; exact real_inner_comm X v

/-- Helper: `X - proj_E X ∈ E^⊥` and `‖proj_E X‖ ≤ ‖X‖`. -/
lemma sub_proj_mem_orthogonal {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (X : EuclideanSpace ℝ (Fin (d + 1))) :
    X - (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1))) ∈ Eᗮ := by
  have hval : (Eᗮ.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1))) =
      X - (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1))) :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_orthogonal (K := E) X)
  rw [← hval]
  exact (Eᗮ.orthogonalProjectionOnto X).2

lemma projNorm_le_norm {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (X : EuclideanSpace ℝ (Fin (d + 1))) :
    projNorm E X ≤ ‖X‖ := by
  let pE : EuclideanSpace ℝ (Fin (d + 1)) := E.orthogonalProjectionOnto X
  have horth : ⟪pE, X - pE⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal E _).mp (sub_proj_mem_orthogonal E X) pE (E.orthogonalProjectionOnto X).2
  have hsq : ‖pE‖ ^ 2 + ‖X - pE‖ ^ 2 = ‖X‖ ^ 2 := by
    have := norm_add_sq_real pE (X - pE)
    rw [add_sub_cancel, horth] at this
    linarith
  have hle : ‖pE‖ ^ 2 ≤ ‖X‖ ^ 2 := by nlinarith [sq_nonneg ‖X - pE‖]
  change ‖pE‖ ≤ ‖X‖
  nlinarith [norm_nonneg pE, norm_nonneg X]

/-- `sphereMeasure d` assigns measure `0` to any proper linear subspace `W`. -/
lemma sphereMeasure_submodule_eq_zero {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (hW : W ≠ ⊤) :
    sphereMeasure d (W : Set (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  unfold sphereMeasure
  rw [Measure.map_apply (measurableEmbedding_unitSphere_val d).measurable
    W.closed_of_finiteDimensional.measurableSet]
  let fval : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → EuclideanSpace ℝ (Fin (d + 1)) :=
    Subtype.val
  have hmeas : MeasurableSet (fval ⁻¹' (W : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    (measurableEmbedding_unitSphere_val d).measurable W.closed_of_finiteDimensional.measurableSet
  rw [Measure.toSphere_apply' _ hmeas]
  have hsub : Ioo (0 : ℝ) 1 • (fval '' (fval ⁻¹' (W : Set (EuclideanSpace ℝ (Fin (d + 1)))))) ⊆
      (W : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rintro _ ⟨t, _, x, ⟨y, hy, rfl⟩, rfl⟩
    exact W.smul_mem t hy
  have hvol0 : volume (W : Set (EuclideanSpace ℝ (Fin (d + 1)))) = 0 :=
    Measure.addHaar_submodule volume W hW
  have h0 : volume (Ioo (0 : ℝ) 1 • (fval '' (fval ⁻¹' (W : Set (EuclideanSpace ℝ (Fin (d + 1))))))) = 0 :=
    measure_mono_null hsub hvol0
  rw [h0, mul_zero]

/-- For a 2D subspace `E ⊂ ℝ^{d+1}`, `s(X) = projNorm E X > 0` holds `sphereMeasure`-a.e. -/
lemma ae_projNorm_pos_sphereMeasure {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (hE : Module.finrank ℝ E = 2) :
    ∀ᵐ X ∂(sphereMeasure d), 0 < projNorm E X := by
  have hEorth : Eᗮ ≠ ⊤ := by
    intro htop
    have hsum := Submodule.finrank_add_finrank_orthogonal E
    rw [hE, htop, finrank_top] at hsum
    omega
  have hnull : sphereMeasure d (Eᗮ : Set (EuclideanSpace ℝ (Fin (d + 1)))) = 0 :=
    sphereMeasure_submodule_eq_zero Eᗮ hEorth
  have hsub : {X : EuclideanSpace ℝ (Fin (d + 1)) | ¬ 0 < projNorm E X} ⊆
      (Eᗮ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro X hX
    simp only [mem_ofPred_eq, not_lt] at hX
    have h0 : projNorm E X = 0 := le_antisymm hX (norm_nonneg _)
    unfold projNorm at h0
    rw [norm_eq_zero] at h0
    have hproj : E.orthogonalProjectionOnto X = 0 := Subtype.ext h0
    exact (Submodule.orthogonalProjectionOnto_eq_zero_iff).mp hproj
  rw [ae_iff]
  exact measure_mono_null hsub hnull

/-! ### `QFuncD ≠ 0` and well-defined centroid -/

lemma QFuncD_inner_o_pos {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    (hvol : 0 < (sphereMeasure d).real K) :
    0 < ⟪QFuncD d o a K, o⟫_ℝ := by
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hcot : 0 < Real.cot a := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos hcos (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith))
  have hKmeas : MeasurableSet K := measurableSet_of_isClosedSphericallyConvex hK
  have hAmeas : MeasurableSet (K ∩ sphericalCapRim o a) :=
    hKmeas.inter (measurableSet_sphericalCapRim o a)
  have hintK : IntegrableOn (fun X : EuclideanSpace ℝ (Fin (d + 1)) => X) K (sphereMeasure d) :=
    integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure d) continuous_id.continuousOn K
  have hintA : IntegrableOn (fun X : EuclideanSpace ℝ (Fin (d + 1)) => X)
      (K ∩ sphericalCapRim o a) (rimMeasure d o a) :=
    integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho a) continuous_id.continuousOn _
  have hinnerK : ⟪∫ X in K, X ∂(sphereMeasure d), o⟫_ℝ = ∫ X in K, ⟪X, o⟫_ℝ ∂(sphereMeasure d) :=
    inner_setIntegral_id hintK o
  have hinnerA : ⟪∫ X in K ∩ sphericalCapRim o a, X ∂(rimMeasure d o a), o⟫_ℝ =
      ∫ X in K ∩ sphericalCapRim o a, ⟪X, o⟫_ℝ ∂(rimMeasure d o a) :=
    inner_setIntegral_id hintA o
  have hK_ge : Real.cos a * (sphereMeasure d).real K ≤ ∫ X in K, ⟪X, o⟫_ℝ ∂(sphereMeasure d) := by
    have hconst : ∫ _ in K, Real.cos a ∂(sphereMeasure d) = Real.cos a * (sphereMeasure d).real K := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp))
      (integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure d)
        (continuous_id.inner continuous_const).continuousOn K)
      hKmeas (fun X hX => (hKsub hX).2)
  have hA_ge : 0 ≤ ∫ X in K ∩ sphericalCapRim o a, ⟪X, o⟫_ℝ ∂(rimMeasure d o a) :=
    setIntegral_nonneg hAmeas fun X hX => le_trans hcos.le (hKsub hX.1).2
  unfold QFuncD
  rw [inner_add_left, inner_smul_left, inner_smul_left, hinnerK, hinnerA]
  simp only [RCLike.conj_to_real]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1 : 0 < (d : ℝ) * (Real.cos a * (sphereMeasure d).real K) := by positivity
  have h2 : (d : ℝ) * (Real.cos a * (sphereMeasure d).real K) ≤
      (d : ℝ) * ∫ X in K, ⟪X, o⟫_ℝ ∂(sphereMeasure d) :=
    mul_le_mul_of_nonneg_left hK_ge hd_pos.le
  have h3 : 0 ≤ Real.cot a * ∫ X in K ∩ sphericalCapRim o a, ⟪X, o⟫_ℝ ∂(rimMeasure d o a) :=
    mul_nonneg hcot.le hA_ge
  linarith

lemma QFuncD_ne_zero {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    (hvol : 0 < (sphereMeasure d).real K) :
    QFuncD d o a K ≠ 0 := by
  intro h0
  have hpos := QFuncD_inner_o_pos hd ha0 ha ho hK hKsub hvol
  rw [h0, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-! ### Exact spherical gradient formulas on `S^d` -/

lemma hasFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun z : E => ‖z‖) ((‖x‖)⁻¹ • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt hpos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have heq : (Real.sqrt ∘ fun z : E => ‖z‖ ^ 2) = fun z : E => ‖z‖ := by
    ext z; exact Real.sqrt_sq (norm_nonneg z)
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext w
  rw [Real.sqrt_sq (norm_nonneg x)]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hxn]

lemma hasFDerivAt_radialUnit {d : ℕ} {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) => (‖z‖)⁻¹ • z)
      (ContinuousLinearMap.id ℝ _ - (innerSL ℝ X).smulRight X) X := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hXne : X ≠ 0 := by intro h; simp [h] at hXn
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) => ‖z‖)
      (innerSL ℝ X) X := by
    simpa [hXn] using hasFDerivAt_norm_of_ne_zero hXne
  have hinv_d : HasDerivAt (fun t : ℝ => t⁻¹) (-(‖X‖ ^ 2)⁻¹) ‖X‖ :=
    hasDerivAt_inv (by rw [hXn]; exact one_ne_zero)
  have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) => (‖z‖)⁻¹)
      (-(innerSL ℝ X)) X := by
    refine (hinv_d.comp_hasFDerivAt X hnorm).congr_fderiv ?_
    ext w
    simp [hXn]
  have hsmul := hinv.smul (hasFDerivAt_id X)
  refine hsmul.congr_fderiv ?_
  ext w
  simp only [sub_apply, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, innerSL_apply_apply,
    hXn, inv_one, one_smul, neg_smul]
  abel

lemma hasGradientAt_radialZeroExt_inner {d : ℕ}
    (v : EuclideanSpace ℝ (Fin (d + 1)))
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    HasGradientAt (radialZeroExt (fun Y => ⟪Y, v⟫_ℝ)) (v - ⟪X, v⟫_ℝ • X) X := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hXne : X ≠ 0 := by intro h; simp [h] at hXn
  have hev : radialZeroExt (fun Y => ⟪Y, v⟫_ℝ) =ᶠ[𝓝 X]
      fun z => ⟪(‖z‖)⁻¹ • z, v⟫_ℝ := by
    filter_upwards [isOpen_ne.mem_nhds hXne] with z hz
    simp [radialZeroExt, hz]
  refine HasGradientAt.congr_of_eventuallyEq ?_ hev
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) => ⟪z, v⟫_ℝ)
      (innerSL ℝ v) ((‖X‖)⁻¹ • X) := by
    have h := (innerSL ℝ v).hasFDerivAt (x := (‖X‖)⁻¹ • X)
    have heq : (⇑(innerSL ℝ v) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) = fun z => ⟪z, v⟫_ℝ := by
      ext z; exact real_inner_comm z v
    rwa [heq] at h
  have hcomp := HasFDerivAt.comp (f := fun z : EuclideanSpace ℝ (Fin (d + 1)) => (‖z‖)⁻¹ • z)
    X hlin (hasFDerivAt_radialUnit hX)
  refine hcomp.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real]
  rw [inner_sub_right, inner_smul_right, real_inner_comm v X]
  ring

lemma hasGradientAt_radialZeroExt_projNorm {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (hs : 0 < projNorm E X) :
    HasGradientAt (radialZeroExt (projNorm E))
      ((projNorm E X)⁻¹ • (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1))) -
        projNorm E X • X) X := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hXne : X ≠ 0 := by intro h; simp [h] at hXn
  have hev : radialZeroExt (projNorm E) =ᶠ[𝓝 X]
      fun z => projNorm E ((‖z‖)⁻¹ • z) := by
    filter_upwards [isOpen_ne.mem_nhds hXne] with z hz
    simp [radialZeroExt, hz]
  refine HasGradientAt.congr_of_eventuallyEq ?_ hev
  rw [hasGradientAt_iff_hasFDerivAt]
  let P : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    E.subtypeL.comp E.orthogonalProjectionOnto
  have hPXne : P X ≠ 0 := by
    intro h0
    have : projNorm E X = 0 := by
      change ‖P X‖ = 0
      rw [h0, norm_zero]
    linarith
  have hnormP : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖P y‖)
      ((‖P X‖)⁻¹ • (innerSL ℝ (P X)).comp P) X := by
    have hn := hasFDerivAt_norm_of_ne_zero hPXne
    refine (hn.comp X P.hasFDerivAt).congr_fderiv ?_
    ext w
    simp [smul_eq_mul]
  have hunitX : (‖X‖)⁻¹ • X = X := by simp [hXn]
  have hnormP' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖P y‖)
      ((‖P X‖)⁻¹ • (innerSL ℝ (P X)).comp P) ((‖X‖)⁻¹ • X) := by
    rwa [hunitX]
  have hcomp := HasFDerivAt.comp (f := fun z : EuclideanSpace ℝ (Fin (d + 1)) => (‖z‖)⁻¹ • z)
    X hnormP' (hasFDerivAt_radialUnit hX)
  refine hcomp.congr_fderiv ?_
  ext w
  have hPself : ⟪P X, X⟫_ℝ = ‖P X‖ ^ 2 := by
    have horth : ⟪P X, X - P X⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal E _).mp (sub_proj_mem_orthogonal E X) (P X) (E.orthogonalProjectionOnto X).2
    rw [inner_sub_right] at horth
    rw [sub_eq_zero.mp horth, real_inner_self_eq_norm_sq]
  have hPsym : ⟪P X, P w⟫_ℝ = ⟪P X, w⟫_ℝ := by
    have horth : ⟪P X, w - P w⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal E _).mp (sub_proj_mem_orthogonal E w) (P X) (E.orthogonalProjectionOnto X).2
    rw [inner_sub_right] at horth
    exact (sub_eq_zero.mp horth).symm
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, map_sub, map_smul,
    hPsym, real_inner_self_eq_norm_sq]
  change (projNorm E X)⁻¹ * ⟪P X, w⟫_ℝ - ⟪X, w⟫_ℝ * ((projNorm E X)⁻¹ * (projNorm E X) ^ 2) =
    (projNorm E X)⁻¹ * ⟪P X, w⟫_ℝ - projNorm E X * ⟪X, w⟫_ℝ
  have hsne : projNorm E X ≠ 0 := hs.ne'
  field_simp [hsne]

lemma hasGradientAt_radialZeroExt_comp_projNorm {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {g : ℝ → ℝ} {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (hs : 0 < projNorm E X)
    (hg : DifferentiableAt ℝ g (projNorm E X)) :
    HasGradientAt (radialZeroExt (fun Y => g (projNorm E Y)))
      (deriv g (projNorm E X) •
        ((projNorm E X)⁻¹ • (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1))) -
          projNorm E X • X)) X := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hXne : X ≠ 0 := by intro h; simp [h] at hXn
  have hev : radialZeroExt (fun Y => g (projNorm E Y)) =ᶠ[𝓝 X]
      fun z => g (radialZeroExt (projNorm E) z) := by
    filter_upwards [isOpen_ne.mem_nhds hXne] with z hz
    simp [radialZeroExt, hz]
  refine HasGradientAt.congr_of_eventuallyEq ?_ hev
  rw [hasGradientAt_iff_hasFDerivAt]
  have hs_val : radialZeroExt (projNorm E) X = projNorm E X := by
    simp [radialZeroExt, hXne, hXn]
  have hf1 : HasFDerivAt (radialZeroExt (projNorm E)) _ X :=
    (hasGradientAt_radialZeroExt_projNorm E hX hs).hasFDerivAt
  have hf2 : HasDerivAt g (deriv g (projNorm E X)) (radialZeroExt (projNorm E) X) := by
    rw [hs_val]; exact hg.hasDerivAt
  refine (hf2.comp_hasFDerivAt X hf1).congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

lemma sphericalGrad_sub_smul_comp_projNorm {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (v : EuclideanSpace ℝ (Fin (d + 1))) (b : ℝ) {g : ℝ → ℝ}
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (hs : 0 < projNorm E X)
    (hg : DifferentiableAt ℝ g (projNorm E X)) :
    sphericalGrad (fun Y => ⟪Y, v⟫_ℝ - b * g (projNorm E Y)) X =
      (v - ⟪X, v⟫_ℝ • X) -
      (b * deriv g (projNorm E X)) •
        ((projNorm E X)⁻¹ • (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1))) -
          projNorm E X • X) := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hXne : X ≠ 0 := by intro h; simp [h] at hXn
  have hev : radialZeroExt (fun Y => ⟪Y, v⟫_ℝ - b * g (projNorm E Y)) =ᶠ[𝓝 X]
      fun z => radialZeroExt (fun Y => ⟪Y, v⟫_ℝ) z - b * radialZeroExt (fun Y => g (projNorm E Y)) z := by
    filter_upwards [isOpen_ne.mem_nhds hXne] with z hz
    simp [radialZeroExt, hz]
  have hf1 := (hasGradientAt_radialZeroExt_inner v hX).hasFDerivAt
  have hf2 := (hasGradientAt_radialZeroExt_comp_projNorm E hX hs hg).hasFDerivAt.const_smul b
  have hsub : HasGradientAt (radialZeroExt (fun Y => ⟪Y, v⟫_ℝ - b * g (projNorm E Y)))
      ((v - ⟪X, v⟫_ℝ • X) -
        (b * deriv g (projNorm E X)) •
          ((projNorm E X)⁻¹ • (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1))) -
            projNorm E X • X)) X := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hf1.sub hf2).congr_of_eventuallyEq hev |>.congr_fderiv ?_
    ext w
    simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul, mul_assoc]
  exact hsub.gradient

/-! ### Two-weight admissibility (`m₀` and `m₁`) for all `d ≥ 3` -/

/-- Constant weight `m₀(r) = d / (2(d + 1))`. -/
def weightM0 (d : ℕ) (_r : ℝ) : ℝ := (d : ℝ) / (2 * ((d : ℝ) + 1))

/-- Second weight `m₁(r) = 1 / (1 + r) - d / (2(d + 1))`. -/
def weightM1 (d : ℕ) (r : ℝ) : ℝ := (1 + r)⁻¹ - (d : ℝ) / (2 * ((d : ℝ) + 1))

lemma weightM0_pos {d : ℕ} (hd : 3 ≤ d) (r : ℝ) : 0 < weightM0 d r := by
  unfold weightM0
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  positivity

lemma weightM1_pos {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 + 1 / (d : ℝ)) :
    0 < weightM1 d r := by
  unfold weightM1
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1r : 0 < 1 + r := by linarith
  have hden : 0 < 2 * ((d : ℝ) + 1) := by linarith
  rw [sub_pos, inv_eq_one_div, div_lt_div_iff₀ hden h1r, one_mul]
  have hmul : (d : ℝ) * (1 + r) ≤ (d : ℝ) * (2 + 1 / (d : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsimp : (d : ℝ) * (2 + 1 / (d : ℝ)) = 2 * (d : ℝ) + 1 := by
    field_simp [(by linarith : (d : ℝ) ≠ 0)]
  linarith

lemma weightM0_admissible {d : ℕ} (hd : 3 ≤ d) :
    let ε₀ : ℝ := 1 / (d : ℝ)
    0 < ε₀ ∧
    ContDiffOn ℝ ∞ (weightM0 d) (Icc 0 (1 + ε₀)) ∧
    (∀ r ∈ Icc 0 (1 + ε₀), 0 < weightM0 d r) ∧
    ConvexOn ℝ (Icc 0 (1 + ε₀)) (fun r => (weightM0 d r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) ∧
    MonotoneOn (fun r => (weightM0 d r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)) := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine ⟨by positivity, contDiffOn_const, fun r _ => weightM0_pos hd r, ?_, fun _ _ _ _ _ => le_rfl⟩
  exact convexOn_const (((d : ℝ) / (2 * ((d : ℝ) + 1))) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (convex_Icc _ _)

lemma deriv_weightM1 {d : ℕ} {r : ℝ} (hr : 1 + r ≠ 0) :
    HasDerivAt (weightM1 d) (-((1 + r) ^ 2)⁻¹) r := by
  unfold weightM1
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 r := (hasDerivAt_id r).const_add 1
  have h2 : HasDerivAt (fun x : ℝ => (1 + x)⁻¹) (-((1 + r) ^ 2)⁻¹) r := by
    refine (h1.inv hr).congr_deriv ?_
    ring
  exact h2.sub_const ((d : ℝ) / (2 * ((d : ℝ) + 1)))

lemma weightM1_admissible {d : ℕ} (hd : 3 ≤ d) :
    let ε₀ : ℝ := 1 / (d : ℝ)
    0 < ε₀ ∧
    ContDiffOn ℝ ∞ (weightM1 d) (Icc 0 (1 + ε₀)) ∧
    (∀ r ∈ Icc 0 (1 + ε₀), 0 < weightM1 d r) ∧
    ConvexOn ℝ (Icc 0 (1 + ε₀)) (fun r => (weightM1 d r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) ∧
    MonotoneOn (fun r => (weightM1 d r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)) := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let ε₀ : ℝ := 1 / (d : ℝ)
  have hε₀ : 0 < ε₀ := by positivity
  have hmSmooth : ContDiffOn ℝ ∞ (weightM1 d) (Icc 0 (1 + ε₀)) := by
    unfold weightM1
    refine ContDiffOn.sub ?_ contDiffOn_const
    exact (contDiffOn_const.add contDiffOn_id).inv fun r hr => by
      dsimp only [Pi.add_apply, id_eq]; linarith [hr.1]
  have hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < weightM1 d r :=
    fun r hr => weightM1_pos hd hr.1 hr.2
  let N : ℝ := (d : ℝ) + 1
  let p : ℝ := -(1 : ℝ) / N
  let g : ℝ → ℝ := fun r => (weightM1 d r) ^ p
  have hN : 0 < N := by linarith
  have hg_deriv : ∀ r ∈ Icc 0 (1 + ε₀),
      HasDerivAt g ((1 / N) * (weightM1 d r) ^ (p - 1) * ((1 + r) ^ 2)⁻¹) r := by
    intro r hr
    have h1r : 1 + r ≠ 0 := by linarith [hr.1]
    have hmp : 0 < weightM1 d r := hmPos r hr
    have hd_m : HasDerivAt (weightM1 d) (-((1 + r) ^ 2)⁻¹) r := deriv_weightM1 h1r
    have hd_g := hd_m.rpow_const (p := p) (Or.inl hmp.ne')
    convert hd_g using 1
    simp only [p]
    ring
  have hgMono : MonotoneOn g (Icc 0 (1 + ε₀)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun r hr => (hg_deriv r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hg_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hg_deriv r hr').deriv]
      have hmp : 0 < weightM1 d r := hmPos r hr'
      have h1r : 0 < 1 + r := by linarith [hr'.1]
      positivity
  have hgConv : ConvexOn ℝ (Icc 0 (1 + ε₀)) g := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) ?_ ?_ ?_ ?_
    · exact fun r hr => (hg_deriv r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hg_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      have hnhds : Ioo 0 (1 + ε₀) ∈ 𝓝 r := isOpen_Ioo.mem_nhds (by simpa [interior_Icc] using hr)
      have hev : deriv g =ᶠ[𝓝 r] fun x => (1 / N) * (weightM1 d x) ^ (p - 1) * ((1 + x) ^ 2)⁻¹ := by
        filter_upwards [hnhds] with x hx
        exact (hg_deriv x (Ioo_subset_Icc_self hx)).deriv
      have h1r : 1 + r ≠ 0 := by linarith [hr'.1]
      have hmp : 0 < weightM1 d r := hmPos r hr'
      have hd_m : DifferentiableAt ℝ (weightM1 d) r := (deriv_weightM1 h1r).differentiableAt
      have hd1 : DifferentiableAt ℝ (fun x => (1 / N) * (weightM1 d x) ^ (p - 1)) r :=
        (hd_m.rpow_const (Or.inl hmp.ne')).const_mul _
      have hd2 : DifferentiableAt ℝ (fun x => ((1 + x) ^ 2)⁻¹) r :=
        (((differentiableAt_id.const_add 1).pow 2).inv (pow_ne_zero 2 h1r))
      exact ((hd1.mul hd2).congr_of_eventuallyEq hev).differentiableWithinAt
    · intro r hr
      have hr_oo : r ∈ Ioo 0 (1 + ε₀) := by simpa [interior_Icc] using hr
      have hr' : r ∈ Icc 0 (1 + ε₀) := Ioo_subset_Icc_self hr_oo
      have hnhds : Ioo 0 (1 + ε₀) ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr_oo
      have hev : deriv g =ᶠ[𝓝 r] fun x => (1 / N) * (weightM1 d x) ^ (p - 1) * ((1 + x) ^ 2)⁻¹ := by
        filter_upwards [hnhds] with x hx
        exact (hg_deriv x (Ioo_subset_Icc_self hx)).deriv
      have h1r_pos : 0 < 1 + r := by linarith [hr'.1]
      have hmp : 0 < weightM1 d r := hmPos r hr'
      have hd_m : HasDerivAt (weightM1 d) (-((1 + r) ^ 2)⁻¹) r := deriv_weightM1 h1r_pos.ne'
      have hd1 : HasDerivAt (fun x => (1 / N) * (weightM1 d x) ^ (p - 1))
          ((1 / N) * (-((1 + r) ^ 2)⁻¹ * (p - 1) * (weightM1 d r) ^ (p - 1 - 1))) r :=
        (hd_m.rpow_const (p := p - 1) (Or.inl hmp.ne')).const_mul (1 / N)
      have hd2 : HasDerivAt (fun x => ((1 + x) ^ 2)⁻¹)
          (-(2 * (1 + r) / ((1 + r) ^ 2) ^ 2)) r := by
        have hsq : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + r)) r := by
          refine (((hasDerivAt_id r).const_add 1).pow 2).congr_deriv ?_
          norm_num
        refine (hsq.inv (pow_ne_zero 2 h1r_pos.ne')).congr_deriv ?_
        ring
      have hprod := (hd1.mul hd2).congr_of_eventuallyEq hev
      rw [Function.iterate_succ_apply', Function.iterate_one, hprod.deriv]
      have hpow : (weightM1 d r) ^ (p - 1) = (weightM1 d r) ^ (p - 1 - 1) * weightM1 d r := by
        rw [← Real.rpow_add_one hmp.ne']; ring_nf
      rw [hpow]
      have hfactor :
          (1 / N) * (-((1 + r) ^ 2)⁻¹ * (p - 1) * (weightM1 d r) ^ (p - 1 - 1)) * ((1 + r) ^ 2)⁻¹ +
          (1 / N) * ((weightM1 d r) ^ (p - 1 - 1) * weightM1 d r) * (-(2 * (1 + r) / ((1 + r) ^ 2) ^ 2)) =
          (1 / N) * (weightM1 d r) ^ (p - 1 - 1) * ((d : ℝ) * r / (N * (1 + r) ^ 4)) := by
        unfold weightM1
        simp only [p, N]
        have hNne : (d : ℝ) + 1 ≠ 0 := by linarith
        have h1rne : 1 + r ≠ 0 := h1r_pos.ne'
        field_simp [hNne, h1rne]
        ring
      rw [hfactor]
      have hpow_pos : 0 < (weightM1 d r) ^ (p - 1 - 1) := Real.rpow_pos_of_pos hmp _
      have hr0 : 0 ≤ r := hr'.1
      positivity
  exact ⟨hε₀, hmSmooth, hmPos, hgConv, hgMono⟩

/-! ### Algebraic positivity of `Q_m(γ)` for `m₀` and `m₁` -/

lemma weightM1_Qgamma_integrand_pos {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < (d : ℝ) - s * (((1 + s) ^ 2)⁻¹ / weightM1 d s) -
      (1 - s ^ 2) * (((1 + s) ^ 2)⁻¹ / weightM1 d s) ^ 2 := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1s : 0 < 1 + s := by linarith
  have hD : 0 < 2 + (d : ℝ) * (1 - s) := by nlinarith
  have hm1_eq : weightM1 d s = (2 + (d : ℝ) * (1 - s)) / (2 * ((d : ℝ) + 1) * (1 + s)) := by
    unfold weightM1
    have hN : (d : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1s.ne', hN]
    ring
  let H : ℝ := ((1 + s) ^ 2)⁻¹ / weightM1 d s
  have hH_eq : H = 2 * ((d : ℝ) + 1) / ((1 + s) * (2 + (d : ℝ) * (1 - s))) := by
    show ((1 + s) ^ 2)⁻¹ / weightM1 d s = _
    rw [hm1_eq]
    have hN : (d : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1s.ne', hD.ne', hN]
  let Ad : ℝ := 1 + 1 / (d : ℝ)
  let y : ℝ := 2 / (2 + (d : ℝ) * (1 - s))
  have hAd_le : Ad ≤ 4 / 3 := by
    show 1 + 1 / (d : ℝ) ≤ 4 / 3
    have : 1 / (d : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hH_y : H = (d : ℝ) * Ad * y / (1 + s) := by
    rw [hH_eq]
    simp only [Ad, y]
    field_simp [(by linarith : (d : ℝ) ≠ 0), h1s.ne', hD.ne']
  have h1y : 1 - y = (d : ℝ) * (1 - s) / (2 + (d : ℝ) * (1 - s)) := by
    simp only [y]
    field_simp [hD.ne']
    ring
  have hident : (s * H + (1 - s ^ 2) * H ^ 2) / (d : ℝ) =
      (Ad * s * y + 2 * Ad ^ 2 * y * (1 - y)) / (1 + s) := by
    rw [hH_y, h1y]
    simp only [y]
    field_simp [(by linarith : (d : ℝ) ≠ 0), h1s.ne', hD.ne']
    ring
  have hquad : Ad * s * y + 2 * Ad ^ 2 * y * (1 - y) ≤ (s + 2 * Ad) ^ 2 / 8 := by
    have hsq : 0 ≤ (4 * Ad * y - (s + 2 * Ad)) ^ 2 := sq_nonneg _
    nlinarith
  have hbound : (s + 2 * Ad) ^ 2 / 8 < 1 + s := by
    have hAd_pos : 0 < Ad := by unfold Ad; positivity
    have h1 : s + 2 * Ad ≤ s + 8 / 3 := by linarith
    have h2 : 0 ≤ s + 2 * Ad := by linarith
    have hsq_le : (s + 2 * Ad) ^ 2 ≤ (s + 8 / 3) ^ 2 := by nlinarith
    have hlt : (s + 8 / 3) ^ 2 < 8 * (1 + s) := by nlinarith
    linarith
  have hdiv_lt : (s * H + (1 - s ^ 2) * H ^ 2) / (d : ℝ) < 1 := by
    rw [hident, div_lt_one h1s]
    exact lt_of_le_of_lt hquad hbound
  have hlt_d : s * H + (1 - s ^ 2) * H ^ 2 < (d : ℝ) := by
    rwa [div_lt_one (by linarith : (0 : ℝ) < (d : ℝ))] at hdiv_lt
  linarith

/-! ### Uncentered quadratic form bound `Q_m(x_v) ≤ 0` and Theorem 1.4 / Lemma 3.1 -/

/-- Exact statement type of Proposition 2.1 (used to parametrize `HigherDProj` cleanly). -/
abbrev BBLTraceStatement : Prop :=
  ∀ {d : ℕ}, 3 ≤ d →
  ∀ {a : ℝ}, 0 < a → a < Real.pi / 2 →
  ∀ {o : EuclideanSpace ℝ (Fin (d + 1))}, o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) →
  ∀ {K : Set (EuclideanSpace ℝ (Fin (d + 1)))},
    IsClosedSphericallyConvex K → K ⊆ sphericalCap o a → 0 < (sphereMeasure d).real K →
  ∀ (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))), Module.finrank ℝ E = 2 →
  ∀ {ε₀ : ℝ}, 0 < ε₀ →
  ∀ {m : ℝ → ℝ},
    ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)) →
    (∀ r ∈ Icc 0 (1 + ε₀), 0 < m r) →
    ConvexOn ℝ (Icc 0 (1 + ε₀)) (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) →
    MonotoneOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)) →
  ∀ {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ},
    (∃ L : NNReal, LipschitzOnWith L f (unitSphere (EuclideanSpace ℝ (Fin (d + 1))))) →
    (∫ X in K, m (projNorm E X) * f X ∂(sphereMeasure d)) = 0 →
    (∫ X in K,
      (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2)
      ∂(sphereMeasure d)) +
    Real.cot a *
      (∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (f X) ^ 2 ∂(rimMeasure d o a)) ≤
    ∫ X in K, m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2 ∂(sphereMeasure d)

/-- Auxiliary: Lipschitz bound for `X ↦ ⟪X, v⟫ - b / m(s(X))` on `unitSphere`. -/
lemma exists_lipschitzOnWith_test_fn {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (v : EuclideanSpace ℝ (Fin (d + 1))) (b : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r) :
    ∃ L : NNReal, LipschitzOnWith L
      (fun X => ⟪X, v⟫_ℝ - b * (m (projNorm E X))⁻¹)
      (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hγSmooth : ContDiffOn ℝ 1 (fun r => (m r)⁻¹) (Icc 0 (1 + ε₀)) :=
    (hmSmooth.of_le (by simp)).inv fun r hr => (hmPos r hr).ne'
  have hγCont : ContinuousOn (fun r => derivWithin (fun t => (m t)⁻¹) (Icc 0 (1 + ε₀)) r) (Icc 0 1) := by
    have h1 := hγSmooth.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl
    exact h1.mono (Icc_subset_Icc_right (by linarith))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hγCont
  let Cnn : NNReal := Real.toNNReal (max C 0)
  have hγLip : LipschitzOnWith Cnn (fun r => (m r)⁻¹) (Icc 0 1) := by
    refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc 0 1)
      (f' := fun r => derivWithin (fun t => (m t)⁻¹) (Icc 0 (1 + ε₀)) r) ?_ ?_
    · intro r hr
      have hd := hγSmooth.differentiableOn (by simp) r (Icc_subset_Icc_right (by linarith) hr)
      exact hd.hasDerivWithinAt.mono (Icc_subset_Icc_right (by linarith))
    · intro r hr
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right C 0)]
      exact (hC r hr).trans (le_max_left C 0)
  have hsLip : LipschitzOnWith 1 (projNorm E) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro X _ Y _
    simp only [ENNReal.coe_one, one_mul, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, dist_eq_norm]
    calc
      |projNorm E X - projNorm E Y|
          = |‖(E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1)))‖ -
              ‖(E.orthogonalProjectionOnto Y : EuclideanSpace ℝ (Fin (d + 1)))‖| := rfl
      _ ≤ ‖(E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1))) -
            (E.orthogonalProjectionOnto Y : EuclideanSpace ℝ (Fin (d + 1)))‖ :=
          abs_norm_sub_norm_le _ _
      _ = projNorm E (X - Y) := by
          unfold projNorm; rw [map_sub]; rfl
      _ ≤ ‖X - Y‖ := projNorm_le_norm E (X - Y)
  have hsMaps : MapsTo (projNorm E) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (Icc 0 1) := by
    intro X hX
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    exact ⟨norm_nonneg _, (projNorm_le_norm E X).trans hXn.le⟩
  have hcompLip : LipschitzOnWith (Cnn * 1) (fun X => (m (projNorm E X))⁻¹)
      (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
    hγLip.comp hsLip hsMaps
  have hinnerLip : LipschitzOnWith ‖v‖₊ (fun X => ⟪X, v⟫_ℝ)
      (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro X _ Y _
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, dist_eq_norm, ← inner_sub_left, coe_nnnorm]
    exact (abs_real_inner_le_norm (X - Y) v).trans (by rw [mul_comm])
  have hbLip : LipschitzOnWith (‖b‖₊ * (Cnn * 1)) (fun X => b * (m (projNorm E X))⁻¹)
      (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hmul : LipschitzWith ‖b‖₊ (fun t : ℝ => b * t) := by
      intro x y
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs]
    exact (hmul.lipschitzOnWith (s := univ)).comp hcompLip (mapsTo_univ _ _)
  refine ⟨‖v‖₊ + ‖b‖₊ * (Cnn * 1), ?_⟩
  have hsub : (fun X => ⟪X, v⟫_ℝ - b * (m (projNorm E X))⁻¹) =
      (fun X => ⟪X, v⟫_ℝ) + -(fun X => b * (m (projNorm E X))⁻¹) := by
    ext X; simp [sub_eq_add_neg]
  rw [hsub]
  exact hinnerLip.add hbLip.neg

/-- Uncentered quadratic-form inequality `Q_m(x_v) ≤ 0` for any admissible weight `m`
    with `Q_m(γ) ≥ 0` and any unit vector `v ∈ E^⊥` when `q ∈ E`. -/
lemma uncentered_quad_le_zero
    (hTrace : BBLTraceStatement)
    {d : ℕ} (hd : 3 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    (hvol : 0 < (sphereMeasure d).real K)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (hE : Module.finrank ℝ E = 2)
    (hqE : ((‖QFuncD d o a K‖)⁻¹ • QFuncD d o a K) ∈ E)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (hgConv : ConvexOn ℝ (Icc 0 (1 + ε₀)) (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))))
    (hgMono : MonotoneOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)))
    (hQgamma : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ (d : ℝ) * (m s)⁻¹ + s * deriv m s * ((m s)⁻¹) ^ 2 -
        (1 - s ^ 2) * (deriv m s) ^ 2 / (m s) ^ 3)
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : v ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (hvE : v ∈ Eᗮ) :
    (∫ X in K,
      (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * ⟪X, v⟫_ℝ ^ 2 -
        m (projNorm E X) * (1 - ⟪X, v⟫_ℝ ^ 2))
      ∂(sphereMeasure d)) +
    Real.cot a *
      (∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * ⟪X, v⟫_ℝ ^ 2 ∂(rimMeasure d o a)) ≤ 0 := by
  have hvn : ‖v‖ = 1 := by simpa [unitSphere] using hv
  have hcot : 0 ≤ Real.cot a := cot_nonneg_of_Ioc ha0 ha.le
  have hQv : ⟪QFuncD d o a K, v⟫_ℝ = 0 := by
    have hQne : QFuncD d o a K ≠ 0 := QFuncD_ne_zero (by omega) ha0 ha ho hK hKsub hvol
    have hq_orth : ⟪(‖QFuncD d o a K‖)⁻¹ • QFuncD d o a K, v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal E v).mp hvE _ hqE
    rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at hq_orth
    exact hq_orth.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hQne))
  let b : ℝ := (∫ X in K, m (projNorm E X) * ⟪X, v⟫_ℝ ∂(sphereMeasure d)) / (sphereMeasure d).real K
  let f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun X => ⟪X, v⟫_ℝ - b * (m (projNorm E X))⁻¹
  have hs_mem : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), projNorm E X ∈ Icc (0 : ℝ) 1 := by
    intro X hX
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    exact ⟨norm_nonneg _, (projNorm_le_norm E X).trans hXn.le⟩
  have hs_cont : Continuous (projNorm E) := continuous_norm.comp
    (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)
  have hm_cont : ContinuousOn (fun X => m (projNorm E X)) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (hmSmooth.continuousOn.mono (Icc_subset_Icc_right (by linarith))).comp hs_cont.continuousOn hs_mem
  have hm_pos_S : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), 0 < m (projNorm E X) :=
    fun X hX => hmPos _ (Icc_subset_Icc_right (by linarith) (hs_mem X hX))
  have hfMean : ∫ X in K, m (projNorm E X) * f X ∂(sphereMeasure d) = 0 := by
    have hcongr : ∀ᵐ X ∂((sphereMeasure d).restrict K),
        m (projNorm E X) * f X = m (projNorm E X) * ⟪X, v⟫_ℝ - b := by
      filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure d)] with X hX
      have hmne : m (projNorm E X) ≠ 0 := (hm_pos_S X hX).ne'
      simp only [f]
      field_simp [hmne]
    rw [integral_congr_ae hcongr, integral_sub]
    · rw [setIntegral_const, smul_eq_mul, mul_comm]
      simp only [b]
      rw [div_mul_cancel₀ _ hvol.ne', sub_self]
    · exact integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure d)
        (hm_cont.mul (continuous_id.inner continuous_const).continuousOn) K
    · exact integrableOn_const (by simp)
  have hLip := exists_lipschitzOnWith_test_fn E v b hε₀ hmSmooth hmPos
  have hTr := hTrace hd ha0 ha ho hK hKsub hvol E hE hε₀ hmSmooth hmPos hgConv hgMono hLip hfMean
  have hgrad_ae : ∀ᵐ X ∂((sphereMeasure d).restrict K),
      m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2 =
        m (projNorm E X) * (1 - ⟪X, v⟫_ℝ ^ 2) -
        2 * b * (projNorm E X * deriv m (projNorm E X) / m (projNorm E X) * ⟪X, v⟫_ℝ) +
        b ^ 2 * ((1 - projNorm E X ^ 2) * (deriv m (projNorm E X)) ^ 2 / (m (projNorm E X)) ^ 3) := by
    filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure d),
      ae_restrict_of_ae (ae_projNorm_pos_sphereMeasure E hE)] with X hX hspos
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    have hs1 : projNorm E X ≤ 1 := (hs_mem X hX).2
    have hs_oo : projNorm E X ∈ Ioo 0 (1 + ε₀) := ⟨hspos, by linarith⟩
    have hm_diff : DifferentiableAt ℝ m (projNorm E X) :=
      ((hmSmooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableOn (by simp)).differentiableAt
        (Icc_mem_nhds hs_oo.1 hs_oo.2)
    have hmp : 0 < m (projNorm E X) := hm_pos_S X hX
    have hγ_diff : DifferentiableAt ℝ (fun r => (m r)⁻¹) (projNorm E X) :=
      hm_diff.inv hmp.ne'
    have hγ_deriv : deriv (fun r => (m r)⁻¹) (projNorm E X) =
        -(deriv m (projNorm E X) / (m (projNorm E X)) ^ 2) :=
      (hm_diff.hasDerivAt.inv hmp.ne').deriv.trans (neg_div _ _)
    rw [sphericalGrad_sub_smul_comp_projNorm E v b hX hspos hγ_diff, hγ_deriv]
    let pX : EuclideanSpace ℝ (Fin (d + 1)) := E.orthogonalProjectionOnto X
    let sX : ℝ := projNorm E X
    let u1 : EuclideanSpace ℝ (Fin (d + 1)) := v - ⟪X, v⟫_ℝ • X
    let u2 : EuclideanSpace ℝ (Fin (d + 1)) := sX⁻¹ • pX - sX • X
    have hpX_norm : ‖pX‖ = sX := rfl
    have hpX_inner_X : ⟪pX, X⟫_ℝ = sX ^ 2 := by
      have horth : ⟪pX, X - pX⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal E _).mp (sub_proj_mem_orthogonal E X) pX (E.orthogonalProjectionOnto X).2
      rw [inner_sub_right] at horth
      rw [sub_eq_zero.mp horth, real_inner_self_eq_norm_sq, hpX_norm]
    have hpX_inner_v : ⟪pX, v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal E v).mp hvE pX (E.orthogonalProjectionOnto X).2
    have hu1_sq : ‖u1‖ ^ 2 = 1 - ⟪X, v⟫_ℝ ^ 2 := by
      simp only [u1]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hXn, hvn, mul_one,
        inner_smul_right, real_inner_comm v X, sq_abs]
      ring
    have hu2_sq : ‖u2‖ ^ 2 = 1 - sX ^ 2 := by
      simp only [u2]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le),
        Real.norm_of_nonneg hspos.le, hpX_norm, hXn, mul_one, inv_mul_cancel₀ hspos.ne',
        inner_smul_left, inner_smul_right, hpX_inner_X]
      simp only [RCLike.conj_to_real]
      field_simp [hspos.ne']
      ring
    have hu12 : ⟪u1, u2⟫_ℝ = -sX * ⟪X, v⟫_ℝ := by
      simp only [u1, u2]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, real_inner_comm pX v, hpX_inner_v,
        real_inner_comm pX X, hpX_inner_X, real_inner_self_eq_norm_sq, hXn, real_inner_comm X v]
      simp only [RCLike.conj_to_real]
      have hsXne : sX ≠ 0 := hspos.ne'
      field_simp [hsXne]
      ring
    let c : ℝ := b * -(deriv m sX / (m sX) ^ 2)
    have hnorm_sub : ‖u1 - c • u2‖ ^ 2 = ‖u1‖ ^ 2 - 2 * c * ⟪u1, u2⟫_ℝ + c ^ 2 * ‖u2‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
      ring
    change m sX * ‖u1 - c • u2‖ ^ 2 = _
    rw [hnorm_sub, hu1_sq, hu2_sq, hu12]
    simp only [c, sX]
    field_simp [hmp.ne']
  let dmW : ℝ → ℝ := derivWithin m (Icc 0 (1 + ε₀))
  have hdmW_cont : ContinuousOn (fun X => dmW (projNorm E X)) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
    ((hmSmooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_derivWithin
      (uniqueDiffOn_Icc (by linarith)) le_rfl |>.mono
      (Icc_subset_Icc_right (by linarith))).comp hs_cont.continuousOn hs_mem
  have hsdm_cont : ContinuousOn (fun X => projNorm E X * deriv m (projNorm E X))
      (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hEq_S : EqOn (fun X => projNorm E X * deriv m (projNorm E X))
        (fun X => projNorm E X * dmW (projNorm E X))
        (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
      intro X hX
      dsimp only
      rcases eq_or_lt_of_le (norm_nonneg (E.orthogonalProjectionOnto X : EuclideanSpace ℝ (Fin (d + 1)))) with h0 | hpos
      · have hs0 : projNorm E X = 0 := h0.symm
        simp [hs0]
      · have hs1 : projNorm E X ≤ 1 := (hs_mem X hX).2
        have hnhds : Icc 0 (1 + ε₀) ∈ 𝓝 (projNorm E X) := Icc_mem_nhds hpos (by linarith)
        rw [show dmW (projNorm E X) = deriv m (projNorm E X) from derivWithin_of_mem_nhds hnhds]
    exact (hs_cont.continuousOn.mul hdmW_cont).congr hEq_S
  have hdm_ae : ∀ᵐ X ∂((sphereMeasure d).restrict K), deriv m (projNorm E X) = dmW (projNorm E X) := by
    filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure d),
      ae_restrict_of_ae (ae_projNorm_pos_sphereMeasure E hE)] with X hX hspos
    have hs1 : projNorm E X ≤ 1 := (hs_mem X hX).2
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hspos (by linarith))).symm
  let T1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun X =>
    ((d : ℝ) * m (projNorm E X) + projNorm E X * dmW (projNorm E X)) * ⟪X, v⟫_ℝ ^ 2 -
      m (projNorm E X) * (1 - ⟪X, v⟫_ℝ ^ 2)
  let T2 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun X =>
    (d : ℝ) * ⟪X, v⟫_ℝ
  let T3 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun X =>
    (d : ℝ) * (m (projNorm E X))⁻¹ +
      projNorm E X * dmW (projNorm E X) * ((m (projNorm E X))⁻¹) ^ 2 -
      (1 - projNorm E X ^ 2) * (dmW (projNorm E X)) ^ 2 / (m (projNorm E X)) ^ 3
  have hT1_int : IntegrableOn T1 K (sphereMeasure d) := by
    refine integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure d) ?_ K
    have hx : ContinuousOn (fun X : EuclideanSpace ℝ (Fin (d + 1)) => ⟪X, v⟫_ℝ) (unitSphere _) :=
      (continuous_id.inner continuous_const).continuousOn
    exact (((continuousOn_const.mul hm_cont).add (hs_cont.continuousOn.mul hdmW_cont)).mul (hx.pow 2)).sub
      (hm_cont.mul (continuousOn_const.sub (hx.pow 2)))
  have hT2_int : IntegrableOn T2 K (sphereMeasure d) :=
    integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure d)
      (continuousOn_const.mul (continuous_id.inner continuous_const).continuousOn) K
  have hT3_int : IntegrableOn T3 K (sphereMeasure d) := by
    refine integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure d) ?_ K
    have hminv : ContinuousOn (fun X => (m (projNorm E X))⁻¹) (unitSphere _) :=
      hm_cont.inv₀ fun X hX => (hm_pos_S X hX).ne'
    have hm3 : ContinuousOn (fun X => (m (projNorm E X)) ^ 3) (unitSphere _) := hm_cont.pow 3
    exact ((continuousOn_const.mul hminv).add
      ((hs_cont.continuousOn.mul hdmW_cont).mul (hminv.pow 2))).sub
      (((continuousOn_const.sub (hs_cont.continuousOn.pow 2)).mul (hdmW_cont.pow 2)).div hm3
        fun X hX => pow_ne_zero 3 (hm_pos_S X hX).ne')
  have hsolid_ae : ∀ᵐ X ∂((sphereMeasure d).restrict K),
      ((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
        m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2 =
      T1 X - 2 * b * T2 X + b ^ 2 * T3 X := by
    filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure d),
      hgrad_ae, hdm_ae] with X hX hg hdm
    have hmne : m (projNorm E X) ≠ 0 := (hm_pos_S X hX).ne'
    rw [hg, hdm]
    simp only [f, T1, T2, T3]
    field_simp [hmne]
    ring
  have hsolid_eq :
      (∫ X in K,
        (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2)
        ∂(sphereMeasure d)) -
      (∫ X in K, m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2 ∂(sphereMeasure d)) =
      (∫ X in K, T1 X ∂(sphereMeasure d)) -
        2 * b * (∫ X in K, T2 X ∂(sphereMeasure d)) +
        b ^ 2 * (∫ X in K, T3 X ∂(sphereMeasure d)) := by
    have hL_int : IntegrableOn
        (fun X => ((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2)
        K (sphereMeasure d) := by
      refine integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure d) ?_ K
      have hf_cont : ContinuousOn f (unitSphere _) :=
        (continuous_id.inner continuous_const).continuousOn.sub
          (continuousOn_const.mul (hm_cont.inv₀ fun X hX => (hm_pos_S X hX).ne'))
      exact ((continuousOn_const.mul hm_cont).add hsdm_cont).mul (hf_cont.pow 2)
    have hT12_int : IntegrableOn (fun X => T1 X - 2 * b * T2 X) K (sphereMeasure d) :=
      Integrable.sub hT1_int (hT2_int.const_mul (2 * b))
    have hT123_int : IntegrableOn (fun X => T1 X - 2 * b * T2 X + b ^ 2 * T3 X) K (sphereMeasure d) :=
      Integrable.add hT12_int (hT3_int.const_mul (b ^ 2))
    have hR_int : IntegrableOn (fun X => m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2) K (sphereMeasure d) := by
      refine (Integrable.sub hL_int hT123_int).congr ?_
      filter_upwards [hsolid_ae] with X hX
      dsimp only [Pi.sub_apply]
      linarith
    rw [← integral_sub hL_int hR_int, integral_congr_ae hsolid_ae,
      integral_add hT12_int (hT3_int.const_mul (b ^ 2)),
      integral_sub hT1_int (hT2_int.const_mul (2 * b)),
      integral_const_mul (2 * b), integral_const_mul (b ^ 2)]
  let R1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun X => m (projNorm E X) * ⟪X, v⟫_ℝ ^ 2
  let R2 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun X => ⟪X, v⟫_ℝ
  let R3 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun X => (m (projNorm E X))⁻¹
  have hR1_int : IntegrableOn R1 (K ∩ sphericalCapRim o a) (rimMeasure d o a) :=
    integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho a)
      (hm_cont.mul ((continuous_id.inner continuous_const).continuousOn.pow 2)) _
  have hR2_int : IntegrableOn R2 (K ∩ sphericalCapRim o a) (rimMeasure d o a) :=
    integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho a)
      (continuous_id.inner continuous_const).continuousOn _
  have hR3_int : IntegrableOn R3 (K ∩ sphericalCapRim o a) (rimMeasure d o a) :=
    integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho a)
      (hm_cont.inv₀ fun X hX => (hm_pos_S X hX).ne') _
  have hrim_ae : ∀ᵐ X ∂((rimMeasure d o a).restrict (K ∩ sphericalCapRim o a)),
      m (projNorm E X) * (f X) ^ 2 = R1 X - 2 * b * R2 X + b ^ 2 * R3 X := by
    filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_rimMeasure o ho a)] with X hX
    have hmne : m (projNorm E X) ≠ 0 := (hm_pos_S X hX).ne'
    simp only [f, R1, R2, R3]
    field_simp [hmne]
    ring
  have hrim_eq :
      ∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (f X) ^ 2 ∂(rimMeasure d o a) =
      (∫ X in K ∩ sphericalCapRim o a, R1 X ∂(rimMeasure d o a)) -
        2 * b * (∫ X in K ∩ sphericalCapRim o a, R2 X ∂(rimMeasure d o a)) +
        b ^ 2 * (∫ X in K ∩ sphericalCapRim o a, R3 X ∂(rimMeasure d o a)) := by
    have hR12_int : IntegrableOn (fun X => R1 X - 2 * b * R2 X) (K ∩ sphericalCapRim o a) (rimMeasure d o a) :=
      Integrable.sub hR1_int (hR2_int.const_mul (2 * b))
    rw [integral_congr_ae hrim_ae,
      integral_add hR12_int (hR3_int.const_mul (b ^ 2)),
      integral_sub hR1_int (hR2_int.const_mul (2 * b)),
      integral_const_mul, integral_const_mul]
  have hcross : (∫ X in K, T2 X ∂(sphereMeasure d)) +
      Real.cot a * (∫ X in K ∩ sphericalCapRim o a, R2 X ∂(rimMeasure d o a)) = 0 := by
    have hintK : IntegrableOn (fun X : EuclideanSpace ℝ (Fin (d + 1)) => X) K (sphereMeasure d) :=
      integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure d) continuous_id.continuousOn K
    have hintA : IntegrableOn (fun X : EuclideanSpace ℝ (Fin (d + 1)) => X)
        (K ∩ sphericalCapRim o a) (rimMeasure d o a) :=
      integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho a) continuous_id.continuousOn _
    have h1 := inner_setIntegral_id hintK v
    have h2 := inner_setIntegral_id hintA v
    have hQexp : ⟪QFuncD d o a K, v⟫_ℝ =
        (d : ℝ) * (∫ X in K, ⟪X, v⟫_ℝ ∂(sphereMeasure d)) +
        Real.cot a * (∫ X in K ∩ sphericalCapRim o a, ⟪X, v⟫_ℝ ∂(rimMeasure d o a)) := by
      unfold QFuncD
      rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]
      simp
    simp only [T2, R2, integral_const_mul]
    linarith [hQv, hQexp]
  have hT3_nonneg : 0 ≤ ∫ X in K, T3 X ∂(sphereMeasure d) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure d),
      ae_restrict_of_ae (ae_projNorm_pos_sphereMeasure E hE), hdm_ae] with X hX _ hdm
    have hs_in := hs_mem X hX
    have h0 := hQgamma (projNorm E X) hs_in
    dsimp only [T3]
    rwa [← hdm]
  have hR3_nonneg : 0 ≤ ∫ X in K ∩ sphericalCapRim o a, R3 X ∂(rimMeasure d o a) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_rimMeasure o ho a)] with X hX
    exact inv_nonneg.mpr (hm_pos_S X hX).le
  have hT1_goal :
      ∫ X in K, T1 X ∂(sphereMeasure d) =
      ∫ X in K,
        (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * ⟪X, v⟫_ℝ ^ 2 -
          m (projNorm E X) * (1 - ⟪X, v⟫_ℝ ^ 2))
        ∂(sphereMeasure d) := by
    refine integral_congr_ae ?_
    filter_upwards [hdm_ae] with X hdm
    simp [T1, hdm]
  rw [← hT1_goal]
  have h1 : ((∫ X in K,
      (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2)
      ∂(sphereMeasure d)) -
      (∫ X in K, m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2 ∂(sphereMeasure d))) +
      Real.cot a * (∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (f X) ^ 2 ∂(rimMeasure d o a)) ≤ 0 := by
    linarith
  rw [hsolid_eq, hrim_eq] at h1
  have halg :
      (∫ X in K, T1 X ∂(sphereMeasure d)) - 2 * b * (∫ X in K, T2 X ∂(sphereMeasure d)) +
        b ^ 2 * (∫ X in K, T3 X ∂(sphereMeasure d)) +
      Real.cot a * ((∫ X in K ∩ sphericalCapRim o a, R1 X ∂(rimMeasure d o a)) -
        2 * b * (∫ X in K ∩ sphericalCapRim o a, R2 X ∂(rimMeasure d o a)) +
        b ^ 2 * (∫ X in K ∩ sphericalCapRim o a, R3 X ∂(rimMeasure d o a))) =
      (∫ X in K, T1 X ∂(sphereMeasure d)) +
        Real.cot a * (∫ X in K ∩ sphericalCapRim o a, R1 X ∂(rimMeasure d o a)) -
      2 * b * ((∫ X in K, T2 X ∂(sphereMeasure d)) +
        Real.cot a * (∫ X in K ∩ sphericalCapRim o a, R2 X ∂(rimMeasure d o a))) +
      b ^ 2 * ((∫ X in K, T3 X ∂(sphereMeasure d)) +
        Real.cot a * (∫ X in K ∩ sphericalCapRim o a, R3 X ∂(rimMeasure d o a))) := by
    ring
  rw [halg, hcross, mul_zero, sub_zero] at h1
  have hb2_nonneg : 0 ≤ b ^ 2 * ((∫ X in K, T3 X ∂(sphereMeasure d)) +
      Real.cot a * (∫ X in K ∩ sphericalCapRim o a, R3 X ∂(rimMeasure d o a))) :=
    mul_nonneg (sq_nonneg b) (add_nonneg hT3_nonneg (mul_nonneg hcot hR3_nonneg))
  linarith

/-! ### Main Theorem 1.4 and Lemma 3.1 (parametrized over Proposition 2.1) -/

theorem theorem_1_4_higher_d_of_trace
    (hTrace : BBLTraceStatement)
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
  have hQne : QFuncD d o a K ≠ 0 := QFuncD_ne_zero (by omega) ha0 ha ho hK hKsub hvol
  refine ⟨hQne, fun E hE hqE => ?_⟩
  have hrank_orth : Module.finrank ℝ Eᗮ = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal E
    rw [hE, finrank_euclideanSpace_fin] at hsum
    omega
  let bE : OrthonormalBasis (Fin (d - 1)) ℝ Eᗮ :=
    (stdOrthonormalBasis ℝ Eᗮ).reindex (Fintype.equivFinOfCardEq (by simp [hrank_orth]))
  let v : Fin (d - 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun j => (bE j : EuclideanSpace ℝ (Fin (d + 1)))
  have hv_unit : ∀ j, v j ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := fun j => by
    rw [unitSphere, mem_sphere_zero_iff_norm]
    exact bE.orthonormal.1 j
  have hv_mem : ∀ j, v j ∈ Eᗮ := fun j => (bE j).2
  obtain ⟨hε0, hm0S, hm0P, hg0C, hg0M⟩ := weightM0_admissible hd
  obtain ⟨hε1, hm1S, hm1P, hg1C, hg1M⟩ := weightM1_admissible hd
  have hQ0 : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ (d : ℝ) * (weightM0 d s)⁻¹ + s * deriv (weightM0 d) s * ((weightM0 d s)⁻¹) ^ 2 -
        (1 - s ^ 2) * (deriv (weightM0 d) s) ^ 2 / (weightM0 d s) ^ 3 := by
    intro s _
    have hdm0 : deriv (weightM0 d) s = 0 := deriv_const s _
    rw [hdm0]
    simp only [mul_zero, zero_mul, zero_pow two_ne_zero, zero_div, add_zero, sub_zero]
    have hmp := weightM0_pos hd s
    positivity
  have hQ1 : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ (d : ℝ) * (weightM1 d s)⁻¹ + s * deriv (weightM1 d) s * ((weightM1 d s)⁻¹) ^ 2 -
        (1 - s ^ 2) * (deriv (weightM1 d) s) ^ 2 / (weightM1 d s) ^ 3 := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hmp : 0 < weightM1 d s := weightM1_pos hd hs.1 (hs.2.trans (by linarith [div_pos one_pos hd_pos]))
    have hdm1 : deriv (weightM1 d) s = -((1 + s) ^ 2)⁻¹ := (deriv_weightM1 h1s.ne').deriv
    rw [hdm1]
    have hpos := weightM1_Qgamma_integrand_pos hd hs.1 hs.2
    have heq : (d : ℝ) * (weightM1 d s)⁻¹ +
        s * (-((1 + s) ^ 2)⁻¹) * ((weightM1 d s)⁻¹) ^ 2 -
        (1 - s ^ 2) * (-((1 + s) ^ 2)⁻¹) ^ 2 / (weightM1 d s) ^ 3 =
        ((d : ℝ) - s * (((1 + s) ^ 2)⁻¹ / weightM1 d s) -
          (1 - s ^ 2) * (((1 + s) ^ 2)⁻¹ / weightM1 d s) ^ 2) / weightM1 d s := by
      field_simp [hmp.ne', h1s.ne']
      ring
    rw [heq]
    exact div_nonneg hpos.le hmp.le
  have hle0 : ∀ j : Fin (d - 1),
      (∫ X in K,
        (((d : ℝ) * weightM0 d (projNorm E X) + projNorm E X * deriv (weightM0 d) (projNorm E X)) *
          ⟪X, v j⟫_ℝ ^ 2 - weightM0 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))
        ∂(sphereMeasure d)) +
      Real.cot a *
        (∫ X in K ∩ sphericalCapRim o a, weightM0 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 ∂(rimMeasure d o a)) ≤ 0 :=
    fun j => uncentered_quad_le_zero hTrace hd ha0 ha ho hK hKsub hvol E hE hqE
      hε0 hm0S hm0P hg0C hg0M hQ0 (hv_unit j) (hv_mem j)
  have hle1 : ∀ j : Fin (d - 1),
      (∫ X in K,
        (((d : ℝ) * weightM1 d (projNorm E X) + projNorm E X * deriv (weightM1 d) (projNorm E X)) *
          ⟪X, v j⟫_ℝ ^ 2 - weightM1 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))
        ∂(sphereMeasure d)) +
      Real.cot a *
        (∫ X in K ∩ sphericalCapRim o a, weightM1 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 ∂(rimMeasure d o a)) ≤ 0 :=
    fun j => uncentered_quad_le_zero hTrace hd ha0 ha ho hK hKsub hvol E hE hqE
      hε1 hm1S hm1P hg1C hg1M hQ1 (hv_unit j) (hv_mem j)
  have hsum_le :
      (∑ j : Fin (d - 1),
        ((∫ X in K,
          (((d : ℝ) * weightM0 d (projNorm E X) + projNorm E X * deriv (weightM0 d) (projNorm E X)) *
            ⟪X, v j⟫_ℝ ^ 2 - weightM0 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))
          ∂(sphereMeasure d)) +
         (∫ X in K,
          (((d : ℝ) * weightM1 d (projNorm E X) + projNorm E X * deriv (weightM1 d) (projNorm E X)) *
            ⟪X, v j⟫_ℝ ^ 2 - weightM1 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))
          ∂(sphereMeasure d)))) +
      Real.cot a *
      (∑ j : Fin (d - 1),
        ((∫ X in K ∩ sphericalCapRim o a, weightM0 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 ∂(rimMeasure d o a)) +
         (∫ X in K ∩ sphericalCapRim o a, weightM1 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 ∂(rimMeasure d o a)))) ≤ 0 := by
    have h1 : ∀ j : Fin (d - 1),
        ((∫ X in K,
          (((d : ℝ) * weightM0 d (projNorm E X) + projNorm E X * deriv (weightM0 d) (projNorm E X)) *
            ⟪X, v j⟫_ℝ ^ 2 - weightM0 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))
          ∂(sphereMeasure d)) +
         (∫ X in K,
          (((d : ℝ) * weightM1 d (projNorm E X) + projNorm E X * deriv (weightM1 d) (projNorm E X)) *
            ⟪X, v j⟫_ℝ ^ 2 - weightM1 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))
          ∂(sphereMeasure d))) +
        Real.cot a *
        ((∫ X in K ∩ sphericalCapRim o a, weightM0 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 ∂(rimMeasure d o a)) +
         (∫ X in K ∩ sphericalCapRim o a, weightM1 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 ∂(rimMeasure d o a))) ≤ 0 :=
      fun j => by linarith [hle0 j, hle1 j]
    have htot := Finset.sum_nonpos (s := Finset.univ) fun j _ => h1 j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    exact htot
  have hpyth : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      ∑ j : Fin (d - 1), ⟪X, v j⟫_ℝ ^ 2 = 1 - projNorm E X ^ 2 := by
    intro X hX
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    let pE : EuclideanSpace ℝ (Fin (d + 1)) := E.orthogonalProjectionOnto X
    let pO : Eᗮ := Eᗮ.orthogonalProjectionOnto X
    have hdecomp : pE + (pO : EuclideanSpace ℝ (Fin (d + 1))) = X := by
      have h := congrArg Subtype.val (Submodule.orthogonalProjectionOnto_orthogonal (K := E) X)
      change pE + (pO : EuclideanSpace ℝ (Fin (d + 1))) = X
      rw [show (pO : EuclideanSpace ℝ (Fin (d + 1))) = X - pE from h]
      exact add_sub_cancel pE X
    have hsum_sq : ∑ j : Fin (d - 1), ⟪X, v j⟫_ℝ ^ 2 = ‖pO‖ ^ 2 := by
      have hcoord : ∀ j : Fin (d - 1), ⟪X, v j⟫_ℝ = bE.repr pO j := by
        intro j
        rw [bE.repr_apply_apply]
        have horth : ⟪pE, (bE j : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal E _).mp (bE j).2 pE (E.orthogonalProjectionOnto X).2
        rw [← hdecomp, inner_add_left, horth, zero_add, real_inner_comm]
        rfl
      simp_rw [hcoord]
      have hparseval : ‖bE.repr pO‖ ^ 2 = ‖pO‖ ^ 2 := by rw [bE.repr.norm_map]
      rw [← hparseval, EuclideanSpace.norm_sq_eq]
      congr 1; ext j; simp [Real.norm_eq_abs, sq_abs]
    have horthEO : ⟪pE, (pO : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal E _).mp pO.2 pE (E.orthogonalProjectionOnto X).2
    have hsqX : ‖pE‖ ^ 2 + ‖(pO : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
      have := norm_add_sq_real pE (pO : EuclideanSpace ℝ (Fin (d + 1)))
      rw [hdecomp, hXn, horthEO] at this
      linarith
    rw [hsum_sq]
    change ‖(pO : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 - ‖pE‖ ^ 2
    linarith
  have hs_cont : Continuous (projNorm E) := continuous_norm.comp
    (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)
  have hm0_cont : ContinuousOn (fun X => weightM0 d (projNorm E X)) (unitSphere _) := continuousOn_const
  have hm1_cont : ContinuousOn (fun X => weightM1 d (projNorm E X)) (unitSphere _) := by
    refine (hm1S.continuousOn.mono
      (Icc_subset_Icc_right (by linarith [hε1] : (1 : ℝ) ≤ 1 + 1 / (d : ℝ)))).comp
      hs_cont.continuousOn ?_
    intro X hX
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    exact ⟨norm_nonneg _, (projNorm_le_norm E X).trans hXn.le⟩
  have hdm0_eq : ∀ X, deriv (weightM0 d) (projNorm E X) = 0 := fun _ => deriv_const _ _
  have hdm1_eq : ∀ X, deriv (weightM1 d) (projNorm E X) = -((1 + projNorm E X) ^ 2)⁻¹ := fun X => by
    have h1s : 1 + projNorm E X ≠ 0 := by
      have : 0 ≤ projNorm E X := norm_nonneg _
      linarith
    exact (deriv_weightM1 h1s).deriv
  have hsolid_sum_eq :
      (∑ j : Fin (d - 1),
        ((∫ X in K,
          (((d : ℝ) * weightM0 d (projNorm E X) + projNorm E X * deriv (weightM0 d) (projNorm E X)) *
            ⟪X, v j⟫_ℝ ^ 2 - weightM0 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))
          ∂(sphereMeasure d)) +
         (∫ X in K,
          (((d : ℝ) * weightM1 d (projNorm E X) + projNorm E X * deriv (weightM1 d) (projNorm E X)) *
            ⟪X, v j⟫_ℝ ^ 2 - weightM1 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))
          ∂(sphereMeasure d)))) =
      ∫ X in K,
        ((d : ℝ) - 1 - (d : ℝ) * projNorm E X - ((d : ℝ) - 3) / (1 + projNorm E X))
        ∂(sphereMeasure d) := by
    have hint0 : ∀ j : Fin (d - 1), IntegrableOn (fun X =>
        ((d : ℝ) * weightM0 d (projNorm E X) + projNorm E X * deriv (weightM0 d) (projNorm E X)) *
          ⟪X, v j⟫_ℝ ^ 2 - weightM0 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2)) K (sphereMeasure d) := by
      intro j
      simp_rw [hdm0_eq]
      exact integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure d)
        (((continuousOn_const.mul hm0_cont).add (hs_cont.continuousOn.mul continuousOn_const)).mul
          ((continuous_id.inner continuous_const).continuousOn.pow 2) |>.sub
          (hm0_cont.mul (continuousOn_const.sub ((continuous_id.inner continuous_const).continuousOn.pow 2)))) K
    have hint1 : ∀ j : Fin (d - 1), IntegrableOn (fun X =>
        ((d : ℝ) * weightM1 d (projNorm E X) + projNorm E X * deriv (weightM1 d) (projNorm E X)) *
          ⟪X, v j⟫_ℝ ^ 2 - weightM1 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2)) K (sphereMeasure d) := by
      intro j
      simp_rw [hdm1_eq]
      have hinv2 : ContinuousOn (fun X => -((1 + projNorm E X) ^ 2)⁻¹) (unitSphere _) :=
        (((continuousOn_const.add hs_cont.continuousOn).pow 2).inv₀
          fun X _ => pow_ne_zero 2 (by
            dsimp only [Pi.add_apply]; have : 0 ≤ projNorm E X := norm_nonneg _; linarith)).neg
      exact integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure d)
        (((continuousOn_const.mul hm1_cont).add (hs_cont.continuousOn.mul hinv2)).mul
          ((continuous_id.inner continuous_const).continuousOn.pow 2) |>.sub
          (hm1_cont.mul (continuousOn_const.sub ((continuous_id.inner continuous_const).continuousOn.pow 2)))) K
    have hpair : ∀ j : Fin (d - 1),
        (∫ X in K,
          (((d : ℝ) * weightM0 d (projNorm E X) + projNorm E X * deriv (weightM0 d) (projNorm E X)) *
            ⟪X, v j⟫_ℝ ^ 2 - weightM0 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))
          ∂(sphereMeasure d)) +
        (∫ X in K,
          (((d : ℝ) * weightM1 d (projNorm E X) + projNorm E X * deriv (weightM1 d) (projNorm E X)) *
            ⟪X, v j⟫_ℝ ^ 2 - weightM1 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))
          ∂(sphereMeasure d)) =
        ∫ X in K,
          ((((d : ℝ) * weightM0 d (projNorm E X) + projNorm E X * deriv (weightM0 d) (projNorm E X)) *
            ⟪X, v j⟫_ℝ ^ 2 - weightM0 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2)) +
           (((d : ℝ) * weightM1 d (projNorm E X) + projNorm E X * deriv (weightM1 d) (projNorm E X)) *
            ⟪X, v j⟫_ℝ ^ 2 - weightM1 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2)))
          ∂(sphereMeasure d) := fun j => (integral_add (hint0 j) (hint1 j)).symm
    have hint_pair : ∀ j : Fin (d - 1), IntegrableOn (fun X =>
        (((d : ℝ) * weightM0 d (projNorm E X) + projNorm E X * deriv (weightM0 d) (projNorm E X)) *
          ⟪X, v j⟫_ℝ ^ 2 - weightM0 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2)) +
        (((d : ℝ) * weightM1 d (projNorm E X) + projNorm E X * deriv (weightM1 d) (projNorm E X)) *
          ⟪X, v j⟫_ℝ ^ 2 - weightM1 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2))) K (sphereMeasure d) :=
      fun j => Integrable.add (hint0 j) (hint1 j)
    simp_rw [hpair]
    rw [← integral_finsetSum Finset.univ (fun j _ => hint_pair j)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure d)] with X hX
    have hpy := hpyth X hX
    have h1s : 1 + projNorm E X ≠ 0 := by have : 0 ≤ projNorm E X := norm_nonneg _; linarith
    have hmsum : weightM0 d (projNorm E X) + weightM1 d (projNorm E X) = (1 + projNorm E X)⁻¹ := by
      unfold weightM0 weightM1; ring
    have hcard : ((Finset.univ : Finset (Fin (d - 1))).card : ℝ) = (d : ℝ) - 1 := by
      simp [Nat.cast_sub (by omega : 1 ≤ d)]
    have hrewrite : ∀ j : Fin (d - 1),
        (((d : ℝ) * weightM0 d (projNorm E X) + projNorm E X * deriv (weightM0 d) (projNorm E X)) *
          ⟪X, v j⟫_ℝ ^ 2 - weightM0 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2)) +
        (((d : ℝ) * weightM1 d (projNorm E X) + projNorm E X * deriv (weightM1 d) (projNorm E X)) *
          ⟪X, v j⟫_ℝ ^ 2 - weightM1 d (projNorm E X) * (1 - ⟪X, v j⟫_ℝ ^ 2)) =
        (((d : ℝ) + 1) * (1 + projNorm E X)⁻¹ - projNorm E X * ((1 + projNorm E X) ^ 2)⁻¹) *
          ⟪X, v j⟫_ℝ ^ 2 - (1 + projNorm E X)⁻¹ := by
      intro j
      rw [hdm0_eq, hdm1_eq]
      linear_combination (⟪X, v j⟫_ℝ ^ 2 * ((d : ℝ) + 1) - 1) * hmsum
    simp_rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hpy, hcard]
    field_simp [h1s]
    ring
  have hrim_sum_eq :
      (∑ j : Fin (d - 1),
        ((∫ X in K ∩ sphericalCapRim o a, weightM0 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 ∂(rimMeasure d o a)) +
         (∫ X in K ∩ sphericalCapRim o a, weightM1 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 ∂(rimMeasure d o a)))) =
      ∫ X in K ∩ sphericalCapRim o a, (1 - projNorm E X) ∂(rimMeasure d o a) := by
    have hint0 : ∀ j : Fin (d - 1), IntegrableOn (fun X =>
        weightM0 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2) (K ∩ sphericalCapRim o a) (rimMeasure d o a) :=
      fun j => integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho a)
        (hm0_cont.mul ((continuous_id.inner continuous_const).continuousOn.pow 2)) _
    have hint1 : ∀ j : Fin (d - 1), IntegrableOn (fun X =>
        weightM1 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2) (K ∩ sphericalCapRim o a) (rimMeasure d o a) :=
      fun j => integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho a)
        (hm1_cont.mul ((continuous_id.inner continuous_const).continuousOn.pow 2)) _
    have hpair : ∀ j : Fin (d - 1),
        (∫ X in K ∩ sphericalCapRim o a, weightM0 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 ∂(rimMeasure d o a)) +
        (∫ X in K ∩ sphericalCapRim o a, weightM1 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 ∂(rimMeasure d o a)) =
        ∫ X in K ∩ sphericalCapRim o a,
          (weightM0 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 + weightM1 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2)
          ∂(rimMeasure d o a) := fun j => (integral_add (hint0 j) (hint1 j)).symm
    have hint_pair : ∀ j : Fin (d - 1), IntegrableOn (fun X =>
        weightM0 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 + weightM1 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2)
        (K ∩ sphericalCapRim o a) (rimMeasure d o a) :=
      fun j => Integrable.add (hint0 j) (hint1 j)
    simp_rw [hpair]
    rw [← integral_finsetSum Finset.univ (fun j _ => hint_pair j)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_rimMeasure o ho a)] with X hX
    have hpy := hpyth X hX
    have h1s : 1 + projNorm E X ≠ 0 := by have : 0 ≤ projNorm E X := norm_nonneg _; linarith
    have hrew : ∀ j : Fin (d - 1),
        weightM0 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 + weightM1 d (projNorm E X) * ⟪X, v j⟫_ℝ ^ 2 =
        (1 + projNorm E X)⁻¹ * ⟪X, v j⟫_ℝ ^ 2 := by
      intro j; unfold weightM0 weightM1; ring
    simp_rw [hrew, ← Finset.mul_sum, hpy]
    field_simp [h1s]
    ring
  rw [← hsolid_sum_eq, ← hrim_sum_eq]
  exact hsum_le

/-- Lemma 3.1 (`S^3` projection inequality) as the `d = 3` specialization of Theorem 1.4. -/
theorem lemma_3_1_s3_proj_of_trace
    (hTrace : BBLTraceStatement)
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
  have h4 := theorem_1_4_higher_d_of_trace hTrace (d := 3) le_rfl ha0 ha ho hK hKsub hvol
  have hQeq : QFuncD 3 o a K = QFunc o a K := by
    unfold QFuncD QFunc
    norm_num
  rw [hQeq] at h4
  refine ⟨h4.1, fun E hE hqE => ?_⟩
  have h := h4.2 E hE hqE
  have hfun : (fun X => ((3 : ℕ) : ℝ) - 1 - ((3 : ℕ) : ℝ) * projNorm E X -
      (((3 : ℕ) : ℝ) - 3) / (1 + projNorm E X)) =
      fun X => 2 - 3 * projNorm E X := by
    ext X; norm_num
  rwa [hfun] at h

end BezdekCap
