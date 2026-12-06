/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Measure
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology

/-! ### Basic finiteness, support, and `MFunc` structural lemmas -/

lemma measurableEmbedding_unitSphere_val (d : ℕ) :
    MeasurableEmbedding (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      EuclideanSpace ℝ (Fin (d + 1))) :=
  MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet

instance sphereMeasure_isFiniteMeasure (d : ℕ) : IsFiniteMeasure (sphereMeasure d) := by
  unfold sphereMeasure
  exact Measure.isFiniteMeasure_map _ Subtype.val

lemma subspaceVolume_isAddHaarMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (W : Submodule ℝ E) :
    (subspaceVolume W).IsAddHaarMeasure := by
  unfold subspaceVolume
  infer_instance

lemma rimMap_measurable {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ) :
    Measurable (rimMap o a) := by
  unfold rimMap
  fun_prop

instance rimMeasure_isFiniteMeasure (d : ℕ) (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ) :
    IsFiniteMeasure (rimMeasure d o a) := by
  have : (subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ).IsAddHaarMeasure :=
    subspaceVolume_isAddHaarMeasure _
  have : IsFiniteMeasure
      (Measure.map (rimMap o a)
        (subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ).toSphere) :=
    Measure.isFiniteMeasure_map _ (rimMap o a)
  exact ⟨by
    unfold rimMeasure
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ)⟩

lemma cot_nonneg_of_Ioc {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2) :
    0 ≤ Real.cot a := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩)
    (Real.sin_nonneg_of_nonneg_of_le_pi ha0.le (by linarith))

lemma cot_pi_div_two_eq_zero : Real.cot (Real.pi / 2) = 0 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]

lemma measureReal_iUnion_le_tsum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (K : ℕ → Set α) (hsum : Summable (fun n => μ.real (K n))) :
    μ.real (⋃ n, K n) ≤ ∑' n, μ.real (K n) := by
  have h1 : μ (⋃ n, K n) ≤ ∑' n, μ (K n) := measure_iUnion_le K
  have hne : ∀ n, μ (K n) ≠ ⊤ := fun n => measure_ne_top μ (K n)
  have hsum_enn : (∑' n, μ (K n)) ≠ ⊤ := by
    have hEq : (∑' n, μ (K n)) = ∑' n, ENNReal.ofReal (μ.real (K n)) := by
      congr 1; ext n; exact (ENNReal.ofReal_toReal (hne n)).symm
    rw [hEq, ← ENNReal.ofReal_tsum_of_nonneg (f := fun n => μ.real (K n))
      (fun n => ENNReal.toReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  calc
    μ.real (⋃ n, K n) = (μ (⋃ n, K n)).toReal := rfl
    _ ≤ (∑' n, μ (K n)).toReal := ENNReal.toReal_mono hsum_enn h1
    _ = ∑' n, (μ (K n)).toReal := ENNReal.tsum_toReal_eq hne

theorem MFunc_nonneg_proved
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (K : Set (EuclideanSpace ℝ (Fin 4))) :
    0 ≤ MFunc o a K := by
  unfold MFunc
  have h1 : 0 ≤ (sphereMeasure 3).real K / (2 * Real.pi) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  have h2 : 0 ≤ Real.cot a / (4 * Real.pi) * (rimMeasure 3 o a).real (K ∩ sphericalCapRim o a) :=
    mul_nonneg (div_nonneg (cot_nonneg_of_Ioc ha0 ha) (by positivity)) ENNReal.toReal_nonneg
  linarith

theorem MFunc_countable_subadditive_proved
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (K : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (hsum : Summable (fun n => MFunc o a (K n))) :
    MFunc o a (⋃ n, K n) ≤ ∑' n, MFunc o a (K n) := by
  have hcot : 0 ≤ Real.cot a / (4 * Real.pi) :=
    div_nonneg (cot_nonneg_of_Ioc ha0 ha) (by positivity)
  have hvol_sum : Summable (fun n => (sphereMeasure 3).real (K n) / (2 * Real.pi)) := by
    refine Summable.of_nonneg_of_le (fun n => div_nonneg ENNReal.toReal_nonneg (by positivity))
      (fun n => ?_) hsum
    unfold MFunc
    have h2 : 0 ≤ Real.cot a / (4 * Real.pi) * (rimMeasure 3 o a).real (K n ∩ sphericalCapRim o a) :=
      mul_nonneg hcot ENNReal.toReal_nonneg
    linarith
  have hrim_sum : Summable (fun n =>
      Real.cot a / (4 * Real.pi) * (rimMeasure 3 o a).real (K n ∩ sphericalCapRim o a)) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg hcot ENNReal.toReal_nonneg)
      (fun n => ?_) hsum
    unfold MFunc
    have h1 : 0 ≤ (sphereMeasure 3).real (K n) / (2 * Real.pi) :=
      div_nonneg ENNReal.toReal_nonneg (by positivity)
    linarith
  have hvol_le : (sphereMeasure 3).real (⋃ n, K n) / (2 * Real.pi) ≤
      ∑' n, (sphereMeasure 3).real (K n) / (2 * Real.pi) := by
    have hsum' : Summable (fun n => (sphereMeasure 3).real (K n)) := by
      have hmul := hvol_sum.mul_right (2 * Real.pi)
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact hmul.congr fun n => div_mul_cancel₀ _ h2pi
    rw [tsum_div_const]
    exact div_le_div_of_nonneg_right (measureReal_iUnion_le_tsum (sphereMeasure 3) K hsum') (by positivity)
  have hrim_le : Real.cot a / (4 * Real.pi) *
      (rimMeasure 3 o a).real ((⋃ n, K n) ∩ sphericalCapRim o a) ≤
      ∑' n, Real.cot a / (4 * Real.pi) * (rimMeasure 3 o a).real (K n ∩ sphericalCapRim o a) := by
    by_cases hc : Real.cot a / (4 * Real.pi) = 0
    · simp [hc]
    · have hcpos : 0 < Real.cot a / (4 * Real.pi) := lt_of_le_of_ne hcot (Ne.symm hc)
      have hsum' : Summable (fun n => (rimMeasure 3 o a).real (K n ∩ sphericalCapRim o a)) := by
        have hmul := hrim_sum.mul_left (Real.cot a / (4 * Real.pi))⁻¹
        exact hmul.congr fun n => inv_mul_cancel_left₀ hcpos.ne' _
      rw [tsum_mul_left, iUnion_inter]
      exact mul_le_mul_of_nonneg_left
        (measureReal_iUnion_le_tsum (rimMeasure 3 o a) (fun n => K n ∩ sphericalCapRim o a) hsum') hcot
  unfold MFunc
  rw [hvol_sum.tsum_add hrim_sum]
  exact add_le_add hvol_le hrim_le

/-! ### Orthogonal splitting `ℝ × o^⊥ ≃ᵐ ℝ^{d+1}` and polar coordinate integration -/

lemma finrank_ortho_unit {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    Module.finrank ℝ (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ = d := by
  have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have ho_ne : o ≠ 0 := by intro h; simp [h] at ho_norm
  have hrank_span : Module.finrank ℝ (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1))))) = 1 :=
    finrank_span_singleton ho_ne
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))
  rw [hrank_span, finrank_euclideanSpace_fin] at hsum
  omega

/-- Orthonormal basis of `o^⊥` indexed by `Fin d`. -/
def orthoComplementBasis {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    OrthonormalBasis (Fin d) ℝ (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ :=
  (stdOrthonormalBasis ℝ _).reindex (Fintype.equivFinOfCardEq (by simp [finrank_ortho_unit o ho]))

/-- Orthonormal basis of `ℝ^{d+1}` with `0 ↦ o` and `i.succ ↦ orthoComplementBasis o ho i`. -/
def orthoBasisOfUnit {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
  have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
  let bW := orthoComplementBasis o ho
  refine OrthonormalBasis.mkOfOrthogonalEqBot
    (v := Fin.cases o (fun i => (bW i : EuclideanSpace ℝ (Fin (d + 1))))) ?_ ?_
  · refine orthonormal_iff_ite.mpr fun i j => ?_
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [ho_norm]
    · simp only [Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero _).symm, ↓reduceIte]
      have hmem : (bW j' : EuclideanSpace ℝ (Fin (d + 1))) ∈
          (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ := (bW j').2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      rw [real_inner_comm]
      exact hmem
    · simp only [Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte]
      have hmem : (bW i' : EuclideanSpace ℝ (Fin (d + 1))) ∈
          (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ := (bW i').2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      exact hmem
    · simp only [Fin.cases_succ, Fin.succ_inj]
      have horth := orthonormal_iff_ite.mp bW.orthonormal i' j'
      simpa using horth
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hxo : ⟪o, x⟫_ℝ = 0 := by
      have h0 : o ∈ Submodule.span ℝ
          (Set.range (Fin.cases o (fun i => (bW i : EuclideanSpace ℝ (Fin (d + 1)))))) :=
        Submodule.subset_span ⟨0, by simp⟩
      exact hx o h0
    have hxW : x ∈ (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hxo
    have hx_sub : (⟨x, hxW⟩ : (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ) = 0 := by
      apply bW.repr.injective
      ext i
      have hi : (bW i : EuclideanSpace ℝ (Fin (d + 1))) ∈
          Submodule.span ℝ (Set.range (Fin.cases o (fun j => (bW j : EuclideanSpace ℝ (Fin (d + 1)))))) :=
        Submodule.subset_span ⟨i.succ, by simp⟩
      have hxi : ⟪(bW i : EuclideanSpace ℝ (Fin (d + 1))), x⟫_ℝ = 0 := hx _ hi
      simpa [bW.repr_apply_apply, real_inner_comm] using hxi
    exact congrArg Subtype.val hx_sub

lemma orthoBasisOfUnit_zero {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    orthoBasisOfUnit o ho 0 = o := by
  unfold orthoBasisOfUnit
  simp

lemma orthoBasisOfUnit_succ {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (i : Fin d) :
    orthoBasisOfUnit o ho i.succ = (orthoComplementBasis o ho i : EuclideanSpace ℝ (Fin (d + 1))) := by
  unfold orthoBasisOfUnit
  simp

/-- The measurable equivalence `ℝ × o^⊥ ≃ᵐ ℝ^{d+1}` given by `(t, y) ↦ t • o + y`. -/
def orthoSplitMeasurableEquiv {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    ℝ × (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ ≃ᵐ
      EuclideanSpace ℝ (Fin (d + 1)) :=
  (((MeasurableEquiv.refl ℝ).prodCongr (orthoComplementBasis o ho).measurableEquiv).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm).trans
      ((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).trans (orthoBasisOfUnit o ho).measurableEquiv.symm))

lemma orthoSplitMeasurableEquiv_apply {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (p : ℝ × (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ) :
    orthoSplitMeasurableEquiv o ho p = p.1 • o + (p.2 : EuclideanSpace ℝ (Fin (d + 1))) := by
  have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hp2_orth : ⟪(p.2 : EuclideanSpace ℝ (Fin (d + 1))), o⟫_ℝ = 0 := by
    have hmem := p.2.2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    exact hmem
  apply (orthoBasisOfUnit o ho).repr.injective
  ext i
  have h1 : (orthoSplitMeasurableEquiv o ho) p =
      (orthoBasisOfUnit o ho).repr.symm
        (WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp ((orthoComplementBasis o ho).repr p.2)))) := by
    change (orthoBasisOfUnit o ho).repr.symm
        (WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin (d + 1) => ℝ) 0 p.1
          (WithLp.ofLp ((orthoComplementBasis o ho).repr p.2)))) = _
    rw [Fin.insertNth_zero]
    simp
  rw [h1, LinearIsometryEquiv.apply_symm_apply, OrthonormalBasis.repr_apply_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, orthoBasisOfUnit_zero, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, ho_norm, one_pow, mul_one]
    rw [real_inner_comm, hp2_orth, add_zero]
  · simp only [Fin.cons_succ, orthoBasisOfUnit_succ, inner_add_right, inner_smul_right]
    have hbo : ⟪(orthoComplementBasis o ho j : EuclideanSpace ℝ (Fin (d + 1))), o⟫_ℝ = 0 := by
      have hmem := (orthoComplementBasis o ho j).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      exact hmem
    rw [hbo, mul_zero, zero_add]
    exact (orthoComplementBasis o ho).repr_apply_apply p.2 j

lemma orthoComplementBasis_measurePreserving {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    MeasurePreserving (orthoComplementBasis o ho).measurableEquiv
      (subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ)
      volume := by
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
  let : MeasureSpace W := ⟨subspaceVolume W⟩
  have : (volume : Measure W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have hmp : MeasurePreserving (orthoComplementBasis o ho).measurableEquiv
      (volume : Measure W) volume :=
    (orthoComplementBasis o ho).measurePreserving_measurableEquiv
  exact hmp

lemma orthoSplitMeasurableEquiv_measurePreserving {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    MeasurePreserving (orthoSplitMeasurableEquiv o ho)
      (volume.prod (subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ))
      volume := by
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have hp1 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (orthoComplementBasis o ho).measurableEquiv)
      (volume.prod (subspaceVolume W)) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (orthoComplementBasis_measurePreserving o ho)
  have hp2 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin d))
  have hp3 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have hp4 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin (d + 1))
  have hp5 : MeasurePreserving (orthoBasisOfUnit o ho).measurableEquiv.symm volume volume :=
    (orthoBasisOfUnit o ho).measurePreserving_repr_symm
  exact (((hp5.comp hp4).comp hp3).comp hp2).comp hp1

/-! ### Master polar coordinate lintegral formulas -/

/-- Exact spherical-polar lintegral formula on `ℝ^{d+1}` (`d ≥ 1`) around a unit pole `o`:
    `∫⁻ z, F z ∂volume = ∫⁻ ξ, ∫⁻ r in Ioi 0, ∫⁻ ρ in Ioo 0 π,
      ENNReal.ofReal (r^d * sin(ρ)^(d-1)) * F (r • (cos ρ • o + sin ρ • ξ))`. -/
theorem lintegral_euclidean_polar {d : ℕ} (hd : 1 ≤ d)
    (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂volume =
      ∫⁻ ξ, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
          F (r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))))
        ∂volume ∂volume
        ∂(subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ).toSphere := by
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have hrank_W : Module.finrank ℝ W = d := finrank_ortho_unit o ho
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hrank_W]; omega)
  have hstep1 : ∫⁻ z, F z ∂volume =
      ∫⁻ p : ℝ × W, F (p.1 • o + (p.2 : EuclideanSpace ℝ (Fin (d + 1))))
        ∂(volume.prod (subspaceVolume W)) := by
    rw [← (orthoSplitMeasurableEquiv_measurePreserving o ho).lintegral_comp_emb
      (orthoSplitMeasurableEquiv o ho).measurableEmbedding]
    congr 1; ext p; rw [orthoSplitMeasurableEquiv_apply]
  have hFprod : Measurable (fun p : ℝ × W => F (p.1 • o + (p.2 : EuclideanSpace ℝ (Fin (d + 1))))) :=
    hF.comp ((measurable_fst.smul_const o).add (continuous_subtype_val.measurable.comp measurable_snd))
  rw [hstep1, lintegral_prod _ hFprod.aemeasurable, lintegral_lintegral_swap hFprod.aemeasurable]
  -- Apply `HaarToSphere` to the outer integral over `y : W`
  have hhaar : ∀ G : W → ℝ≥0∞, Measurable G →
      ∫⁻ y : W, G y ∂(subspaceVolume W) =
        ∫⁻ ξ : Metric.sphere (0 : W) 1,
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (d - 1)) * G (u • ξ.1) ∂volume
          ∂(subspaceVolume W).toSphere := by
    intro G hG
    have h0 : ∫⁻ y : W, G y ∂(subspaceVolume W) =
        ∫⁻ y : ({(0 : W)}ᶜ : Set W), G y.1 ∂((subspaceVolume W).comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0 : W)).compl G,
        restrict_compl_singleton]
    rw [h0]
    have hmp := (subspaceVolume W).measurePreserving_homeomorphUnitSphereProd
    have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun q : Metric.sphere (0 : W) 1 × Ioi (0 : ℝ) => G ((homeomorphUnitSphereProd W).symm q).1)
    have hsimp : (fun y : ({(0 : W)}ᶜ : Set W) =>
        G ((homeomorphUnitSphereProd W).symm (homeomorphUnitSphereProd W y)).1) =
        fun y : ({(0 : W)}ᶜ : Set W) => G y.1 := by
      ext y; simp
    rw [hsimp] at hcomp
    rw [hcomp]
    have hGm : Measurable (fun q : Metric.sphere (0 : W) 1 × Ioi (0 : ℝ) =>
        G ((homeomorphUnitSphereProd W).symm q).1) :=
      hG.comp (continuous_subtype_val.comp (homeomorphUnitSphereProd W).symm.continuous).measurable
    rw [lintegral_prod _ hGm.aemeasurable]
    refine lintegral_congr fun ξ => ?_
    rw [hrank_W, Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀]
    · simp only [Pi.mul_apply]
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun u : ℝ => ENNReal.ofReal (u ^ (d - 1)) * G (u • ξ.1))
    · exact (measurable_subtype_coe.pow_const _).ennreal_ofReal.aemeasurable
    · exact (hGm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hGmeas : Measurable (fun y : W => ∫⁻ x : ℝ, F (x • o + (y : EuclideanSpace ℝ (Fin (d + 1)))) ∂volume) :=
    Measurable.lintegral_prod_left' hFprod
  rw [hhaar _ hGmeas]
  refine lintegral_congr fun ξ => ?_
  have hKmeas : Measurable (fun p : ℝ × ℝ =>
      (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (u ^ (d - 1)) *
        F (p.1 • o + u • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) p.2) := by
    have h1 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.2 ^ (d - 1)) *
          F (p.1 • o + p.2 • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) :=
      ((measurable_snd.pow_const _).ennreal_ofReal).mul
        (hF.comp ((measurable_fst.smul_const o).add
          (measurable_snd.smul_const (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))))
    have h2 : (fun p : ℝ × ℝ =>
        (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (u ^ (d - 1)) *
          F (p.1 • o + u • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) p.2) =
        (Prod.snd ⁻¹' Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ =>
          ENNReal.ofReal (p.2 ^ (d - 1)) *
            F (p.1 • o + p.2 • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) := by
      ext ⟨x, u⟩
      by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [hu]
    rw [h2]
    exact h1.indicator (measurableSet_Ioi.preimage measurable_snd)
  have hinner :
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (d - 1)) *
        (∫⁻ x : ℝ, F (x • o + (u • ξ.1 : W)) ∂volume) ∂volume =
      ∫⁻ p : ℝ × ℝ,
        (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (u ^ (d - 1)) *
          F (p.1 • o + u • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) p.2 ∂volume := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hKmeas.aemeasurable,
      lintegral_lintegral_swap hKmeas.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hu, Submodule.coe_smul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · simp [indicator_of_notMem hu]
  rw [hinner, ← lintegral_comp_polarCoord_symm]
  simp only [polarCoord_target, polarCoord_symm_apply]
  have hPmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 •
        (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (u ^ (d - 1)) *
          F ((p.1 * Real.cos p.2) • o + u • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))))
          (p.1 * Real.sin p.2)) := by
    exact (measurable_fst.ennreal_ofReal).mul
      (hKmeas.comp ((measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
        (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hPmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hrpos : (0 : ℝ) < r := hr
  have hsplit : Ioo (0 : ℝ) Real.pi ⊆ Ioo (-Real.pi) Real.pi :=
    fun ρ hρ => ⟨by linarith [Real.pi_pos, hρ.1], hρ.2⟩
  have hzero : ∀ ρ ∈ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r •
        (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (u ^ (d - 1)) *
          F ((r * Real.cos ρ) • o + u • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) (r * Real.sin ρ) =
      (Ioo (0 : ℝ) Real.pi).indicator (fun ρ =>
        ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
          F (r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))))) ρ := by
    intro ρ hρ
    by_cases hρ0 : ρ ∈ Ioo (0 : ℝ) Real.pi
    · have hsin : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ0.1 hρ0.2
      have hru : r * Real.sin ρ ∈ Ioi (0 : ℝ) := mul_pos hrpos hsin
      simp only [indicator_of_mem hru, indicator_of_mem hρ0, smul_eq_mul]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hrpos.le, mul_pow, ← mul_assoc,
        ← pow_succ', Nat.sub_add_cancel hd, smul_add, smul_smul, smul_smul]
    · have hsin_le : Real.sin ρ ≤ 0 := by
        have hle : ρ ≤ 0 := by
          by_contra hlt
          push Not at hlt
          exact hρ0 ⟨hlt, hρ.2⟩
        have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith [hρ.1])
        rw [Real.sin_neg] at this
        linarith
      have hru : r * Real.sin ρ ∉ Ioi (0 : ℝ) := by
        simp only [mem_Ioi, not_lt]
        exact mul_nonpos_of_nonneg_of_nonpos hrpos.le hsin_le
      simp [indicator_of_notMem hru, indicator_of_notMem hρ0]
  rw [setLIntegral_congr_fun measurableSet_Ioo hzero,
    setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr hsplit]

/-- Exact spherical-polar lintegral formula on `S^d` (`d ≥ 1`) around a unit pole `o`:
    `∫⁻ X, g X ∂(sphereMeasure d) =
     ∫⁻ ξ, ∫⁻ ρ in Ioo 0 π, ENNReal.ofReal (sin(ρ)^(d-1)) * g (cos ρ • o + sin ρ • ξ)`. -/
theorem lintegral_sphereMeasure_polar {d : ℕ} (hd : 1 ≤ d)
    (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ X, g X ∂(sphereMeasure d) =
      ∫⁻ ξ, ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin ρ ^ (d - 1)) *
          g (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))
        ∂volume
        ∂(subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ).toSphere := by
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  let F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 \ {0}).indicator (fun z => g ((‖z‖)⁻¹ • z))
  have hS : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  have hFmeas : Measurable F :=
    (hg.comp ((measurable_norm.inv).smul measurable_id)).indicator hS
  have hc_val : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ d) ∂volume =
      ENNReal.ofReal (1 / ((d : ℝ) + 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
      have := integral_pow (a := (0 : ℝ)) (b := 1) d
      simp only [one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero] at this
      rw [this]
    · exact (continuous_pow d).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => pow_nonneg hr.1.le d
  have hc_ne0 : ENNReal.ofReal (1 / ((d : ℝ) + 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc_top : ENNReal.ofReal (1 / ((d : ℝ) + 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- LHS: compute `∫⁻ z, F z ∂volume` via `HaarToSphere` on `ℝ^{d+1}`
  have hLHS : ∫⁻ z, F z ∂volume =
      ENNReal.ofReal (1 / ((d : ℝ) + 1)) * ∫⁻ X, g X ∂(sphereMeasure d) := by
    have h0 : ∫⁻ z, F z ∂volume =
        ∫⁻ z : ({(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ : Set _), F z.1 ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    rw [h0]
    have hmp := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).measurePreserving_homeomorphUnitSphereProd
    have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × Ioi (0 : ℝ) =>
        F ((homeomorphUnitSphereProd _).symm q).1)
    have hsimp : (fun z : ({(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ : Set _) =>
        F ((homeomorphUnitSphereProd _).symm (homeomorphUnitSphereProd _ z)).1) =
        fun z => F z.1 := by
      ext z; simp
    rw [hsimp] at hcomp
    rw [hcomp]
    have hFm : Measurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × Ioi (0 : ℝ) =>
        F ((homeomorphUnitSphereProd _).symm q).1) :=
      hFmeas.comp (continuous_subtype_val.comp (homeomorphUnitSphereProd _).symm.continuous).measurable
    rw [lintegral_prod _ hFm.aemeasurable]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 1 = d := by
      rw [finrank_euclideanSpace_fin]; simp
    rw [hdim]
    have hinner : ∀ X : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ∫⁻ r : Ioi (0 : ℝ), F ((homeomorphUnitSphereProd _).symm (X, r)).1 ∂Measure.volumeIoiPow d =
        ENNReal.ofReal (1 / ((d : ℝ) + 1)) * g X.1 := by
      intro X
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀]
      · simp only [Pi.mul_apply]
        have hsymm_eq : (fun a : Ioi (0 : ℝ) => ENNReal.ofReal (a.1 ^ d) *
            F ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (d + 1)))).symm (X, a)).1) =
            fun a : Ioi (0 : ℝ) => ENNReal.ofReal (a.1 ^ d) * F (a.1 • X.1) := rfl
        rw [hsymm_eq, lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ d) * F (r • X.1))]
        have hrew : ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ d) * F (r • X.1) ∂volume =
            ∫⁻ r in Ioi (0 : ℝ),
              (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ d) * g X.1) r ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hrpos : 0 < r := hr
          have hnorm : ‖r • X.1‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hrpos.le, mem_sphere_zero_iff_norm.mp X.2, mul_one]
          by_cases hr1 : r < 1
          · have hmem : r • X.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 \ {0} := by
              refine ⟨?_, ?_⟩
              · rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1
              · intro h0
                have h0' : r • X.1 = 0 := mem_singleton_iff.mp h0
                have := congrArg norm h0'
                rw [hnorm, norm_zero] at this
                linarith
            have hunit : (‖r • X.1‖)⁻¹ • (r • X.1) = X.1 := by
              rw [hnorm, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
            show ENNReal.ofReal (r ^ d) *
                (Metric.ball 0 1 \ {0}).indicator (fun z => g ((‖z‖)⁻¹ • z)) (r • X.1) = _
            rw [indicator_of_mem hmem, hunit, indicator_of_mem (show r ∈ Ioo 0 1 from ⟨hrpos, hr1⟩)]
          · have hnot : r • X.1 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 \ {0} := by
              intro hmem
              have hb := hmem.1
              rw [Metric.mem_ball, dist_zero_right, hnorm] at hb
              exact hr1 hb
            show ENNReal.ofReal (r ^ d) *
                (Metric.ball 0 1 \ {0}).indicator (fun z => g ((‖z‖)⁻¹ • z)) (r • X.1) = _
            rw [indicator_of_notMem hnot, mul_zero, indicator_of_notMem (fun h : r ∈ Ioo 0 1 => hr1 h.2)]
        have hinter_r : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 :=
          inter_eq_left.mpr (fun _ hx => hx.1)
        rw [hrew, setLIntegral_indicator measurableSet_Ioo, hinter_r,
          lintegral_mul_const _ ((continuous_pow d).measurable.ennreal_ofReal), hc_val]
      · exact (measurable_subtype_coe.pow_const d).ennreal_ofReal.aemeasurable
      · exact (hFm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ hc_top]
    unfold sphereMeasure
    rw [lintegral_map hg continuous_subtype_val.measurable]
  -- RHS: compute `∫⁻ z, F z ∂volume` via `lintegral_euclidean_polar`
  have hRHS : ∫⁻ z, F z ∂volume =
      ENNReal.ofReal (1 / ((d : ℝ) + 1)) *
        ∫⁻ ξ, ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin ρ ^ (d - 1)) *
            g (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))
          ∂volume ∂(subspaceVolume W).toSphere := by
    rw [lintegral_euclidean_polar hd o ho hFmeas, ← lintegral_const_mul' _ _ hc_top]
    refine lintegral_congr fun ξ => ?_
    have hξnorm : ‖(ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ξ.2
    have hξorth : ⟪o, (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
      have hmem : (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) ∈ W := ξ.1.2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
      exact hmem
    have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
    have hunit_norm : ∀ ρ : ℝ,
        ‖Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by
      intro ρ
      have hsq : ‖Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, ho_norm, hξnorm, mul_one, mul_one,
          inner_smul_left, inner_smul_right, hξorth]
        simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))]
    have hstep : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
            F (r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) ∂volume =
        (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ d) *
          ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal (Real.sin ρ ^ (d - 1)) *
              g (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ∂volume) r := by
      intro r hr
      have hrpos : 0 < r := hr
      by_cases hr1 : r < 1
      · rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hrpos, hr1⟩),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
        have hu := hunit_norm ρ
        have hnorm : ‖r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one]
        have hmem : r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 \ {0} := by
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1
          · intro h0
            have h0' : r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) = 0 :=
              mem_singleton_iff.mp h0
            have := congrArg norm h0'
            rw [hnorm, norm_zero] at this
            linarith
        have hscal : (‖r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))‖)⁻¹ •
            (r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) =
            Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) := by
          rw [hnorm, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
        show ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
            (Metric.ball 0 1 \ {0}).indicator (fun z => g ((‖z‖)⁻¹ • z))
              (r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) = _
        rw [indicator_of_mem hmem, hscal, ENNReal.ofReal_mul (pow_nonneg hrpos.le d), mul_assoc]
      · rw [indicator_of_notMem (fun h : r ∈ Ioo (0 : ℝ) 1 => hr1 h.2)]
        have hzero : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
              F (r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
          intro ρ _
          have hu := hunit_norm ρ
          have hnorm : ‖r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one]
          have hnot : r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ∉
              Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 \ {0} := by
            intro hmem
            have hb := hmem.1
            rw [Metric.mem_ball, dist_zero_right, hnorm] at hb
            exact hr1 hb
          show ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
              (Metric.ball 0 1 \ {0}).indicator (fun z => g ((‖z‖)⁻¹ • z))
                (r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) = 0
          rw [indicator_of_notMem hnot, mul_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
    have hinter_r : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 :=
      inter_eq_left.mpr (fun _ hx => hx.1)
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep,
      setLIntegral_indicator measurableSet_Ioo, hinter_r,
      lintegral_mul_const _ ((continuous_pow d).measurable.ennreal_ofReal), hc_val]
  have heq := hLHS.symm.trans hRHS
  exact (ENNReal.mul_right_inj hc_ne0 hc_top).mp heq

/-! ### Exact volumes of `S^2`, `S^3`, spherical caps, and `M(B(o, a)) = a` -/

/-- Exact total measure of the `(d - 1)`-sphere in `o^⊥` for `d = 3` (`4π`). -/
lemma subspaceVolume_toSphere_univ_d3 (o : EuclideanSpace ℝ (Fin 4))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    (subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin 4))))ᗮ).toSphere univ =
      ENNReal.ofReal (4 * Real.pi) := by
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin 4))))ᗮ
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have hrank_W : Module.finrank ℝ W = 3 := finrank_ortho_unit o ho
  rw [Measure.toSphere_apply_univ, hrank_W]
  have hmp := orthoComplementBasis_measurePreserving o ho
  have hball : subspaceVolume W (Metric.ball (0 : W) 1) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have hpre : (orthoComplementBasis o ho).measurableEquiv ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 = Metric.ball (0 : W) 1 := by
      ext x
      simp [OrthonormalBasis.measurableEquiv, Metric.mem_ball]
    rw [← hpre, hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
  rw [hball, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  have hgam : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    have h1 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h2 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      have := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
      norm_num at this ⊢
      exact this
    rw [h1, h2, Real.Gamma_one_half_eq]
    ring
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hgam]
  have hsq : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  rw [hsq]
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsp]

/-- Exact cap volume formula in any dimension `d ≥ 1` and `0 ≤ a ≤ π`:
    `(sphereMeasure d) (sphericalCap o a) = Vol(S(o^⊥)) * ofReal (∫_0^a sin^(d-1) ρ dρ)`. -/
theorem sphereMeasure_cap_eq {d : ℕ} (hd : 1 ≤ d)
    (o : EuclideanSpace ℝ (Fin (d + 1)))
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi) :
    sphereMeasure d (sphericalCap o a) =
      (subspaceVolume (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ).toSphere univ *
        ENNReal.ofReal (∫ ρ in (0 : ℝ)..a, Real.sin ρ ^ (d - 1)) := by
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hcap_meas : MeasurableSet (sphericalCap o a) := by
    have hcl : IsClosed {x : EuclideanSpace ℝ (Fin (d + 1)) | Real.cos a ≤ ⟪x, o⟫_ℝ} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet
  rw [← lintegral_indicator_one hcap_meas]
  have hpol := lintegral_sphereMeasure_polar hd o ho
    (g := (sphericalCap o a).indicator 1)
    (measurable_const.indicator hcap_meas)
  rw [hpol]
  have hinner : ∀ ξ : Metric.sphere (0 : W) 1,
      ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin ρ ^ (d - 1)) *
          (sphericalCap o a).indicator 1
            (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ∂volume =
      ENNReal.ofReal (∫ ρ in (0 : ℝ)..a, Real.sin ρ ^ (d - 1)) := by
    intro ξ
    have hξnorm : ‖(ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ξ.2
    have hξorth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), o⟫_ℝ = 0 := by
      have hmem : (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) ∈ W := ξ.1.2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      exact hmem
    have hmem_iff : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi,
        (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ∈ sphericalCap o a ↔
        ρ ≤ a := by
      intro ρ hρ
      have hunit : (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ∈
          unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
        rw [unitSphere, mem_sphere_zero_iff_norm]
        have hsq : ‖Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, ho_norm, hξnorm, mul_one, mul_one,
            inner_smul_left, inner_smul_right, real_inner_comm, hξorth]
          simp [Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))]
      have hdot : ⟪Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), o⟫_ℝ =
          Real.cos ρ := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, hξorth, real_inner_self_eq_norm_sq, ho_norm]
        simp
      simp only [sphericalCap, mem_ofPred_eq, hunit, true_and, hdot]
      exact Real.strictAntiOn_cos.le_iff_ge ⟨ha0, ha⟩ ⟨hρ.1.le, hρ.2.le⟩
    have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin ρ ^ (d - 1)) *
          (sphericalCap o a).indicator 1
            (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) =
        (Ioc (0 : ℝ) a).indicator (fun ρ => ENNReal.ofReal (Real.sin ρ ^ (d - 1))) ρ := by
      intro ρ hρ
      by_cases hle : ρ ≤ a
      · have h1 : (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ∈ sphericalCap o a :=
          (hmem_iff ρ hρ).mpr hle
        simp [indicator_of_mem h1, indicator_of_mem (show ρ ∈ Ioc 0 a from ⟨hρ.1, hle⟩)]
      · have h1 : (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ∉ sphericalCap o a :=
          fun hm => hle ((hmem_iff ρ hρ).mp hm)
        simp [indicator_of_notMem h1, indicator_of_notMem (fun h : ρ ∈ Ioc 0 a => hle h.2)]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_indicator measurableSet_Ioc]
    have hinter : Ioo (0 : ℝ) Real.pi ∩ Ioc (0 : ℝ) a =ᵐ[volume] Ioc (0 : ℝ) a := by
      have hsub1 : Ioo (0 : ℝ) a ⊆ Ioo (0 : ℝ) Real.pi ∩ Ioc (0 : ℝ) a :=
        fun ρ hρ => ⟨⟨hρ.1, lt_of_lt_of_le hρ.2 ha⟩, ⟨hρ.1, hρ.2.le⟩⟩
      have hsub2 : Ioo (0 : ℝ) Real.pi ∩ Ioc (0 : ℝ) a ⊆ Ioc (0 : ℝ) a := inter_subset_right
      exact ae_eq_set.mpr ⟨by
        have : (Ioo (0 : ℝ) Real.pi ∩ Ioc 0 a) \ Ioc 0 a = ∅ := Set.sdiff_eq_empty.mpr hsub2
        simp [this],
        by
        have : Ioc (0 : ℝ) a \ (Ioo 0 Real.pi ∩ Ioc 0 a) ⊆ {a} := by
          intro x hx
          by_cases hlt : x < a
          · exact False.elim (hx.2 (hsub1 ⟨hx.1.1, hlt⟩))
          · exact le_antisymm hx.1.2 (le_of_not_gt hlt)
        exact measure_mono_null this (measure_singleton a)⟩
    rw [inter_comm, setLIntegral_congr hinter]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [intervalIntegral.integral_of_le ha0]
    · exact (Real.continuous_sin.pow (d - 1)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ =>
        pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hρ.1.le (hρ.2.trans ha)) _
  simp_rw [hinner]
  rw [lintegral_const, mul_comm]

theorem vol_s3_cap_proved
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    (sphereMeasure 3).real (sphericalCap o a) =
      2 * Real.pi * (a - Real.sin a * Real.cos a) := by
  have hmeas := sphereMeasure_cap_eq (d := 3) (by omega) o ho ha0.le (by linarith)
  rw [subspaceVolume_toSphere_univ_d3 o ho] at hmeas
  have hint : ∫ ρ in (0 : ℝ)..a, Real.sin ρ ^ (3 - 1) = (a - Real.sin a * Real.cos a) / 2 := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) a,
        HasDerivAt (fun t => (t - Real.sin t * Real.cos t) / 2) (Real.sin x ^ 2) x := by
      intro x _
      have hd1 : HasDerivAt (fun t => t - Real.sin t * Real.cos t)
          (1 - (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x))) x :=
        (hasDerivAt_id x).sub ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))
      have hd2 := hd1.div_const 2
      convert hd2 using 1
      have hcs := Real.sin_sq_add_cos_sq x
      linarith
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.pow 2).intervalIntegrable 0 a)
    simpa using this
  rw [Measure.real, hmeas, hint, ← ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.toReal_ofReal]
  · ring
  · have hnonneg : 0 ≤ (a - Real.sin a * Real.cos a) / 2 := by
      rw [← hint]
      exact intervalIntegral.integral_nonneg ha0.le (fun x _ => sq_nonneg _)
    nlinarith [Real.pi_pos]

theorem area_s3_cap_rim_proved
    {a : ℝ} (_ha0 : 0 < a) (_ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    (rimMeasure 3 o a).real (sphericalCapRim o a) =
      4 * Real.pi * Real.sin a ^ 2 := by
  let W := (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin 4))))ᗮ
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have ho_norm : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hrim_meas : MeasurableSet (sphericalCapRim o a) := by
    unfold sphericalCapRim unitSphere
    exact Metric.isClosed_sphere.measurableSet.inter
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hpre : rimMap o a ⁻¹' sphericalCapRim o a = univ := by
    ext ξ
    simp only [mem_preimage, mem_univ, iff_true, sphericalCapRim, unitSphere, mem_ofPred_eq,
      mem_sphere_zero_iff_norm, rimMap]
    have hξnorm : ‖(ξ.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ξ.2
    have hξorth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin 4)), o⟫_ℝ = 0 := by
      have hmem : (ξ.1 : EuclideanSpace ℝ (Fin 4)) ∈ W := ξ.1.2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      exact hmem
    constructor
    · have hsq : ‖Real.cos a • o + Real.sin a • (ξ.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, ho_norm, hξnorm, mul_one, mul_one,
          inner_smul_left, inner_smul_right, real_inner_comm, hξorth]
        simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (Real.cos a • o + Real.sin a • (ξ.1 : EuclideanSpace ℝ (Fin 4)))]
    · rw [inner_add_left, inner_smul_left, inner_smul_left, hξorth, real_inner_self_eq_norm_sq, ho_norm]
      simp
  rw [Measure.real, rimMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (rimMap_measurable o a) hrim_meas, hpre,
    subspaceVolume_toSphere_univ_d3 o ho, ← ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.toReal_ofReal (by positivity)]
  ring

theorem MFunc_full_cap_proved
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4))) :
    MFunc o a (sphericalCap o a) = a := by
  unfold MFunc
  rw [vol_s3_cap_proved ha0 ha ho]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases eq_or_lt_of_le ha with rfl | hlt
  · simp [cot_pi_div_two_eq_zero]
  · have hsub : sphericalCap o a ∩ sphericalCapRim o a = sphericalCapRim o a :=
      inter_eq_right.mpr (fun x hx => ⟨hx.1, le_of_eq hx.2.symm⟩)
    rw [hsub, area_s3_cap_rim_proved ha0 hlt ho, Real.cot_eq_cos_div_sin]
    have hsin : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)).ne'
    field_simp [hpi, hsin]
    ring

end BezdekCap
