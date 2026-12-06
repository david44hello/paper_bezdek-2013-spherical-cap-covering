/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.SphereMeasure
public import BezdekCap.Proofs.HigherDProj
public import BezdekCap.Proofs.BasicGeo
public import BezdekCap.Proofs.KKT
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory Filter BigOperators Function
open scoped InnerProductSpace ENNReal Topology Pointwise

/-! ### Part 1: Exact `S^d`-volume of a spherical lune of inradius `r` -/

/-- A standard spherical lune of inradius `r ∈ (0, π/2)` around `q` with axis `e ⊥ q`:
    `stdLune q e r = {X ∈ S^d | |⟪X, e⟫| ≤ tan r * ⟪X, q⟫}`. -/
def stdLune {d : ℕ} (q e : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) | |⟪X, e⟫_ℝ| ≤ Real.tan r * ⟪X, q⟫_ℝ}

lemma measurableSet_stdLune {d : ℕ} (q e : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ) :
    MeasurableSet (stdLune q e r) := by
  have hcl : IsClosed {X : EuclideanSpace ℝ (Fin (d + 1)) | |⟪X, e⟫_ℝ| ≤ Real.tan r * ⟪X, q⟫_ℝ} :=
    isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const))
      (continuous_const.mul (continuous_id.inner continuous_const))
  exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet

/-- Extend an orthonormal pair `(q, e)` in `ℝ^{d+1}` (`d ≥ 1`) to an orthonormal basis `b`
    with `b 0 = q` and `b 1 = e`. -/
private def pairFrame {d : ℕ} (hd : 1 ≤ d)
    (q e : EuclideanSpace ℝ (Fin (d + 1)))
    (hq : ‖q‖ = 1) (he : ‖e‖ = 1) (hqe : ⟪q, e⟫_ℝ = 0) :
    OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := Submodule.span ℝ ({q, e} : Set _)
  have ho2 : Orthonormal ℝ ![q, e] := ⟨fun i => by fin_cases i <;> assumption,
    fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hqe
      · rw [real_inner_comm]; exact hqe
      · exact absurd rfl hij⟩
  have hrg : Set.range ![q, e] = ({q, e} : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    ext y; simp; tauto
  have hE_rank : Module.finrank ℝ E = 2 := by
    rw [show E = Submodule.span ℝ (Set.range ![q, e]) by rw [hrg],
      finrank_span_eq_card ho2.linearIndependent, Fintype.card_fin]
  have hO_rank : Module.finrank ℝ Eᗮ = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal E
    rw [hE_rank, finrank_euclideanSpace_fin] at hsum
    omega
  let bO : OrthonormalBasis (Fin (d - 1)) ℝ Eᗮ :=
    (stdOrthonormalBasis ℝ Eᗮ).reindex (Fintype.equivFinOfCardEq (by simp [hO_rank]))
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun i =>
    if h0 : i.val = 0 then q
    else if h1 : i.val = 1 then e
    else (bO ⟨i.val - 2, by omega⟩ : EuclideanSpace ℝ (Fin (d + 1)))
  have hqE : q ∈ E := Submodule.subset_span (by simp)
  have heE : e ∈ E := Submodule.subset_span (by simp)
  have horth : Orthonormal ℝ v := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [v]
      split_ifs with h0 h1
      · exact hq
      · exact he
      · exact bO.orthonormal.1 _
    · simp only [v]
      split_ifs with hi0 hj0 hi1 hj1
      · exact absurd (Fin.ext (by omega)) hij
      · exact hqe
      · exact (Submodule.mem_orthogonal E _).mp (bO _).2 q hqE
      · rw [real_inner_comm]; exact hqe
      · exact absurd (Fin.ext (by omega)) hij
      · exact (Submodule.mem_orthogonal E _).mp (bO _).2 e heE
      · rw [real_inner_comm]; exact (Submodule.mem_orthogonal E _).mp (bO _).2 q hqE
      · rw [real_inner_comm]; exact (Submodule.mem_orthogonal E _).mp (bO _).2 e heE
      · have hne : (⟨i.val - 2, by omega⟩ : Fin (d - 1)) ≠ ⟨j.val - 2, by omega⟩ := by
          intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        exact bO.orthonormal.2 hne
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    have htop : Submodule.span ℝ (Set.range v) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
    rw [htop, Submodule.top_orthogonal_eq_bot]
  exact OrthonormalBasis.mkOfOrthogonalEqBot horth hbot

private lemma pairFrame_zero {d : ℕ} (hd : 1 ≤ d)
    (q e : EuclideanSpace ℝ (Fin (d + 1)))
    (hq : ‖q‖ = 1) (he : ‖e‖ = 1) (hqe : ⟪q, e⟫_ℝ = 0) :
    pairFrame hd q e hq he hqe 0 = q := by
  dsimp only [pairFrame]; simp

private lemma pairFrame_one {d : ℕ} (hd : 1 ≤ d)
    (q e : EuclideanSpace ℝ (Fin (d + 1)))
    (hq : ‖q‖ = 1) (he : ‖e‖ = 1) (hqe : ⟪q, e⟫_ℝ = 0) :
    pairFrame hd q e hq he hqe ⟨1, by omega⟩ = e := by
  dsimp only [pairFrame]; simp

/-- Exact `S^d`-measure of a standard spherical lune of inradius `r ∈ (0, π/2)`:
    `sphereMeasure d (stdLune q e r) = ENNReal.ofReal (r / π) * sphereMeasure d (unitSphere _)`. -/
lemma sphereMeasure_stdLune_eq {d : ℕ} (hd : 1 ≤ d)
    {q e : EuclideanSpace ℝ (Fin (d + 1))}
    (hq : q ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (he : e ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (hqe : ⟪q, e⟫_ℝ = 0)
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.pi / 2) :
    sphereMeasure d (stdLune q e r) =
      ENNReal.ofReal (r / Real.pi) * sphereMeasure d (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hq_n : ‖q‖ = 1 := by simpa [unitSphere] using hq
  have he_n : ‖e‖ = 1 := by simpa [unitSphere] using he
  have hL_meas : MeasurableSet (stdLune q e r) := measurableSet_stdLune q e r
  have hU_meas : MeasurableSet (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
    Metric.isClosed_sphere.measurableSet
  -- Convert both `sphereMeasure d` values to `volume` of unit-ball cones via `toSphere_apply'`!
  unfold sphereMeasure
  rw [Measure.map_apply (measurableEmbedding_unitSphere_val d).measurable hL_meas,
    Measure.map_apply (measurableEmbedding_unitSphere_val d).measurable hU_meas,
    Measure.toSphere_apply' _ ((measurableEmbedding_unitSphere_val d).measurable hL_meas),
    Measure.toSphere_apply' _ ((measurableEmbedding_unitSphere_val d).measurable hU_meas),
    finrank_euclideanSpace_fin]
  -- Move `ENNReal.ofReal (r / π)` past the `(d + 1)` factor!
  rw [mul_left_comm]
  congr 1
  -- Identify the two cone-ball sets in `ℝ^{d+1}`:
  let C_L : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    {X | X ∈ Metric.ball 0 1 \ {0} ∧ |⟪X, e⟫_ℝ| ≤ Real.tan r * ⟪X, q⟫_ℝ}
  let C_U : Set (EuclideanSpace ℝ (Fin (d + 1))) := Metric.ball 0 1 \ {0}
  have hCL_eq : Ioo (0 : ℝ) 1 •
      (Subtype.val '' (Subtype.val ⁻¹' stdLune q e r : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) = C_L := by
    ext X
    simp only [Set.mem_smul, mem_image, mem_preimage, mem_Ioo, C_L, mem_ofPred_eq, mem_diff,
      Metric.mem_ball, dist_zero_right, mem_singleton_iff]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨⟨y, hy_sph⟩, hyL, rfl⟩, rfl⟩
      have hyn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy_sph
      have htn : ‖t • y‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, hyn, mul_one]
      refine ⟨⟨by rw [htn]; exact ht1, ?_⟩, ?_⟩
      · intro h0; have := congrArg norm h0; rw [htn, norm_zero] at this; linarith
      · rw [real_inner_smul_left, real_inner_smul_left, abs_mul, abs_of_pos ht0]
        have hle := hyL.2
        nlinarith
    · rintro ⟨⟨hX1, hX0⟩, hXle⟩
      have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
      let y : EuclideanSpace ℝ (Fin (d + 1)) := (‖X‖)⁻¹ • X
      have hyn : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hXpos.le), inv_mul_cancel₀ hXpos.ne']
      refine ⟨‖X‖, ⟨hXpos, hX1⟩, y, ⟨⟨y, mem_sphere_zero_iff_norm.mpr hyn⟩, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · exact mem_sphere_zero_iff_norm.mpr hyn
      · simp only [y, real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hXpos)]
        have hinv : 0 < ‖X‖⁻¹ := inv_pos.mpr hXpos
        nlinarith
      · simp only [y, smul_smul, mul_inv_cancel₀ hXpos.ne', one_smul]
  have hCU_eq : Ioo (0 : ℝ) 1 •
      (Subtype.val '' (Subtype.val ⁻¹' unitSphere (EuclideanSpace ℝ (Fin (d + 1))) :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) = C_U := by
    ext X
    simp only [Set.mem_smul, mem_image, mem_preimage, mem_Ioo, C_U, mem_diff,
      Metric.mem_ball, dist_zero_right, mem_singleton_iff]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨⟨y, hy_sph⟩, _, rfl⟩, rfl⟩
      have htn : ‖t • y‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le, mem_sphere_zero_iff_norm.mp hy_sph, mul_one]
      exact ⟨by rw [htn]; exact ht1, fun h0 => by have := congrArg norm h0; rw [htn, norm_zero] at this; linarith⟩
    · rintro ⟨hX1, hX0⟩
      have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
      let y : EuclideanSpace ℝ (Fin (d + 1)) := (‖X‖)⁻¹ • X
      have hyn : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hXpos.le), inv_mul_cancel₀ hXpos.ne']
      refine ⟨‖X‖, ⟨hXpos, hX1⟩, y, ⟨⟨y, mem_sphere_zero_iff_norm.mpr hyn⟩, mem_sphere_zero_iff_norm.mpr hyn, rfl⟩, ?_⟩
      simp only [y, smul_smul, mul_inv_cancel₀ hXpos.ne', one_smul]
  rw [hCL_eq, hCU_eq]
  -- Split `ℝ^{d+1}` orthogonally into `(ℝ × ℝ) × (Fin n → ℝ)` (where `d = n + 1`) using `pairFrame`!
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, by omega⟩
  let b := pairFrame hd q e hq_n he_n hqe
  have hb0 : b 0 = q := pairFrame_zero hd q e hq_n he_n hqe
  have hb1 : b ⟨1, by omega⟩ = e := pairFrame_one hd q e hq_n he_n hqe
  let eStep1 : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  let eStep2 : ℝ × (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1 + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1 + 1) => ℝ) 0).symm
  let eSplit : (ℝ × ℝ) × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1 + 1)) :=
    ((MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl ℝ).prodCongr eStep1)).trans eStep2).trans
      ((MeasurableEquiv.toLp 2 (Fin (n + 1 + 1) → ℝ)).trans b.measurableEquiv.symm)
  have heSplit_mp : MeasurePreserving eSplit volume volume := by
    have m_assoc : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := Fin n → ℝ))
        volume volume :=
      ⟨MeasurableEquiv.prodAssoc.measurable, by
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.volume_eq_prod,
          Measure.volume_eq_prod, Measure.prodAssoc_prod]⟩
    have m_s1 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr eStep1) volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact (MeasurePreserving.id (volume : Measure ℝ)).prod
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have m_s2 : MeasurePreserving eStep2 volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1 + 1) => ℝ) 0).symm
    have m_lp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n + 1 + 1) → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin (n + 1 + 1))
    have m_b : MeasurePreserving b.measurableEquiv.symm volume volume :=
      b.measurePreserving_measurableEquiv.symm b.measurableEquiv
    exact (((m_b.comp m_lp).comp m_s2).comp m_s1).comp m_assoc
  have heSplit_repr : ∀ p : ℝ × ℝ, ∀ z : Fin n → ℝ,
      b.repr (eSplit (p, z)) = WithLp.toLp 2 (Fin.cons p.1 (Fin.cons p.2 z)) := by
    intro p z
    change b.repr (b.repr.symm (WithLp.toLp 2
      (Fin.insertNth (α := fun _ : Fin (n + 1 + 1) => ℝ) 0 p.1
        (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) 0 p.2 z)))) = _
    rw [b.repr.apply_symm_apply, Fin.insertNth_zero, Fin.insertNth_zero]
    simp
  have heSplit_q : ∀ p : ℝ × ℝ, ∀ z : Fin n → ℝ, ⟪eSplit (p, z), q⟫_ℝ = p.1 := by
    intro p z
    rw [← hb0, real_inner_comm, ← b.repr_apply_apply, heSplit_repr]
    simp
  have heSplit_e : ∀ p : ℝ × ℝ, ∀ z : Fin n → ℝ, ⟪eSplit (p, z), e⟫_ℝ = p.2 := by
    intro p z
    rw [← hb1, real_inner_comm, ← b.repr_apply_apply, heSplit_repr]
    change (Fin.cons p.1 (Fin.cons p.2 z) : Fin (n + 1 + 1) → ℝ) (Fin.succ (0 : Fin (n + 1))) = p.2
    simp
  have heSplit_norm_sq : ∀ p : ℝ × ℝ, ∀ z : Fin n → ℝ,
      ‖eSplit (p, z)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 + ∑ j : Fin n, (z j) ^ 2 := by
    intro p z
    rw [← b.repr.norm_map, heSplit_repr, EuclideanSpace.norm_sq_eq]
    simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [add_assoc]
  -- Pull both `C_L` and `C_U` back to `(ℝ × ℝ) × (Fin n → ℝ)` and integrate in 2D polar coordinates!
  have hCL_meas : MeasurableSet C_L := by
    have hcl : IsClosed {X : EuclideanSpace ℝ (Fin (n + 1 + 1)) | |⟪X, e⟫_ℝ| ≤ Real.tan r * ⟪X, q⟫_ℝ} :=
      isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const))
        (continuous_const.mul (continuous_id.inner continuous_const))
    exact (measurableSet_ball.diff (measurableSet_singleton 0)).inter hcl.measurableSet
  have hCU_meas : MeasurableSet C_U := measurableSet_ball.diff (measurableSet_singleton 0)
  have hvol_eq : ∀ (S : Set (EuclideanSpace ℝ (Fin (n + 1 + 1)))), MeasurableSet S →
      volume S = ∫⁻ p : ℝ × ℝ, ∫⁻ z : Fin n → ℝ,
        (eSplit ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) (p, z) ∂volume ∂volume := by
    intro S hS
    rw [← heSplit_mp.measure_preimage hS.nullMeasurableSet, ← lintegral_indicator_one (eSplit.measurable hS),
      Measure.volume_eq_prod]
    exact lintegral_prod (fun q : (ℝ × ℝ) × (Fin n → ℝ) =>
      (eSplit ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) q)
      (measurable_const.indicator (eSplit.measurable hS)).aemeasurable
  rw [hvol_eq C_L hCL_meas, hvol_eq C_U hCU_meas]
  -- Apply `lintegral_comp_polarCoord_symm` to BOTH sides!
  rw [← lintegral_comp_polarCoord_symm, ← lintegral_comp_polarCoord_symm]
  simp only [polarCoord_target, polarCoord_symm_apply]
  -- Define the radial inner integral `J(t) = ∫⁻ z, 1_{t² + ∑ z_j² < 1} dz` (independent of `θ`!)
  let J : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ z : Fin n → ℝ, {z : Fin n → ℝ | t ^ 2 + ∑ j : Fin n, (z j) ^ 2 < 1}.indicator (fun _ => (1 : ℝ≥0∞)) z ∂volume
  have hJ_meas : Measurable J := by
    have hset_m : MeasurableSet {q : ℝ × (Fin n → ℝ) | q.1 ^ 2 + ∑ j : Fin n, (q.2 j) ^ 2 < 1} := by
      have hc : Continuous (fun q : ℝ × (Fin n → ℝ) => q.1 ^ 2 + ∑ j : Fin n, (q.2 j) ^ 2) := by fun_prop
      exact (isOpen_lt hc continuous_const).measurableSet
    exact Measurable.lintegral_prod_right' (measurable_const.indicator hset_m)
  -- For `t > 0` and `θ ∈ (-π, π)`:
  have hL_inner : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 •
        (∫⁻ z : Fin n → ℝ,
          (eSplit ⁻¹' C_L).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1 * Real.cos p.2, p.1 * Real.sin p.2), z) ∂volume) =
      (Icc (-r) r).indicator (fun _ => ENNReal.ofReal p.1 * J p.1) p.2 := by
    intro ⟨t, θ⟩ ⟨ht0, hθ⟩
    dsimp only at ht0 hθ ⊢
    rw [smul_eq_mul]
    have hiff_θ : |Real.sin θ| ≤ Real.tan r * Real.cos θ ↔ θ ∈ Icc (-r) r := by
      have hcos_r : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith, hr⟩
      have htan_pos : 0 < Real.tan r := Real.tan_pos_of_pos_of_lt_pi_div_two hr0 hr
      constructor
      · intro hle
        have hcos_nn : 0 ≤ Real.cos θ := by nlinarith [abs_nonneg (Real.sin θ)]
        have hcos_pos : 0 < Real.cos θ := by
          by_contra h0; push Not at h0
          have hc0 : Real.cos θ = 0 := le_antisymm h0 hcos_nn
          rw [hc0, mul_zero] at hle
          have hs0 : Real.sin θ = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
          have := Real.sin_sq_add_cos_sq θ
          rw [hs0, hc0] at this; norm_num at this
        have hθ_half : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          constructor
          · by_contra h1; push Not at h1
            have : Real.cos θ ≤ 0 := by
              rw [← Real.cos_neg]; exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hθ.1])
            linarith
          · by_contra h1; push Not at h1
            have : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [hθ.2])
            linarith
        have htan_abs : |Real.tan θ| ≤ Real.tan r := by
          rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, div_le_iff₀ hcos_pos]
          exact hle
        rw [abs_le] at htan_abs
        constructor
        · by_contra hlt; push Not at hlt
          have h1 : Real.tan θ < Real.tan (-r) :=
            Real.strictMonoOn_tan hθ_half ⟨by linarith, by linarith⟩ hlt
          rw [Real.tan_neg] at h1; linarith
        · by_contra hlt; push Not at hlt
          have h1 : Real.tan r < Real.tan θ :=
            Real.strictMonoOn_tan ⟨by linarith, hr⟩ hθ_half hlt
          linarith
      · intro hmem
        have hθ_half : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_half
        have h1 : Real.tan θ ≤ Real.tan r := Real.strictMonoOn_tan.monotoneOn hθ_half ⟨by linarith, hr⟩ hmem.2
        have h2 : -Real.tan r ≤ Real.tan θ := by
          rw [← Real.tan_neg]; exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ hθ_half hmem.1
        have habs : |Real.tan θ| ≤ Real.tan r := abs_le.mpr ⟨h2, h1⟩
        rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, div_le_iff₀ hcos_pos] at habs
        exact habs
    have hnorm_t : ∀ z : Fin n → ℝ,
        ‖eSplit ((t * Real.cos θ, t * Real.sin θ), z)‖ ^ 2 = t ^ 2 + ∑ j : Fin n, (z j) ^ 2 := by
      intro z
      rw [heSplit_norm_sq]
      have htr := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hne0 : ∀ z : Fin n → ℝ, eSplit ((t * Real.cos θ, t * Real.sin θ), z) ≠ 0 := by
      intro z h0
      have hsq := hnorm_t z
      rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
      have hsum_nn : 0 ≤ ∑ j : Fin n, (z j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [sq_pos_of_pos ht0]
    by_cases hθr : θ ∈ Icc (-r) r
    · rw [indicator_of_mem hθr]
      congr 1
      refine lintegral_congr fun z => ?_
      have hcond : |⟪eSplit ((t * Real.cos θ, t * Real.sin θ), z), e⟫_ℝ| ≤
          Real.tan r * ⟪eSplit ((t * Real.cos θ, t * Real.sin θ), z), q⟫_ℝ := by
        rw [heSplit_e, heSplit_q, abs_mul, abs_of_pos ht0]
        exact (mul_le_mul_of_nonneg_left (hiff_θ.mpr hθr) ht0.le).trans_eq (by ring)
      have hiff_z : ((t * Real.cos θ, t * Real.sin θ), z) ∈ eSplit ⁻¹' C_L ↔
          t ^ 2 + ∑ j : Fin n, (z j) ^ 2 < 1 := by
        simp only [mem_preimage, C_L, mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
          mem_singleton_iff, hne0 z, not_false_eq_true, and_true, hcond]
        set v := eSplit ((t * Real.cos θ, t * Real.sin θ), z)
        have hvn : ‖v‖ ^ 2 = t ^ 2 + ∑ j : Fin n, (z j) ^ 2 := hnorm_t z
        constructor
        · intro h1; rw [← hvn]; nlinarith [norm_nonneg v]
        · intro h1; rw [← hvn] at h1; nlinarith [norm_nonneg v]
      by_cases hz : t ^ 2 + ∑ j : Fin n, (z j) ^ 2 < 1
      · rw [indicator_of_mem (hiff_z.mpr hz),
          indicator_of_mem (s := {z : Fin n → ℝ | t ^ 2 + ∑ j : Fin n, (z j) ^ 2 < 1}) hz]
      · rw [indicator_of_notMem (fun h => hz (hiff_z.mp h)),
          indicator_of_notMem (s := {z : Fin n → ℝ | t ^ 2 + ∑ j : Fin n, (z j) ^ 2 < 1}) hz]
    · rw [indicator_of_notMem hθr]
      have hnot_cond : ¬(|Real.sin θ| ≤ Real.tan r * Real.cos θ) := fun h => hθr (hiff_θ.mp h)
      have hz0 : ∀ z : Fin n → ℝ,
          (eSplit ⁻¹' C_L).indicator (fun _ => (1 : ℝ≥0∞)) ((t * Real.cos θ, t * Real.sin θ), z) = 0 := by
        intro z
        have hnot : ((t * Real.cos θ, t * Real.sin θ), z) ∉ eSplit ⁻¹' C_L := by
          intro hm
          have hle := hm.2
          rw [heSplit_e, heSplit_q, abs_mul, abs_of_pos ht0] at hle
          exact hnot_cond (le_of_mul_le_mul_left (by linarith : t * |Real.sin θ| ≤ t * (Real.tan r * Real.cos θ)) ht0)
        rw [indicator_of_notMem hnot]
      rw [lintegral_congr hz0, lintegral_zero, mul_zero]
  have hU_inner : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 •
        (∫⁻ z : Fin n → ℝ,
          (eSplit ⁻¹' C_U).indicator (fun _ => (1 : ℝ≥0∞)) ((p.1 * Real.cos p.2, p.1 * Real.sin p.2), z) ∂volume) =
      ENNReal.ofReal p.1 * J p.1 := by
    intro ⟨t, θ⟩ ⟨ht0, _⟩
    dsimp only at ht0 ⊢
    rw [smul_eq_mul]
    congr 1
    refine lintegral_congr fun z => ?_
    have hnorm_t : ‖eSplit ((t * Real.cos θ, t * Real.sin θ), z)‖ ^ 2 = t ^ 2 + ∑ j : Fin n, (z j) ^ 2 := by
      rw [heSplit_norm_sq]; nlinarith [Real.cos_sq_add_sin_sq θ]
    have hne0 : eSplit ((t * Real.cos θ, t * Real.sin θ), z) ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at hnorm_t
      have hsum_nn : 0 ≤ ∑ j : Fin n, (z j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [sq_pos_of_pos ht0]
    have hiff_z : ((t * Real.cos θ, t * Real.sin θ), z) ∈ eSplit ⁻¹' C_U ↔
        t ^ 2 + ∑ j : Fin n, (z j) ^ 2 < 1 := by
      simp only [mem_preimage, C_U, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff,
        hne0, not_false_eq_true, and_true]
      set v := eSplit ((t * Real.cos θ, t * Real.sin θ), z)
      constructor
      · intro h1; rw [← hnorm_t]; nlinarith [norm_nonneg v]
      · intro h1; rw [← hnorm_t] at h1; nlinarith [norm_nonneg v]
    by_cases hz : t ^ 2 + ∑ j : Fin n, (z j) ^ 2 < 1
    · rw [indicator_of_mem (hiff_z.mpr hz),
        indicator_of_mem (s := {z : Fin n → ℝ | t ^ 2 + ∑ j : Fin n, (z j) ^ 2 < 1}) hz]
    · rw [indicator_of_notMem (fun h => hz (hiff_z.mp h)),
        indicator_of_notMem (s := {z : Fin n → ℝ | t ^ 2 + ∑ j : Fin n, (z j) ^ 2 < 1}) hz]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hL_inner,
    setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hU_inner]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmL : Measurable (fun p : ℝ × ℝ => (Icc (-r) r).indicator (fun _ => ENNReal.ofReal p.1 * J p.1) p.2) := by
    have h1 : Measurable (fun p : ℝ × ℝ => (ENNReal.ofReal p.1 * J p.1) * (Icc (-r) r).indicator (fun _ => (1 : ℝ≥0∞)) p.2) :=
      ((measurable_fst.ennreal_ofReal).mul (hJ_meas.comp measurable_fst)).mul
        ((measurable_const.indicator measurableSet_Icc).comp measurable_snd)
    convert h1 using 1; ext ⟨t, θ⟩; by_cases h : θ ∈ Icc (-r) r <;> simp [h]
  have hmU : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * J p.1) :=
    (measurable_fst.ennreal_ofReal).mul (hJ_meas.comp measurable_fst)
  rw [lintegral_prod _ hmL.aemeasurable, lintegral_prod _ hmU.aemeasurable]
  have hsub_r : Icc (-r) r ⊆ Ioo (-Real.pi) Real.pi := fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h1L : ∀ t : ℝ, ∫⁻ θ in Ioo (-Real.pi) Real.pi, (Icc (-r) r).indicator (fun _ => ENNReal.ofReal t * J t) θ ∂volume =
      ENNReal.ofReal (2 * r) * (ENNReal.ofReal t * J t) := fun t => by
    rw [setLIntegral_indicator measurableSet_Icc, inter_eq_left.mpr hsub_r, setLIntegral_const,
      Real.volume_Icc, mul_comm]
    congr 1; ring_nf
  have h1U : ∀ t : ℝ, ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal t * J t ∂volume =
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal t * J t) := fun t => by
    rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
    congr 1; ring_nf
  simp_rw [h1L, h1U]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  congr 1
  field_simp [Real.pi_ne_zero]

/-! ### Part 2: Balanced Cap Union Inequality on `S^n` (`n ≥ 1`) via Spherical Voronoi Cells -/

/-- The 1D polar radial integral `Φ_n(t) = ∫⁻ ρ in Ioo 0 t, ENNReal.ofReal (sin ρ ^ (n - 1))`. -/
private def polarSinInt (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ρ in Ioo (0 : ℝ) t, ENNReal.ofReal (Real.sin ρ ^ (n - 1)) ∂volume

private lemma polarSinInt_mono (n : ℕ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    polarSinInt n t₁ ≤ polarSinInt n t₂ :=
  lintegral_mono_set (Ioo_subset_Ioo_right h)

private lemma polarSinInt_ne_top (n : ℕ) {t : ℝ} (ht : t ≤ Real.pi) :
    polarSinInt n t ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt ?_ (show ENNReal.ofReal Real.pi < ⊤ from ENNReal.ofReal_lt_top))
  calc
    polarSinInt n t ≤ ∫⁻ _ in Ioo (0 : ℝ) Real.pi, (1 : ℝ≥0∞) ∂volume := by
      refine (lintegral_mono_set (Ioo_subset_Ioo_right ht)).trans ?_
      refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun ρ hρ => ?_)
      have h1 : Real.sin ρ ^ (n - 1) ≤ 1 :=
        pow_le_one₀ (Real.sin_pos_of_pos_of_lt_pi hρ.1 hρ.2).le (Real.sin_le_one ρ)
      exact ENNReal.ofReal_le_one.mpr h1
    _ = ENNReal.ofReal Real.pi := by simp [Real.volume_Ioo]

private lemma polarSinInt_pos (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ Real.pi / 2) :
    0 < polarSinInt n t := by
  have hsub : Ioo (t / 2) t ⊆ Ioo (0 : ℝ) t := fun ρ hρ => ⟨by linarith [hρ.1], hρ.2⟩
  have hc_pos : 0 < Real.sin (t / 2) ^ (n - 1) :=
    pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) _
  have hle : ENNReal.ofReal (Real.sin (t / 2) ^ (n - 1)) * ENNReal.ofReal (t / 2) ≤ polarSinInt n t := by
    calc
      ENNReal.ofReal (Real.sin (t / 2) ^ (n - 1)) * ENNReal.ofReal (t / 2)
          = ∫⁻ _ in Ioo (t / 2) t, ENNReal.ofReal (Real.sin (t / 2) ^ (n - 1)) ∂volume := by
            rw [setLIntegral_const, Real.volume_Ioo]; congr 1; ring_nf
      _ ≤ ∫⁻ ρ in Ioo (t / 2) t, ENNReal.ofReal (Real.sin ρ ^ (n - 1)) ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun ρ hρ => ?_)
            apply ENNReal.ofReal_le_ofReal
            exact pow_le_pow_left₀ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).le
              (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
                ⟨by linarith [hρ.1, Real.pi_pos], by linarith [hρ.2]⟩ hρ.1.le) _
      _ ≤ polarSinInt n t := lintegral_mono_set hsub
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne') hle

/-- Key 1D ratio inequality on `[0, π/2]`: for every `α ∈ (0, π/2)` and `R ∈ [0, π/2]`,
    `Φ(π/2) * Φ(min α R) ≥ Φ(α) * Φ(R)`. -/
private lemma polarSinInt_min_mul_ge (n : ℕ) {α R : ℝ}
    (hα0 : 0 < α) (hα : α < Real.pi / 2) (hR0 : 0 ≤ R) (hR : R ≤ Real.pi / 2) :
    polarSinInt n α * polarSinInt n R ≤ polarSinInt n (Real.pi / 2) * polarSinInt n (min α R) := by
  by_cases hle : R ≤ α
  · rw [min_eq_right hle]
    exact mul_le_mul_of_nonneg_right (polarSinInt_mono n hα.le) zero_le
  · push Not at hle
    rw [min_eq_left hle.le, mul_comm (polarSinInt n (Real.pi / 2))]
    exact mul_le_mul_of_nonneg_left (polarSinInt_mono n hR) zero_le

/-- **Balanced Cap Union Inequality on `S^n` (`n ≥ 1`)**:
    If `u : Fin s → S^n` satisfies `0 ∈ conv{u j}` (strictly positive weights `lam j > 0`, `∑ lam j • u j = 0`),
    then for every `0 < α < π/2` and any unit vector `e ∈ S^n`,
    `sphereMeasure n (⋃ j, {x ∈ S^n | cos α < ⟪x, u j⟫}) ≥ 2 * sphereMeasure n {x ∈ S^n | cos α < ⟪x, e⟫}`! -/
lemma balanced_cap_union_ge_two_caps {n : ℕ} (hn : 1 ≤ n)
    {s : ℕ} (u : Fin s → EuclideanSpace ℝ (Fin (n + 1))) (lam : Fin s → ℝ)
    (hu : ∀ j, u j ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))))
    (hlam_pos : ∀ j, 0 < lam j) (hlam_sum : ∑ j, lam j = 1) (hbal : ∑ j, lam j • u j = 0)
    {e : EuclideanSpace ℝ (Fin (n + 1))} (he : e ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))))
    {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) :
    2 * sphereMeasure n {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e⟫_ℝ} ≤
      sphereMeasure n (⋃ j : Fin s, {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, u j⟫_ℝ}) := by
  -- Note `s ≥ 1` because `∑ j : Fin s, lam j = 1`.
  have hs_ne : Nonempty (Fin s) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp at hlam_sum
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⋃ j : Fin s, {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, u j⟫_ℝ}
  -- Disjoint tie-broken Voronoi cells `D i` partitioning `unitSphere`:
  let D : Fin s → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i =>
    {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) |
      (∀ j : Fin s, ⟪x, u j⟫_ℝ ≤ ⟪x, u i⟫_ℝ) ∧ (∀ j : Fin s, j < i → ⟪x, u j⟫_ℝ < ⟪x, u i⟫_ℝ)}
  have hD_meas : ∀ i, MeasurableSet (D i) := fun i => by
    have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j : Fin s, ⟪x, u j⟫_ℝ ≤ ⟪x, u i⟫_ℝ} := by
      rw [show {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j : Fin s, ⟪x, u j⟫_ℝ ≤ ⟪x, u i⟫_ℝ} =
        ⋂ j : Fin s, {x | ⟪x, u j⟫_ℝ ≤ ⟪x, u i⟫_ℝ} by ext x; simp]
      exact MeasurableSet.iInter fun j =>
        (isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)).measurableSet
    have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j : Fin s, j < i → ⟪x, u j⟫_ℝ < ⟪x, u i⟫_ℝ} := by
      rw [show {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j : Fin s, j < i → ⟪x, u j⟫_ℝ < ⟪x, u i⟫_ℝ} =
        ⋂ j : Fin s, ⋂ (_ : j < i), {x | ⟪x, u j⟫_ℝ < ⟪x, u i⟫_ℝ} by ext x; simp]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)).measurableSet
    exact Metric.isClosed_sphere.measurableSet.inter (h1.inter h2)
  have hD_disj : Pairwise (Disjoint on D) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact not_lt_of_ge (hxi.2.1 j) (hxj.2.2 i hlt)
    · exact not_lt_of_ge (hxj.2.1 i) (hxi.2.2 j hgt)
  have hD_union : (⋃ i : Fin s, D i) = unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩; exact hi.1
    · intro hx
      -- Pick the smallest `i : Fin s` maximizing `⟪x, u i⟫`!
      have hne_u : (Finset.univ : Finset (Fin s)).Nonempty := Finset.univ_nonempty
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j => ⟪x, u j⟫_ℝ) hne_u
      let M : Finset (Fin s) := Finset.univ.filter fun j => ⟪x, u j⟫_ℝ = ⟪x, u i₀⟫_ℝ
      have hM_ne : M.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let i := M.min' hM_ne
      have hi_mem : i ∈ M := Finset.min'_mem M hM_ne
      have hi_eq : ⟪x, u i⟫_ℝ = ⟪x, u i₀⟫_ℝ := (Finset.mem_filter.mp hi_mem).2
      refine ⟨i, hx, fun j => by rw [hi_eq]; exact hi₀ j (Finset.mem_univ j), fun j hj => ?_⟩
      have hle : ⟪x, u j⟫_ℝ ≤ ⟪x, u i⟫_ℝ := by rw [hi_eq]; exact hi₀ j (Finset.mem_univ j)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hjM : j ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hi_eq⟩
      exact not_le_of_gt hj (Finset.min'_le M j hjM)
  -- Key property 1: For every `i`, `D i ∩ U = D i ∩ {x | cos α < ⟪x, u i⟫}`!
  have hDU_eq : ∀ i, D i ∩ U = {x ∈ D i | Real.cos α < ⟪x, u i⟫_ℝ} := by
    intro i; ext x
    simp only [mem_inter_iff, U, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hxi, ⟨j, _, hlt⟩⟩
      exact ⟨hxi, lt_of_lt_of_le hlt (hxi.2.1 j)⟩
    · rintro ⟨hxi, hlt⟩
      exact ⟨hxi, ⟨i, hxi.1, hlt⟩⟩
  -- Key property 2: Every `x ∈ D i` satisfies `0 ≤ ⟪x, u i⟫` (by balance `∑ lam j • u j = 0`)!
  have hD_nn : ∀ i, ∀ x ∈ D i, 0 ≤ ⟪x, u i⟫_ℝ := by
    intro i x hx
    have h0 : ∑ j : Fin s, lam j * ⟪x, u j⟫_ℝ = 0 := by
      have h1 : ⟪x, ∑ j : Fin s, lam j • u j⟫_ℝ = 0 := by rw [hbal, inner_zero_right]
      simpa [inner_sum, real_inner_smul_right] using h1
    have hle : ∑ j : Fin s, lam j * ⟪x, u j⟫_ℝ ≤ ∑ j : Fin s, lam j * ⟪x, u i⟫_ℝ :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx.2.1 j) (hlam_pos j).le
    rw [h0, ← Finset.sum_mul, hlam_sum, one_mul] at hle
    exact hle
  -- Key property 3: For each `i`, `polarSinInt n (π/2) * sphereMeasure n (D i ∩ U) ≥ polarSinInt n α * sphereMeasure n (D i)`!
  have hcell_ge : ∀ i : Fin s,
      polarSinInt n α * sphereMeasure n (D i) ≤
        polarSinInt n (Real.pi / 2) * sphereMeasure n (D i ∩ U) := by
    intro i
    have hU_meas_i : MeasurableSet (D i ∩ U) := by
      rw [hDU_eq i]
      have hopen : IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | Real.cos α < ⟪x, u i⟫_ℝ} :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      exact (hD_meas i).inter hopen.measurableSet
    rw [← lintegral_indicator_one (hD_meas i), ← lintegral_indicator_one hU_meas_i]
    change polarSinInt n α * ∫⁻ X, (D i).indicator (fun _ => (1 : ℝ≥0∞)) X ∂sphereMeasure n ≤
      polarSinInt n (Real.pi / 2) * ∫⁻ X, (D i ∩ U).indicator (fun _ => (1 : ℝ≥0∞)) X ∂sphereMeasure n
    rw [lintegral_sphereMeasure_polar hn (u i) (hu i) (measurable_const.indicator (hD_meas i)),
      lintegral_sphereMeasure_polar hn (u i) (hu i) (measurable_const.indicator hU_meas_i)]
    rw [← lintegral_const_mul' _ _ (polarSinInt_ne_top n (by linarith)),
      ← lintegral_const_mul' _ _ (polarSinInt_ne_top n (by linarith))]
    refine lintegral_mono fun ξ => ?_
    let W := (Submodule.span ℝ ({u i} : Set (EuclideanSpace ℝ (Fin (n + 1)))))ᗮ
    have hui_n : ‖u i‖ = 1 := by simpa [unitSphere] using hu i
    have hξ_o : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (n + 1))), u i⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun ρ =>
      Real.cos ρ • u i + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1)))
    have hγ_dot_ui : ∀ ρ, ⟪γ ρ, u i⟫_ℝ = Real.cos ρ := fun ρ => by
      simp [γ, inner_add_left, real_inner_smul_left, hξ_o, real_inner_self_eq_norm_sq, hui_n]
    let I : Set ℝ := {ρ ∈ Ioo (0 : ℝ) Real.pi | γ ρ ∈ D i}
    -- `I ⊆ Ioc 0 (π/2)` because `0 ≤ ⟪γ ρ, u i⟫ = cos ρ`!
    have hI_le_pi2 : ∀ ρ ∈ I, ρ ≤ Real.pi / 2 := by
      intro ρ hρ
      have hnn : 0 ≤ Real.cos ρ := by rw [← hγ_dot_ui ρ]; exact hD_nn i _ hρ.2
      by_contra hgt; push Not at hgt
      have hneg : Real.cos ρ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hρ.1.2])
      linarith
    -- `I` is downward-closed on `(0, π)`: if `0 < ρ₁ < ρ₂` and `ρ₂ ∈ I`, then `ρ₁ ∈ I`!
    have hI_down : ∀ {ρ₁ ρ₂ : ℝ}, 0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ ∈ I → ρ₁ ∈ I := by
      intro ρ₁ ρ₂ h1 h12 h2
      have hρ1_oo : ρ₁ ∈ Ioo (0 : ℝ) Real.pi := ⟨h1, lt_trans h12 h2.1.2⟩
      have hsin1 : 0 < Real.sin ρ₁ := Real.sin_pos_of_pos_of_lt_pi hρ1_oo.1 hρ1_oo.2
      have hsin2 : 0 < Real.sin ρ₂ := Real.sin_pos_of_pos_of_lt_pi h2.1.1 h2.1.2
      have hγ1_unit : γ ρ₁ ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := by
        rw [unitSphere, mem_sphere_zero_iff_norm]
        have hξn : ‖(ξ.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
        have hsq : ‖γ ρ₁‖ ^ 2 = 1 := by
          simp only [γ]; rw [norm_add_sq_real, norm_smul, norm_smul, hui_n, hξn, mul_one, mul_one,
            real_inner_smul_left, real_inner_smul_right, real_inner_comm, hξ_o]
          simp [Real.cos_sq_add_sin_sq]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
      -- `cot ρ₁ > cot ρ₂` because `sin(ρ₂ - ρ₁) > 0`!
      have hcot_gt : Real.cot ρ₂ < Real.cot ρ₁ := by
        rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ hsin2 hsin1]
        have hsin_sub : 0 < Real.sin (ρ₂ - ρ₁) :=
          Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h12) (by linarith [h2.1.2])
        rw [Real.sin_sub] at hsin_sub
        linarith
      have hcomp_j : ∀ j : Fin s,
          (⟪γ ρ₂, u j⟫_ℝ ≤ ⟪γ ρ₂, u i⟫_ℝ → ⟪γ ρ₁, u j⟫_ℝ ≤ ⟪γ ρ₁, u i⟫_ℝ) ∧
          (⟪γ ρ₂, u j⟫_ℝ < ⟪γ ρ₂, u i⟫_ℝ → ⟪γ ρ₁, u j⟫_ℝ < ⟪γ ρ₁, u i⟫_ℝ) := by
        intro j
        have h1_le : ⟪u i, u j⟫_ℝ ≤ 1 := inner_le_one_of_unitSphere (hu i) (hu j)
        have hdif1 : ⟪γ ρ₁, u i⟫_ℝ - ⟪γ ρ₁, u j⟫_ℝ =
            Real.sin ρ₁ * (Real.cot ρ₁ * (1 - ⟪u i, u j⟫_ℝ) - ⟪(ξ.1 : EuclideanSpace ℝ (Fin (n + 1))), u j⟫_ℝ) := by
          simp only [γ, inner_add_left, real_inner_smul_left, hξ_o, real_inner_self_eq_norm_sq, hui_n]
          rw [Real.cot_eq_cos_div_sin]; field_simp [hsin1.ne']; ring
        have hdif2 : ⟪γ ρ₂, u i⟫_ℝ - ⟪γ ρ₂, u j⟫_ℝ =
            Real.sin ρ₂ * (Real.cot ρ₂ * (1 - ⟪u i, u j⟫_ℝ) - ⟪(ξ.1 : EuclideanSpace ℝ (Fin (n + 1))), u j⟫_ℝ) := by
          simp only [γ, inner_add_left, real_inner_smul_left, hξ_o, real_inner_self_eq_norm_sq, hui_n]
          rw [Real.cot_eq_cos_div_sin]; field_simp [hsin2.ne']; ring
        have hmono : Real.cot ρ₂ * (1 - ⟪u i, u j⟫_ℝ) ≤ Real.cot ρ₁ * (1 - ⟪u i, u j⟫_ℝ) :=
          mul_le_mul_of_nonneg_right hcot_gt.le (by linarith)
        constructor
        · intro hle
          have h2nn : 0 ≤ Real.cot ρ₂ * (1 - ⟪u i, u j⟫_ℝ) - ⟪(ξ.1 : EuclideanSpace ℝ (Fin (n + 1))), u j⟫_ℝ := by
            have : 0 ≤ ⟪γ ρ₂, u i⟫_ℝ - ⟪γ ρ₂, u j⟫_ℝ := by linarith
            rw [hdif2] at this
            exact nonneg_of_mul_nonneg_right this hsin2
          have h1nn : 0 ≤ Real.sin ρ₁ * (Real.cot ρ₁ * (1 - ⟪u i, u j⟫_ℝ) - ⟪(ξ.1 : EuclideanSpace ℝ (Fin (n + 1))), u j⟫_ℝ) :=
            mul_nonneg hsin1.le (by linarith)
          linarith
        · intro hlt
          have h2p : 0 < Real.cot ρ₂ * (1 - ⟪u i, u j⟫_ℝ) - ⟪(ξ.1 : EuclideanSpace ℝ (Fin (n + 1))), u j⟫_ℝ := by
            have : 0 < ⟪γ ρ₂, u i⟫_ℝ - ⟪γ ρ₂, u j⟫_ℝ := by linarith
            rw [hdif2] at this
            exact pos_of_mul_pos_right this hsin2.le
          have h1p : 0 < Real.sin ρ₁ * (Real.cot ρ₁ * (1 - ⟪u i, u j⟫_ℝ) - ⟪(ξ.1 : EuclideanSpace ℝ (Fin (n + 1))), u j⟫_ℝ) :=
            mul_pos hsin1 (by linarith)
          linarith
      exact ⟨hρ1_oo, hγ1_unit, fun j => (hcomp_j j).1 (h2.2.2.1 j), fun j hj => (hcomp_j j).2 (h2.2.2.2 j hj)⟩
    -- Let `R = sSup (I ∪ {0}) ∈ [0, π/2]`: then `Ioo 0 R ⊆ I ⊆ Ioc 0 R`!
    let R : ℝ := sSup (I ∪ {0})
    have hbdd : BddAbove (I ∪ {0}) := ⟨Real.pi / 2, fun ρ hρ => by
      rcases hρ with h1 | h2
      · exact hI_le_pi2 ρ h1
      · rw [mem_singleton_iff.mp h2]; positivity⟩
    have hR0 : 0 ≤ R := le_csSup hbdd (Or.inr rfl)
    have hR_le : R ≤ Real.pi / 2 := csSup_le ⟨0, Or.inr rfl⟩ fun ρ hρ => by
      rcases hρ with h1 | h2
      · exact hI_le_pi2 ρ h1
      · rw [mem_singleton_iff.mp h2]; positivity
    have hI_sub : I ⊆ Ioc (0 : ℝ) R := fun ρ hρ => ⟨hρ.1.1, le_csSup hbdd (Or.inl hρ)⟩
    have hIoo_sub : Ioo (0 : ℝ) R ⊆ I := by
      intro ρ hρ
      have hlt_sSup : ρ < sSup (I ∪ {0}) := hρ.2
      obtain ⟨ρ₂, hρ₂, hlt₂⟩ := exists_lt_of_lt_csSup (s := I ∪ {0}) ⟨0, Or.inr rfl⟩ hlt_sSup
      rcases hρ₂ with h2I | h20
      · exact hI_down hρ.1 hlt₂ h2I
      · rw [mem_singleton_iff.mp h20] at hlt₂; linarith [hρ.1]
    -- Evaluate both `I`-integral and `I ∩ Ioo 0 α`-integral as `polarSinInt n R` and `polarSinInt n (min α R)`!
    have hL_eq : (∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin ρ ^ (n - 1)) * (D i).indicator (fun _ => (1 : ℝ≥0∞)) (γ ρ) ∂volume) =
        polarSinInt n R := by
      have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin ρ ^ (n - 1)) * (D i).indicator (fun _ => (1 : ℝ≥0∞)) (γ ρ) =
          I.indicator (fun ρ => ENNReal.ofReal (Real.sin ρ ^ (n - 1))) ρ := fun ρ hρ => by
        by_cases hm : γ ρ ∈ D i
        · rw [indicator_of_mem hm, mul_one, indicator_of_mem (show ρ ∈ I from ⟨hρ, hm⟩)]
        · rw [indicator_of_notMem hm, mul_zero, indicator_of_notMem (fun h : ρ ∈ I => hm h.2)]
      have hI_ae : I =ᵐ[volume] Ioo (0 : ℝ) R := by
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · have hsub : I \ Ioo (0 : ℝ) R ⊆ {R} := fun ρ ⟨h1, h2⟩ =>
            mem_singleton_iff.mpr (le_antisymm (hI_sub h1).2 (by by_contra hlt; push Not at hlt; exact h2 ⟨(hI_sub h1).1, hlt⟩))
          exact measure_mono_null hsub (measure_singleton R)
        · rw [Set.sdiff_eq_empty.mpr hIoo_sub, measure_empty]
      have hI_meas : MeasurableSet I :=
        measurableSet_Ioo.inter ((hD_meas i).preimage (by unfold γ; fun_prop : Continuous γ).measurable)
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_indicator hI_meas,
        inter_eq_left.mpr (fun _ h => h.1), setLIntegral_congr hI_ae]
      rfl
    have hR_eq : (∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin ρ ^ (n - 1)) * (D i ∩ U).indicator (fun _ => (1 : ℝ≥0∞)) (γ ρ) ∂volume) =
        polarSinInt n (min α R) := by
      have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin ρ ^ (n - 1)) * (D i ∩ U).indicator (fun _ => (1 : ℝ≥0∞)) (γ ρ) =
          (I ∩ Ioo (0 : ℝ) α).indicator (fun ρ => ENNReal.ofReal (Real.sin ρ ^ (n - 1))) ρ := fun ρ hρ => by
        have hiff : γ ρ ∈ D i ∩ U ↔ ρ ∈ I ∩ Ioo (0 : ℝ) α := by
          rw [hDU_eq i]
          simp only [mem_inter_iff, mem_ofPred_eq, I, hγ_dot_ui ρ, mem_Ioo]
          constructor
          · rintro ⟨hD, hcos⟩
            refine ⟨⟨hρ, hD⟩, hρ.1, ?_⟩
            by_contra hge; push Not at hge
            have := Real.strictAntiOn_cos.antitoneOn ⟨hα0.le, by linarith⟩ ⟨hρ.1.le, hρ.2.le⟩ hge
            linarith
          · rintro ⟨⟨_, hD⟩, _, hlt⟩
            exact ⟨hD, Real.strictAntiOn_cos ⟨hρ.1.le, hρ.2.le⟩ ⟨hα0.le, by linarith⟩ hlt⟩
        by_cases hm : γ ρ ∈ D i ∩ U
        · rw [indicator_of_mem hm, mul_one, indicator_of_mem (hiff.mp hm)]
        · rw [indicator_of_notMem hm, mul_zero, indicator_of_notMem (fun h => hm (hiff.mpr h))]
      have hI_meas : MeasurableSet I :=
        measurableSet_Ioo.inter ((hD_meas i).preimage (by unfold γ; fun_prop : Continuous γ).measurable)
      have hIA_ae : I ∩ Ioo (0 : ℝ) α =ᵐ[volume] Ioo (0 : ℝ) (min α R) := by
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · have hsub : (I ∩ Ioo (0 : ℝ) α) \ Ioo (0 : ℝ) (min α R) ⊆ {R} := fun ρ ⟨⟨h1, h2⟩, hnot⟩ => by
            have hleR : ρ ≤ R := (hI_sub h1).2
            refine mem_singleton_iff.mpr (le_antisymm hleR ?_)
            by_contra hlt; push Not at hlt
            exact hnot ⟨h2.1, lt_min h2.2 hlt⟩
          exact measure_mono_null hsub (measure_singleton R)
        · have hsub : Ioo (0 : ℝ) (min α R) ⊆ I ∩ Ioo (0 : ℝ) α := fun ρ hρ =>
            ⟨hIoo_sub ⟨hρ.1, lt_of_lt_of_le hρ.2 (min_le_right _ _)⟩,
              ⟨hρ.1, lt_of_lt_of_le hρ.2 (min_le_left _ _)⟩⟩
          rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
        setLIntegral_indicator (hI_meas.inter measurableSet_Ioo),
        inter_eq_left.mpr (fun _ h => h.1.1), setLIntegral_congr hIA_ae]
      rfl
    rw [hL_eq, hR_eq]
    exact polarSinInt_min_mul_ge n hα0 hα hR0 hR_le
  -- Sum `hcell_ge` over all `i : Fin s`!
  have hsum_ge : polarSinInt n α * sphereMeasure n (unitSphere (EuclideanSpace ℝ (Fin (n + 1)))) ≤
      polarSinInt n (Real.pi / 2) * sphereMeasure n U := by
    have hU_sub : U ⊆ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := iUnion_subset fun _ _ h => h.1
    have hU_union : (⋃ i : Fin s, (D i ∩ U)) = U := by
      rw [← Set.iUnion_inter, hD_union, inter_eq_right.mpr hU_sub]
    have hDU_meas : ∀ i, MeasurableSet (D i ∩ U) := fun i => by
      rw [hDU_eq i]
      have hopen : IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | Real.cos α < ⟪x, u i⟫_ℝ} :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      exact (hD_meas i).inter hopen.measurableSet
    have hDU_disj : Pairwise (Disjoint on fun i => D i ∩ U) := fun i j hij =>
      (hD_disj hij).mono inter_subset_left inter_subset_left
    rw [← hD_union, ← hU_union, measure_iUnion hD_disj hD_meas, measure_iUnion hDU_disj hDU_meas,
      tsum_fintype, tsum_fintype, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hcell_ge i
  -- Evaluate `sphereMeasure n (unitSphere)` and `sphereMeasure n {x ∈ S^n | cos α < ⟪x, e⟫}` via polar coordinates around `e`!
  let We := (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin (n + 1)))))ᗮ
  have : (subspaceVolume We).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure We
  have he_n : ‖e‖ = 1 := by simpa [unitSphere] using he
  have hcap_eq : sphereMeasure n {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e⟫_ℝ} =
      (subspaceVolume We).toSphere univ * polarSinInt n α := by
    have hm : MeasurableSet {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e⟫_ℝ} := by
      have hopen : IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | Real.cos α < ⟪x, e⟫_ℝ} :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      exact Metric.isClosed_sphere.measurableSet.inter hopen.measurableSet
    rw [← lintegral_indicator_one hm]
    change ∫⁻ X, {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e⟫_ℝ}.indicator
      (fun _ => (1 : ℝ≥0∞)) X ∂sphereMeasure n = _
    rw [lintegral_sphereMeasure_polar hn e he (measurable_const.indicator hm)]
    have hin : ∀ ξ : Metric.sphere (0 : We) 1,
        ∫⁻ ρ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin ρ ^ (n - 1)) *
          {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e⟫_ℝ}.indicator (fun _ => (1 : ℝ≥0∞))
            (Real.cos ρ • e + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1)))) ∂volume = polarSinInt n α := by
      intro ξ
      have hξo : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (n + 1))), e⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
      have hξn : ‖(ξ.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
      have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin ρ ^ (n - 1)) *
            {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e⟫_ℝ}.indicator (fun _ => (1 : ℝ≥0∞))
              (Real.cos ρ • e + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1)))) =
          (Ioo (0 : ℝ) α).indicator (fun ρ => ENNReal.ofReal (Real.sin ρ ^ (n - 1))) ρ := fun ρ hρ => by
        have hdot : ⟪Real.cos ρ • e + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1))), e⟫_ℝ = Real.cos ρ := by
          simp [inner_add_left, real_inner_smul_left, hξo, real_inner_self_eq_norm_sq, he_n]
        have hunit : Real.cos ρ • e + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1))) ∈
            unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := by
          rw [unitSphere, mem_sphere_zero_iff_norm]
          have hsq : ‖Real.cos ρ • e + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, he_n, hξn, mul_one, mul_one,
              real_inner_smul_left, real_inner_smul_right, real_inner_comm, hξo]
            simp [Real.cos_sq_add_sin_sq]
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
        have hiff : Real.cos α < Real.cos ρ ↔ ρ < α := by
          constructor
          · intro hlt; by_contra hge; push Not at hge
            have := Real.strictAntiOn_cos.antitoneOn ⟨hα0.le, by linarith⟩ ⟨hρ.1.le, hρ.2.le⟩ hge
            linarith
          · intro hlt; exact Real.strictAntiOn_cos ⟨hρ.1.le, hρ.2.le⟩ ⟨hα0.le, by linarith⟩ hlt
        by_cases hρa : ρ ∈ Ioo (0 : ℝ) α
        · rw [indicator_of_mem hρa,
            indicator_of_mem (s := {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e⟫_ℝ})
              ⟨hunit, by rw [hdot]; exact hiff.mpr hρa.2⟩, mul_one]
        · rw [indicator_of_notMem hρa,
            indicator_of_notMem (s := {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e⟫_ℝ})
              (fun hm => hρa ⟨hρ.1, hiff.mp (by rw [← hdot]; exact hm.2)⟩), mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_indicator measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_right (by linarith))]
      rfl
    simp_rw [hin]
    rw [lintegral_const, mul_comm]
  have hsph_eq : sphereMeasure n (unitSphere (EuclideanSpace ℝ (Fin (n + 1)))) =
      (subspaceVolume We).toSphere univ * (2 * polarSinInt n (Real.pi / 2)) := by
    have hU_m : MeasurableSet (unitSphere (EuclideanSpace ℝ (Fin (n + 1)))) := Metric.isClosed_sphere.measurableSet
    rw [← lintegral_indicator_one hU_m]
    change ∫⁻ X, (unitSphere (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ => (1 : ℝ≥0∞)) X ∂sphereMeasure n = _
    rw [lintegral_sphereMeasure_polar hn e he (measurable_const.indicator hU_m)]
    have hsym : ∫⁻ ρ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin ρ ^ (n - 1)) ∂volume =
        2 * polarSinInt n (Real.pi / 2) := by
      have hunion : Ioo (0 : ℝ) Real.pi =ᵐ[volume] Ioo (0 : ℝ) (Real.pi / 2) ∪ Ioo (Real.pi / 2) Real.pi := by
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · have hsub : Ioo (0 : ℝ) Real.pi \ (Ioo (0 : ℝ) (Real.pi / 2) ∪ Ioo (Real.pi / 2) Real.pi) ⊆ {Real.pi / 2} := by
            intro ρ ⟨hρ, hnot⟩
            refine mem_singleton_iff.mpr ?_
            rcases lt_trichotomy ρ (Real.pi / 2) with h1 | h2 | h3
            · exact False.elim (hnot (Or.inl ⟨hρ.1, h1⟩))
            · exact h2
            · exact False.elim (hnot (Or.inr ⟨h3, hρ.2⟩))
          exact measure_mono_null hsub (measure_singleton _)
        · have hsub : Ioo (0 : ℝ) (Real.pi / 2) ∪ Ioo (Real.pi / 2) Real.pi ⊆ Ioo (0 : ℝ) Real.pi :=
            union_subset (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]))
              (Ioo_subset_Ioo_left (by positivity))
          rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
      have hdisj : Disjoint (Ioo (0 : ℝ) (Real.pi / 2)) (Ioo (Real.pi / 2) Real.pi) :=
        Set.disjoint_left.mpr fun ρ h1 h2 => not_lt_of_gt h1.2 h2.1
      have hhalf2 : ∫⁻ ρ in Ioo (Real.pi / 2) Real.pi, ENNReal.ofReal (Real.sin ρ ^ (n - 1)) ∂volume =
          polarSinInt n (Real.pi / 2) := by
        have hmp : MeasurePreserving (fun ρ : ℝ => Real.pi - ρ) volume volume := by
          have h1 := (measurePreserving_add_left (volume : Measure ℝ) Real.pi).comp
            (Measure.measurePreserving_neg (volume : Measure ℝ))
          convert h1 using 1; ext ρ; simp [sub_eq_add_neg]
        have hpre : (fun ρ : ℝ => Real.pi - ρ) ⁻¹' Ioo (Real.pi / 2) Real.pi = Ioo (0 : ℝ) (Real.pi / 2) := by
          ext ρ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        have hemb : MeasurableEmbedding (fun ρ : ℝ => Real.pi - ρ) :=
          (Homeomorph.subLeft Real.pi).measurableEmbedding
        rw [← lintegral_indicator measurableSet_Ioo, ← hmp.lintegral_comp_emb hemb]
        have hrew : (fun ρ : ℝ => (Ioo (Real.pi / 2) Real.pi).indicator
            (fun x => ENNReal.ofReal (Real.sin x ^ (n - 1))) (Real.pi - ρ)) =
            (Ioo (0 : ℝ) (Real.pi / 2)).indicator (fun ρ => ENNReal.ofReal (Real.sin ρ ^ (n - 1))) := by
          ext ρ
          by_cases h : ρ ∈ Ioo (0 : ℝ) (Real.pi / 2)
          · have h' : Real.pi - ρ ∈ Ioo (Real.pi / 2) Real.pi := ⟨by linarith [h.2], by linarith [h.1]⟩
            rw [indicator_of_mem h', indicator_of_mem h, Real.sin_pi_sub]
          · have h' : Real.pi - ρ ∉ Ioo (Real.pi / 2) Real.pi := fun hm => h ⟨by linarith [hm.2], by linarith [hm.1]⟩
            rw [indicator_of_notMem h', indicator_of_notMem h]
        rw [hrew, lintegral_indicator measurableSet_Ioo]
        rfl
      rw [setLIntegral_congr hunion, lintegral_union measurableSet_Ioo hdisj, hhalf2]
      show polarSinInt n (Real.pi / 2) + polarSinInt n (Real.pi / 2) = 2 * polarSinInt n (Real.pi / 2)
      rw [two_mul]
    have hin : ∀ ξ : Metric.sphere (0 : We) 1,
        ∫⁻ ρ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin ρ ^ (n - 1)) *
          (unitSphere (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ => (1 : ℝ≥0∞))
            (Real.cos ρ • e + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1)))) ∂volume =
        2 * polarSinInt n (Real.pi / 2) := by
      intro ξ
      have hξo : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (n + 1))), e⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
      have hξn : ‖(ξ.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
      have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin ρ ^ (n - 1)) *
            (unitSphere (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ => (1 : ℝ≥0∞))
              (Real.cos ρ • e + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1)))) =
          ENNReal.ofReal (Real.sin ρ ^ (n - 1)) := fun ρ _ => by
        have hunit : Real.cos ρ • e + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1))) ∈
            unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := by
          rw [unitSphere, mem_sphere_zero_iff_norm]
          have hsq : ‖Real.cos ρ • e + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, he_n, hξn, mul_one, mul_one,
              real_inner_smul_left, real_inner_smul_right, real_inner_comm, hξo]
            simp [Real.cos_sq_add_sin_sq]
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
        rw [indicator_of_mem hunit, mul_one]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, hsym]
    simp_rw [hin]
    rw [lintegral_const, mul_comm]
  rw [hcap_eq]
  rw [hsph_eq] at hsum_ge
  have hpi2_ne0 : polarSinInt n (Real.pi / 2) ≠ 0 := (polarSinInt_pos n (by positivity) le_rfl).ne'
  have hpi2_top : polarSinInt n (Real.pi / 2) ≠ ⊤ := polarSinInt_ne_top n (by linarith [Real.pi_pos])
  have hrearr : polarSinInt n (Real.pi / 2) * (2 * ((subspaceVolume We).toSphere univ * polarSinInt n α)) ≤
      polarSinInt n (Real.pi / 2) * sphereMeasure n U := by
    convert hsum_ge using 1
    ring
  have hmul_inv : (polarSinInt n (Real.pi / 2))⁻¹ *
      (polarSinInt n (Real.pi / 2) * (2 * ((subspaceVolume We).toSphere univ * polarSinInt n α))) ≤
      (polarSinInt n (Real.pi / 2))⁻¹ * (polarSinInt n (Real.pi / 2) * sphereMeasure n U) :=
    mul_le_mul_of_nonneg_left hrearr zero_le
  simp_rw [← mul_assoc, ENNReal.inv_mul_cancel hpi2_ne0 hpi2_top, one_mul] at hmul_inv
  rwa [← mul_assoc]

/-! ### Part 3: Compactness of inball & positivity of inradius for positive-volume bodies -/

/-- A closed spherically convex set `K ⊂ S^d` with positive inradius `0 < r = r(K) < π`
    contains a closed spherical cap `B(q, r) ⊆ K` attaining `r`. -/
lemma exists_inball_of_pos_inradius {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hr_pos : 0 < sphericalInradius K)
    (hr_lt_pi : sphericalInradius K < Real.pi) :
    ∃ q ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      sphericalCap q (sphericalInradius K) ⊆ K := by
  let r := sphericalInradius K
  have hr_le_pi : r ≤ Real.pi := sphericalInradius_le_pi K
  have hex : ∀ n : ℕ, ∃ (rn : ℝ) (qn : EuclideanSpace ℝ (Fin (d + 1))),
      r - 1 / ((n : ℝ) + 2) < rn ∧ 0 ≤ rn ∧ rn ≤ r ∧
      qn ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ∧ sphericalCap qn rn ⊆ K := by
    intro n
    have hlt : r - 1 / ((n : ℝ) + 2) < sSup {t : ℝ | 0 ≤ t ∧ t ≤ Real.pi ∧
        ∃ q ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), sphericalCap q t ⊆ K} := by
      change r - 1 / ((n : ℝ) + 2) < r; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hne : {t : ℝ | 0 ≤ t ∧ t ≤ Real.pi ∧
        ∃ q ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), sphericalCap q t ⊆ K}.Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty] at he
      have : r = 0 := by unfold r sphericalInradius; rw [he, Real.sSup_empty]
      linarith
    obtain ⟨rn, ⟨hrn0, hrn_pi, qn, hqn, hcap⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨rn, qn, hgt, hrn0, le_sphericalInradius hrn0 hrn_pi hqn hcap, hqn, hcap⟩
  choose rn qn hrn_gt hrn0 hrn_le hqn_unit hcap_n using hex
  have hcomp : IsCompact (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := isCompact_sphere 0 1
  obtain ⟨q, hq_unit, φ, hφ_mono, hq_tend⟩ := hcomp.tendsto_subseq hqn_unit
  have hr_tend : Tendsto (rn ∘ φ) atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => r - 1 / ((φ n : ℝ) + 2))
      (h := fun _ => r) ?_ tendsto_const_nhds (fun n => (hrn_gt (φ n)).le) (fun n => hrn_le (φ n))
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact h1.comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.sub hinv
  have hq_norm : ‖q‖ = 1 := by simpa [unitSphere] using hq_unit
  have hint_sub : ∀ y ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      Real.cos r < ⟪y, q⟫_ℝ → y ∈ K := by
    intro y hy hlt
    have hdiff_tend : Tendsto (fun n => ⟪y, qn (φ n)⟫_ℝ - Real.cos (rn (φ n))) atTop (𝓝 (⟪y, q⟫_ℝ - Real.cos r)) :=
      ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hq_tend).sub
        ((Real.continuous_cos.tendsto r).comp hr_tend)
    obtain ⟨N, hN⟩ := (hdiff_tend.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).exists
    exact hcap_n (φ N) ⟨hy, by linarith⟩
  refine ⟨q, hq_unit, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.2 with heq | hlt
  · have hx_norm : ‖x‖ = 1 := by simpa [unitSphere] using hx.1
    have hxq_gt : -1 < ⟪x, q⟫_ℝ := by
      rw [← heq]
      have h1 : Real.cos Real.pi < Real.cos r :=
        Real.strictAntiOn_cos ⟨hr_pos.le, hr_le_pi⟩ ⟨Real.pi_pos.le, le_rfl⟩ hr_lt_pi
      rwa [Real.cos_pi] at h1
    have hxq_lt1 : ⟪x, q⟫_ℝ < 1 := by
      rw [← heq]
      have h1 : Real.cos r < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hr_pos.le, hr_le_pi⟩ hr_pos
      rwa [Real.cos_zero] at h1
    let f : ℕ → EuclideanSpace ℝ (Fin (d + 1)) := fun n =>
      let t : ℝ := 1 / ((n : ℝ) + 2)
      let v : EuclideanSpace ℝ (Fin (d + 1)) := (1 - t) • x + t • q
      (‖v‖)⁻¹ • v
    have hf_mem : ∀ n, f n ∈ K := fun n => by
      let t : ℝ := 1 / ((n : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by simp only [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      let v : EuclideanSpace ℝ (Fin (d + 1)) := (1 - t) • x + t • q
      have hv_sq : ‖v‖ ^ 2 = (1 - t) ^ 2 + 2 * (1 - t) * t * ⟪x, q⟫_ℝ + t ^ 2 := by
        simp only [v]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg ht0.le, hx_norm, hq_norm, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right]
        ring
      have hv_pos : 0 < ‖v‖ := by
        have hsq_pos : 0 < ‖v‖ ^ 2 := by
          rw [hv_sq]
          have h1 : 0 < (1 - t) * t * (1 + ⟪x, q⟫_ℝ) :=
            mul_pos (mul_pos (sub_pos.mpr ht1) ht0) (by linarith [hxq_gt])
          nlinarith [sq_nonneg (1 - 2 * t)]
        nlinarith [norm_nonneg v]
      have hv_lt1 : ‖v‖ < 1 := by
        have hsq_lt1 : ‖v‖ ^ 2 < 1 := by
          rw [hv_sq]; nlinarith [mul_pos (sub_pos.mpr ht1) ht0]
        nlinarith [norm_nonneg v]
      have hfn_unit : f n ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
        simp only [f, t, v, unitSphere, mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      refine hint_sub (f n) hfn_unit ?_
      have hdot : ⟪f n, q⟫_ℝ = ((1 - t) * ⟪x, q⟫_ℝ + t) / ‖v‖ := by
        simp only [f, t, v, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hq_norm,
          inv_mul_eq_div]
        ring
      rw [hdot, lt_div_iff₀ hv_pos, heq]
      have hv_ge : 1 - 2 * t ≤ ‖v‖ := by
        have h1 : ‖(1 - t) • x‖ - ‖t • q‖ ≤ ‖(1 - t) • x + t • q‖ := by
          have := norm_sub_norm_le ((1 - t) • x) (-(t • q))
          simpa [sub_neg_eq_add, norm_neg] using this
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le,
          hx_norm, hq_norm, mul_one, mul_one] at h1
        linarith
      by_cases hc : 0 ≤ ⟪x, q⟫_ℝ
      · nlinarith
      · nlinarith
    have hf_tend : Tendsto f atTop (𝓝 x) := by
      have ht_tend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hv_tend : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / ((n : ℝ) + 2)) • x +
          ((1 : ℝ) / ((n : ℝ) + 2)) • q) atTop (𝓝 x) := by
        have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tend).smul_const x).add (ht_tend.smul_const q)
        simpa using h1
      have hnorm_tend : Tendsto (fun n : ℕ => ‖(1 - (1 : ℝ) / ((n : ℝ) + 2)) • x +
          ((1 : ℝ) / ((n : ℝ) + 2)) • q‖) atTop (𝓝 1) := by
        simpa [hx_norm] using hv_tend.norm
      simpa [f] using (hnorm_tend.inv₀ one_ne_zero).smul hv_tend
    exact (isClosedSphericallyConvex_isClosed hK).mem_of_tendsto hf_tend (Filter.Eventually.of_forall hf_mem)
  · exact hint_sub x hx.1 hlt

/-- If a closed spherically convex set `K ⊂ S^d` (`d ≥ 1`) has positive `S^d`-volume,
    then its spherical inradius is strictly positive (`0 < sphericalInradius K`). -/
lemma inradius_pos_of_vol_pos {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hvol : 0 < (sphereMeasure d).real K) :
    0 < sphericalInradius K := by
  -- Since `Vol(K) > 0`, `K` cannot lie in any proper subspace `S ≠ ⊤` (by `sphereMeasure_submodule_eq_zero`)!
  have hspan_top : Submodule.span ℝ K = ⊤ := by
    by_contra hne
    have h0 : sphereMeasure d (Submodule.span ℝ K : Set (EuclideanSpace ℝ (Fin (d + 1)))) = 0 :=
      sphereMeasure_submodule_eq_zero _ hne
    have hK0 : sphereMeasure d K = 0 := measure_mono_null Submodule.subset_span h0
    rw [Measure.real, hK0] at hvol; simp at hvol
  -- Extract a basis `xs : Fin (d + 1) → ℝ^{d+1}` of `ℝ^{d+1}` contained in `K`!
  obtain ⟨I, hIK, hI_span, hI_li⟩ := exists_linearIndependent ℝ K
  have hI_top : Submodule.span ℝ I = ⊤ := hI_span.trans hspan_top
  let bI : Module.Basis I ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_top])
  have hI_fin : Finite I := Module.Finite.finite_basis bI
  letI : Fintype I := Fintype.ofFinite I
  have hcardI : Fintype.card I = d + 1 := by
    have := Module.finrank_eq_card_basis bI
    rw [finrank_euclideanSpace_fin] at this
    exact this.symm
  let eI : Fin (d + 1) ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  let b : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) := bI.reindex eI.symm
  have hb_mem : ∀ i : Fin (d + 1), b i ∈ K := fun i => by
    have h1 : b i = (eI i : EuclideanSpace ℝ (Fin (d + 1))) := by simp [b, bI]
    rw [h1]
    exact hIK (eI i).2
  let eC : (Fin (d + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    b.equivFun.symm.toContinuousLinearEquiv
  rcases hK with ⟨C, w₀, hC, hw₀, hCw₀, rfl⟩
  let p : EuclideanSpace ℝ (Fin (d + 1)) := eC (fun _ => 1)
  have hp_ne : p ≠ 0 := by
    intro h0
    have h1 : (fun _ : Fin (d + 1) => (1 : ℝ)) = 0 := eC.injective (by rw [map_zero]; exact h0)
    have := congrFun h1 0
    norm_num at this
  let pHat : EuclideanSpace ℝ (Fin (d + 1)) := (‖p‖)⁻¹ • p
  have hpHat_unit : pHat ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp_ne)]
  have hpHat_pos : ∀ i : Fin (d + 1), 0 < eC.symm pHat i := fun i => by
    have h1 : eC.symm pHat = (‖p‖)⁻¹ • (fun _ : Fin (d + 1) => (1 : ℝ)) := by
      simp only [pHat, map_smul, p, ContinuousLinearEquiv.symm_apply_apply]
    rw [h1, Pi.smul_apply, smul_eq_mul, mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr hp_ne)
  let U : Set (EuclideanSpace ℝ (Fin (d + 1))) := {y | ∀ i : Fin (d + 1), 0 < eC.symm y i}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin (d + 1), {y | 0 < eC.symm y i} by ext y; simp [U]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp eC.symm.continuous)
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open pHat hpHat_pos
  let r : ℝ := min (Real.pi / 4) (δ / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (half_pos hδ_pos)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hcap_sub : sphericalCap pHat r ⊆ C ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
    intro y hy
    refine ⟨?_, hy.1⟩
    have hy_dist : y ∈ Metric.ball pHat δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hyn : ‖y‖ = 1 := by simpa [unitSphere] using hy.1
      have hpn : ‖pHat‖ = 1 := by simpa [unitSphere] using hpHat_unit
      have hsq : ‖y - pHat‖ ^ 2 ≤ r ^ 2 := by
        have h1 : ‖y - pHat‖ ^ 2 = 2 - 2 * ⟪y, pHat⟫_ℝ := by rw [norm_sub_sq_real, hyn, hpn]; ring
        have h2 : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
          have := Real.cos_two_mul (r / 2); rw [show 2 * (r / 2) = r by ring] at this
          linarith [Real.sin_sq_add_cos_sq (r / 2)]
        have h3 : Real.sin (r / 2) ^ 2 ≤ (r / 2) ^ 2 := by
          have h4 : |Real.sin (r / 2)| ≤ r / 2 :=
            le_trans Real.abs_sin_le_abs (by rw [abs_of_pos (half_pos hr_pos)])
          nlinarith [sq_abs (Real.sin (r / 2)), abs_nonneg (Real.sin (r / 2))]
        linarith [hy.2]
      nlinarith [norm_nonneg (y - pHat)]
    have hy_U : ∀ i : Fin (d + 1), 0 < eC.symm y i := hball_sub hy_dist
    have hy_eq : y = ∑ i : Fin (d + 1), (eC.symm y i) • b i := by
      have h1 := (b.sum_repr y).symm
      simpa [eC] using h1
    rw [hy_eq]
    have h0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ C := by
      have := hC.2.2 (b 0) (hb_mem 0).1 0 le_rfl; simpa using this
    have hadd : ∀ x y, x ∈ C → y ∈ C → x + y ∈ C := fun x y hx hy => by
      have hm := hC.2.1 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h2 := hC.2.2 _ hm 2 (by norm_num)
      rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at h2
    have hgen : ∀ s : Finset (Fin (d + 1)), ∑ i ∈ s, (eC.symm y i) • b i ∈ C := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using h0
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd _ _ (hC.2.2 (b a) (hb_mem a).1 (eC.symm y a) (hy_U a).le) ih
    exact hgen Finset.univ
  exact lt_of_lt_of_le hr_pos (le_sphericalInradius hr_pos.le (by linarith [min_le_left (Real.pi / 4) (δ / 2), Real.pi_pos])
    hpHat_unit hcap_sub)

/-! ### Part 4: Full Discharge of `BezdekSchneiderVolumeInradius` from Standard Axioms Alone -/

/-- **Bezdek--Schneider (2010), Theorem 2** discharged completely from Lean's standard axioms!
    For every `d ≥ 2` and every closed spherically convex set `K ⊂ S^d`,
    `Vol_d(K) ≤ (Vol_d(S^d) / π) * r(K)`. -/
theorem bezdek_schneider_vol_inradius_proved : BezdekSchneiderVolumeInradius := by
  intro d hd K hK
  -- Degenerate case 1: `Vol_d(K) = 0`.
  by_cases hvol0 : (sphereMeasure d).real K ≤ 0
  · have hv0 : (sphereMeasure d).real K = 0 := le_antisymm hvol0 measureReal_nonneg
    rw [hv0]
    exact mul_nonneg (div_nonneg measureReal_nonneg Real.pi_pos.le) (sphericalInradius_nonneg K)
  push Not at hvol0
  -- So `0 < Vol_d(K)`, hence `0 < r := sphericalInradius K ≤ π / 2`!
  let r : ℝ := sphericalInradius K
  have hr_pos : 0 < r := inradius_pos_of_vol_pos (by omega) hK hvol0
  have hr_le : r ≤ Real.pi / 2 :=
    sphericalInradius_le_pi_div_two_of_convex (rank_euclideanSpace_ge_two (by omega)) hK
  -- Extract a closed hemisphere `K ⊆ closedHemisphere w₀ = sphericalCap w₀ (π/2)`!
  obtain ⟨C, w₀, hC, hw₀, hCw₀, hK_eq⟩ := hK
  have hK_conv : IsClosedSphericallyConvex K := ⟨C, w₀, hC, hw₀, hCw₀, hK_eq⟩
  have hK_hemi : K ⊆ sphericalCap w₀ (Real.pi / 2) := by
    intro x hx
    rw [hK_eq] at hx
    exact ⟨hx.2, by rw [Real.cos_pi_div_two]; exact hCw₀ x hx.1⟩
  -- Degenerate case 2: `r = π / 2`!
  rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
  · -- `Vol_d(K) ≤ Vol_d(H_{w₀}) = (1/2) * Vol_d(S^d) = (Vol_d(S^d) / π) * (π/2)`!
    have hhemi_vol : (sphereMeasure d).real (sphericalCap w₀ (Real.pi / 2)) =
        (1 / 2 : ℝ) * (sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
      -- By antipodal symmetry `X ↦ -X`, `H_{w₀}` and `H_{-w₀}` have equal measure and cover `S^d` with null overlap `{⟪X, w₀⟫ = 0}`!
      have hneg_mp : MeasurePreserving (fun X : EuclideanSpace ℝ (Fin (d + 1)) => -X)
          (sphereMeasure d) (sphereMeasure d) := by
        -- Pull back via `toSphere` and `measurePreserving_neg volume`!
        let fS : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := fun x => ⟨-x.1, by simp [mem_sphere_zero_iff_norm.mp x.2]⟩
        have hfS_m : Measurable fS := (continuous_neg.comp continuous_subtype_val).measurable.subtype_mk
        have hmap_toSph : Measure.map fS (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
            (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
          ext s hs
          rw [Measure.map_apply hfS_m hs, Measure.toSphere_apply' _ (hfS_m hs), Measure.toSphere_apply' _ hs]
          congr 1
          have hpre : (fun x : EuclideanSpace ℝ (Fin (d + 1)) => -x) ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
              Ioo (0 : ℝ) 1 • (Subtype.val '' (fS ⁻¹' s)) := by
            ext x; simp only [mem_preimage, Set.mem_smul, mem_image, mem_Ioo]
            constructor
            · rintro ⟨t, ht, _, ⟨⟨y, hy⟩, hys, rfl⟩, htx⟩
              refine ⟨t, ht, -y, ⟨⟨-y, by simp [mem_sphere_zero_iff_norm.mp hy]⟩, ?_, rfl⟩, ?_⟩
              · show fS ⟨-y, _⟩ ∈ s; simpa [fS] using hys
              · rw [smul_neg, htx, neg_neg]
            · rintro ⟨t, ht, _, ⟨⟨y, hy⟩, hys, rfl⟩, rfl⟩
              refine ⟨t, ht, -y, ⟨⟨-y, by simp [mem_sphere_zero_iff_norm.mp hy]⟩, hys, rfl⟩, by rw [smul_neg]⟩
          rw [← hpre]
          exact (Measure.measurePreserving_neg volume).measure_preimage
            (by
              -- `Ioo 0 1 • (Subtype.val '' s)` is measurable!
              have hEq : Ioo (0 : ℝ) 1 • (Subtype.val '' s) =
                  Subtype.val '' (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (d + 1))) ⁻¹'
                    (s ×ˢ Iio ⟨1, mem_Ioi.2 one_pos⟩)) := by
                ext x; simp only [Set.mem_smul, mem_image, mem_Ioo, mem_preimage, mem_prod, mem_Iio]
                constructor
                · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨⟨y, hy⟩, hys, rfl⟩, rfl⟩
                  have hne : t • y ≠ 0 := fun h0 => by
                    have := congrArg norm h0
                    rw [norm_smul, Real.norm_of_nonneg ht0.le, mem_sphere_zero_iff_norm.mp hy, mul_one, norm_zero] at this
                    linarith
                  refine ⟨⟨t • y, hne⟩, ?_, rfl⟩
                  have hsymm : (homeomorphUnitSphereProd _).symm (⟨y, hy⟩, ⟨t, ht0⟩) = ⟨t • y, hne⟩ := by ext; simp
                  have happ := congrArg (homeomorphUnitSphereProd _) hsymm
                  rw [Homeomorph.apply_symm_apply] at happ; rw [← happ]; exact ⟨hys, ht1⟩
                · rintro ⟨⟨x, hne⟩, ⟨hxs, hxl⟩, rfl⟩
                  set p := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (d + 1))) ⟨x, hne⟩
                  exact ⟨p.2.1, ⟨p.2.2, hxl⟩, p.1.1, ⟨p.1, hxs, rfl⟩,
                    by simp [p, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
              rw [hEq]
              exact ((MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
                ((Homeomorph.measurableEmbedding _).measurable (hs.prod measurableSet_Iio))).nullMeasurableSet)
        refine ⟨continuous_neg.measurable, ?_⟩
        unfold sphereMeasure
        rw [Measure.map_map continuous_neg.measurable (measurableEmbedding_unitSphere_val d).measurable,
          show (fun X => -X) ∘ Subtype.val = Subtype.val ∘ fS by ext x; rfl,
          ← Measure.map_map (measurableEmbedding_unitSphere_val d).measurable hfS_m, hmap_toSph]
      have hH_meas : MeasurableSet (sphericalCap w₀ (Real.pi / 2)) := by
        have hcl : IsClosed {X : EuclideanSpace ℝ (Fin (d + 1)) | Real.cos (Real.pi / 2) ≤ ⟪X, w₀⟫_ℝ} :=
          isClosed_le continuous_const (continuous_id.inner continuous_const)
        exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet
      have hH_neg : (fun X => -X) ⁻¹' sphericalCap w₀ (Real.pi / 2) = sphericalCap (-w₀) (Real.pi / 2) := by
        ext X; simp [sphericalCap, unitSphere, Real.cos_pi_div_two]
      have hH_eq : sphereMeasure d (sphericalCap (-w₀) (Real.pi / 2)) =
          sphereMeasure d (sphericalCap w₀ (Real.pi / 2)) := by
        rw [← hH_neg, hneg_mp.measure_preimage hH_meas.nullMeasurableSet]
      have hH_inter : sphereMeasure d (sphericalCap w₀ (Real.pi / 2) ∩ sphericalCap (-w₀) (Real.pi / 2)) = 0 := by
        let H0 : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
          (Submodule.span ℝ ({w₀} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
        have hne : H0 ≠ ⊤ := by
          intro ht; have hm : w₀ ∈ H0 := by rw [ht]; trivial
          have h0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hm
          rw [real_inner_self_eq_norm_sq, show ‖w₀‖ = 1 by simpa [unitSphere] using hw₀] at h0; norm_num at h0
        have hsub : sphericalCap w₀ (Real.pi / 2) ∩ sphericalCap (-w₀) (Real.pi / 2) ⊆ (H0 : Set _) := by
          intro X ⟨h1, h2⟩
          change X ∈ H0
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
          have h1' : 0 ≤ ⟪X, w₀⟫_ℝ := by simpa [sphericalCap, Real.cos_pi_div_two] using h1.2
          have h2' : ⟪X, w₀⟫_ℝ ≤ 0 := by simpa [sphericalCap, Real.cos_pi_div_two] using h2.2
          linarith
        exact measure_mono_null hsub (sphereMeasure_submodule_eq_zero H0 hne)
      have hH_union : sphericalCap w₀ (Real.pi / 2) ∪ sphericalCap (-w₀) (Real.pi / 2) =
          unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
        ext X; simp only [mem_union, sphericalCap, Real.cos_pi_div_two, inner_neg_right, mem_ofPred_eq]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_total 0 ⟪X, w₀⟫_ℝ with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, by linarith⟩
      have hH_neg_meas : MeasurableSet (sphericalCap (-w₀) (Real.pi / 2)) := by
        have hcl : IsClosed {X : EuclideanSpace ℝ (Fin (d + 1)) | Real.cos (Real.pi / 2) ≤ ⟪X, -w₀⟫_ℝ} :=
          isClosed_le continuous_const (continuous_id.inner continuous_const)
        exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet
      have hsum := measure_union_add_inter (μ := sphereMeasure d) (sphericalCap w₀ (Real.pi / 2)) hH_neg_meas
      rw [hH_union, hH_inter, add_zero, hH_eq] at hsum
      have hreal := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
      simp only [Measure.real] at hreal ⊢
      linarith
    have hle := measureReal_mono (μ := sphereMeasure d) hK_hemi
    rw [hhemi_vol] at hle
    change (sphereMeasure d).real K ≤ _ * r
    rw [hr_eq]
    have hEq : (sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) / Real.pi * (Real.pi / 2) =
        (1 / 2 : ℝ) * (sphereMeasure d).real (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
      field_simp [Real.pi_ne_zero]
    linarith
  -- Main case: `0 < r < π / 2`!
  -- Step 1: Attain an inball `B(q, r) ⊆ K` and invoke `KKT.lemma_4_1_balanced_contact_proved`!
  -- Wait: for `exists_inball_of_pos_inradius`, note `r < π/2 < π`!
  obtain ⟨q, hq_unit, hball⟩ := exists_inball_of_pos_inradius hK_conv hr_pos (by linarith [Real.pi_pos])
  obtain ⟨s, u, lam, hu_orth, hlam_pos, hlam_sum, hbal, hK_poly⟩ :=
    lemma_4_1_balanced_contact_proved (by omega) (by positivity : (0 : ℝ) < Real.pi / 2) le_rfl
      hw₀ hK_conv hK_hemi hq_unit hr_pos hr_lt rfl hball
  -- Step 2: Pick any unit vector `e ∈ q^⊥ ∩ S^d` and form the standard lune `L = stdLune q e r`!
  let W := (Submodule.span ℝ ({q} : Set (EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  let bW : OrthonormalBasis (Fin d) ℝ W := orthoComplementBasis q hq_unit
  let e : EuclideanSpace ℝ (Fin (d + 1)) := (bW ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin (d + 1)))
  have he_unit : e ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [unitSphere, mem_sphere_zero_iff_norm]
    exact bW.orthonormal.1 ⟨0, by omega⟩
  have hqe : ⟪q, e⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (bW ⟨0, by omega⟩).2
  -- Step 3: Prove `sphereMeasure d K ≤ sphereMeasure d (stdLune q e r)` by polar integration around `q`!
  have hK_le_L : sphereMeasure d K ≤ sphereMeasure d (stdLune q e r) := by
    let P : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      {X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) | ∀ j : Fin s, ⟪X, u j⟫_ℝ ≤ Real.tan r * ⟪X, q⟫_ℝ}
    have hK_sub_P : K ⊆ P := fun X hX => ⟨(hK_hemi hX).1, hK_poly X hX⟩
    have hP_meas : MeasurableSet P := by
      have h1 : MeasurableSet {X : EuclideanSpace ℝ (Fin (d + 1)) | ∀ j : Fin s, ⟪X, u j⟫_ℝ ≤ Real.tan r * ⟪X, q⟫_ℝ} := by
        rw [show {X : EuclideanSpace ℝ (Fin (d + 1)) | ∀ j : Fin s, ⟪X, u j⟫_ℝ ≤ Real.tan r * ⟪X, q⟫_ℝ} =
          ⋂ j : Fin s, {X | ⟪X, u j⟫_ℝ ≤ Real.tan r * ⟪X, q⟫_ℝ} by ext X; simp]
        exact MeasurableSet.iInter fun j =>
          (isClosed_le (continuous_id.inner continuous_const)
            (continuous_const.mul (continuous_id.inner continuous_const))).measurableSet
      exact Metric.isClosed_sphere.measurableSet.inter h1
    refine (measure_mono hK_sub_P).trans ?_
    rw [← lintegral_indicator_one hP_meas, ← lintegral_indicator_one (measurableSet_stdLune q e r)]
    change ∫⁻ X, P.indicator (fun _ => (1 : ℝ≥0∞)) X ∂sphereMeasure d ≤
      ∫⁻ X, (stdLune q e r).indicator (fun _ => (1 : ℝ≥0∞)) X ∂sphereMeasure d
    rw [lintegral_sphereMeasure_polar (by omega) q hq_unit (measurable_const.indicator hP_meas),
      lintegral_sphereMeasure_polar (by omega) q hq_unit (measurable_const.indicator (measurableSet_stdLune q e r))]
    -- Swap `∫⁻ ξ` and `∫⁻ ρ in Ioo 0 π` on BOTH sides!
    have hm_P : Measurable (fun p : Metric.sphere (0 : W) 1 × ℝ =>
        ENNReal.ofReal (Real.sin p.2 ^ (d - 1)) *
          P.indicator (fun _ => (1 : ℝ≥0∞)) (Real.cos p.2 • q + Real.sin p.2 • (p.1.1 : EuclideanSpace ℝ (Fin (d + 1))))) := by
      refine (((Real.continuous_sin.pow (d - 1)).measurable.comp measurable_snd).ennreal_ofReal).mul
        ((measurable_const.indicator hP_meas).comp ?_)
      have hc : Continuous (fun p : Metric.sphere (0 : W) 1 × ℝ =>
          Real.cos p.2 • q + Real.sin p.2 • (p.1.1 : EuclideanSpace ℝ (Fin (d + 1)))) := by fun_prop
      exact hc.measurable
    have hm_L : Measurable (fun p : Metric.sphere (0 : W) 1 × ℝ =>
        ENNReal.ofReal (Real.sin p.2 ^ (d - 1)) *
          (stdLune q e r).indicator (fun _ => (1 : ℝ≥0∞)) (Real.cos p.2 • q + Real.sin p.2 • (p.1.1 : EuclideanSpace ℝ (Fin (d + 1))))) := by
      refine (((Real.continuous_sin.pow (d - 1)).measurable.comp measurable_snd).ennreal_ofReal).mul
        ((measurable_const.indicator (measurableSet_stdLune q e r)).comp ?_)
      have hc : Continuous (fun p : Metric.sphere (0 : W) 1 × ℝ =>
          Real.cos p.2 • q + Real.sin p.2 • (p.1.1 : EuclideanSpace ℝ (Fin (d + 1)))) := by fun_prop
      exact hc.measurable
    rw [lintegral_lintegral_swap hm_P.aemeasurable]
    conv_rhs => rw [lintegral_lintegral_swap hm_L.aemeasurable]
    have hne_pi2 : ∀ᵐ ρ ∂volume, ρ ≠ Real.pi / 2 := by
      rw [ae_iff]; simpa using (measure_singleton (Real.pi / 2) : volume {Real.pi / 2} = 0)
    refine setLIntegral_mono_ae' measurableSet_Ioo (hne_pi2.mono fun ρ hρ_ne hρ => ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    -- Compare the `S(W) ≅ S^{d-1}` slices of `P` and `L` at fixed `ρ ∈ (0, π)`!
    have hq_n : ‖q‖ = 1 := by simpa [unitSphere] using hq_unit
    have hsin_ρ : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ.1 hρ.2
    have htan_r : 0 < Real.tan r := Real.tan_pos_of_pos_of_lt_pi_div_two hr_pos hr_lt
    -- Push `W` isometrically to `ℝ^d` via `bW.repr : W ≃ₗᵢ EuclideanSpace ℝ (Fin d)`!
    let fS : Metric.sphere (0 : W) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      fun ξ => ⟨bW.repr ξ.1, by rw [mem_sphere_zero_iff_norm, bW.repr.norm_map, mem_sphere_zero_iff_norm.mp ξ.2]⟩
    have hfS_m : Measurable fS := (bW.repr.continuous.comp continuous_subtype_val).measurable.subtype_mk
    have hfS_map : Measure.map fS (subspaceVolume W).toSphere =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
      have hrankW : Module.finrank ℝ W = d := finrank_ortho_unit q hq_unit
      ext s hs
      rw [Measure.map_apply hfS_m hs, Measure.toSphere_apply' _ (hfS_m hs), Measure.toSphere_apply' _ hs,
        hrankW, finrank_euclideanSpace_fin]
      congr 1
      have hmpW := orthoComplementBasis_measurePreserving q hq_unit
      have hpre : bW.measurableEquiv ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
          Ioo (0 : ℝ) 1 • (Subtype.val '' (fS ⁻¹' s)) := by
        ext y; simp only [mem_preimage, Set.mem_smul, mem_image, mem_Ioo]
        constructor
        · rintro ⟨t, ht, _, ⟨⟨x, hxsph⟩, hxs, rfl⟩, htx⟩
          refine ⟨t, ht, bW.repr.symm x, ⟨⟨bW.repr.symm x, by rw [mem_sphere_zero_iff_norm, bW.repr.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp hxsph⟩,
            by show fS ⟨bW.repr.symm x, _⟩ ∈ s; simpa [fS] using hxs, rfl⟩, ?_⟩
          apply bW.repr.injective; rw [map_smul, bW.repr.apply_symm_apply]; exact htx
        · rintro ⟨t, ht, _, ⟨⟨z, hzsph⟩, hzs, rfl⟩, rfl⟩
          exact ⟨t, ht, bW.repr z, ⟨⟨bW.repr z, by rw [mem_sphere_zero_iff_norm, bW.repr.norm_map]; exact mem_sphere_zero_iff_norm.mp hzsph⟩, hzs, rfl⟩,
            by change t • bW.repr z = bW.repr (t • z); rw [map_smul]⟩
      rw [← hpre]
      have hEq : Ioo (0 : ℝ) 1 • (Subtype.val '' s) =
          Subtype.val '' (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) ⁻¹'
            (s ×ˢ Iio ⟨1, mem_Ioi.2 one_pos⟩)) := by
        ext x; simp only [Set.mem_smul, mem_image, mem_Ioo, mem_preimage, mem_prod, mem_Iio]
        constructor
        · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨⟨y, hy⟩, hys, rfl⟩, rfl⟩
          have hne : t • y ≠ 0 := fun h0 => by
            have := congrArg norm h0
            rw [norm_smul, Real.norm_of_nonneg ht0.le, mem_sphere_zero_iff_norm.mp hy, mul_one, norm_zero] at this
            linarith
          refine ⟨⟨t • y, hne⟩, ?_, rfl⟩
          have hsymm : (homeomorphUnitSphereProd _).symm (⟨y, hy⟩, ⟨t, ht0⟩) = ⟨t • y, hne⟩ := by ext; simp
          have happ := congrArg (homeomorphUnitSphereProd _) hsymm
          rw [Homeomorph.apply_symm_apply] at happ; rw [← happ]; exact ⟨hys, ht1⟩
        · rintro ⟨⟨x, hne⟩, ⟨hxs, hxl⟩, rfl⟩
          set p := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) ⟨x, hne⟩
          exact ⟨p.2.1, ⟨p.2.2, hxl⟩, p.1.1, ⟨p.1, hxs, rfl⟩,
            by simp [p, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
      exact hmpW.measure_preimage (by
        rw [hEq]
        exact ((MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
          ((Homeomorph.measurableEmbedding _).measurable (hs.prod measurableSet_Iio))).nullMeasurableSet)
    -- Helper: norm of `cos ρ • q + sin ρ • ξ.1` is `1` and inner products simplify!
    have hX_unit : ∀ ξ : Metric.sphere (0 : W) 1,
        Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) ∈
          unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := fun ξ => by
      have hξo : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), q⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
      have hξn : ‖(ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
      rw [unitSphere, mem_sphere_zero_iff_norm]
      have hsq : ‖Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hq_n, hξn, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right, real_inner_comm, hξo]
        simp [Real.cos_sq_add_sin_sq]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    have hX_q : ∀ ξ : Metric.sphere (0 : W) 1,
        ⟪Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), q⟫_ℝ = Real.cos ρ := fun ξ => by
      have hξo : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), q⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ξ.1.2
      simp [inner_add_left, real_inner_smul_left, hξo, real_inner_self_eq_norm_sq, hq_n]
    -- Split into three ranges of `ρ ∈ (0, π)`:
    by_cases hρ_le_r : ρ ≤ r
    · -- `ρ ≤ r`: EVERY `ξ ∈ S(W)` lies in `stdLune q e r`, so RHS = full `S(W)`!
      refine lintegral_mono fun ξ => ?_
      have hmemL : Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) ∈ stdLune q e r := by
        refine ⟨hX_unit ξ, ?_⟩
        rw [hX_q ξ]
        have hdot_e : ⟪Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), e⟫_ℝ =
            Real.sin ρ * ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), e⟫_ℝ := by
          simp [inner_add_left, real_inner_smul_left, hqe]
        rw [hdot_e, abs_mul, abs_of_pos hsin_ρ]
        have habs_le1 : |⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), e⟫_ℝ| ≤ 1 := by
          have hξn : ‖(ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
          have := abs_real_inner_le_norm (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) e
          rwa [hξn, show ‖e‖ = 1 by simpa [unitSphere] using he_unit, mul_one] at this
        have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], lt_of_le_of_lt hρ_le_r hr_lt⟩
        have htan_le : Real.tan ρ ≤ Real.tan r :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hρ.1], lt_of_le_of_lt hρ_le_r hr_lt⟩
            ⟨by linarith, hr_lt⟩ hρ_le_r
        rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_ρ] at htan_le
        nlinarith
      rw [indicator_of_mem hmemL]
      by_cases hP : (Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) ∈ P
      · rw [indicator_of_mem hP]
      · rw [indicator_of_notMem hP]; exact zero_le
    · push Not at hρ_le_r
      by_cases hρ_ge_pi2 : Real.pi / 2 ≤ ρ
      · -- `π/2 < ρ < π` (since `ρ ≠ π/2` a.e.): `cos ρ < 0`, so `P`-slice is literally EMPTY!
        have hρ_gt : Real.pi / 2 < ρ := lt_of_le_of_ne hρ_ge_pi2 hρ_ne.symm
        have hcos_neg : Real.cos ρ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hρ_gt (by linarith [hρ.2])
        have hzero : ∀ ξ : Metric.sphere (0 : W) 1,
            P.indicator (fun _ => (1 : ℝ≥0∞)) (Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
          intro ξ
          refine indicator_of_notMem (fun hm => ?_) _
          have hle : ∀ j, Real.sin ρ * ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), u j⟫_ℝ ≤ Real.tan r * Real.cos ρ := fun j => by
            have h1 := hm.2 j
            rw [hX_q ξ] at h1
            have h2 : ⟪Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), u j⟫_ℝ =
                Real.sin ρ * ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), u j⟫_ℝ := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
                real_inner_comm (u j) q, (hu_orth j).2, mul_zero, zero_add]
            rwa [h2] at h1
          have hneg_j : ∀ j, ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), u j⟫_ℝ < 0 := fun j => by
            have h1 : Real.sin ρ * ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), u j⟫_ℝ < 0 :=
              lt_of_le_of_lt (hle j) (mul_neg_of_pos_of_neg htan_r hcos_neg)
            exact neg_of_mul_neg_right h1 hsin_ρ.le
          have hsum0 : ∑ j, lam j * ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), u j⟫_ℝ = 0 := by
            have h1 : ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), ∑ j, lam j • u j⟫_ℝ = 0 := by
              rw [hbal, inner_zero_right]
            simpa [inner_sum, real_inner_smul_right] using h1
          have hs_ne : Nonempty (Fin s) := by
            by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hlam_sum
          obtain ⟨j0⟩ := hs_ne
          have hsum_neg : ∑ j, lam j * ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), u j⟫_ℝ < 0 :=
            Finset.sum_lt_sum (fun j _ => (mul_neg_of_pos_of_neg (hlam_pos j) (hneg_j j)).le)
              ⟨j0, Finset.mem_univ j0, mul_neg_of_pos_of_neg (hlam_pos j0) (hneg_j j0)⟩ |> fun h => by simpa using h
          linarith
        rw [lintegral_congr hzero, lintegral_zero]; exact zero_le
      · -- MAIN RANGE: `r < ρ < π/2`! Apply `balanced_cap_union_ge_two_caps` in `ℝ^d` (`n = d - 1 ≥ 1`)!
        push Not at hρ_ge_pi2
        have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ_ge_pi2⟩
        have htan_ρ : 0 < Real.tan ρ := Real.tan_pos_of_pos_of_lt_pi_div_two hρ.1 hρ_ge_pi2
        have htan_lt : Real.tan r < Real.tan ρ :=
          Real.strictMonoOn_tan ⟨by linarith, hr_lt⟩ ⟨by linarith [hρ.1], hρ_ge_pi2⟩ hρ_le_r
        let c0 : ℝ := Real.tan r / Real.tan ρ
        have hc0_pos : 0 < c0 := div_pos htan_r htan_ρ
        have hc0_lt1 : c0 < 1 := (div_lt_one htan_ρ).mpr htan_lt
        let α : ℝ := Real.arccos c0
        have hα0 : 0 < α := Real.arccos_pos.mpr hc0_lt1
        have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hc0_pos
        have hcos_α : Real.cos α = c0 := Real.cos_arccos (by linarith) hc0_lt1.le
        -- Map `u j` and `e` into `ℝ^d` via `bW.repr`, keeping `n := d - 1 ≥ 1` (`n + 1 = d`)!
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, by omega⟩
        have hn : 1 ≤ n := by omega
        let u' : Fin s → EuclideanSpace ℝ (Fin (n + 1)) := fun j =>
          bW.repr ⟨u j, (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (hu_orth j).2⟩
        let e' : EuclideanSpace ℝ (Fin (n + 1)) :=
          bW.repr ⟨e, (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (by rw [real_inner_comm]; exact hqe)⟩
        have hu'_unit : ∀ j, u' j ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := fun j => by
          rw [unitSphere, mem_sphere_zero_iff_norm, bW.repr.norm_map]
          exact mem_sphere_zero_iff_norm.mp (hu_orth j).1
        have he'_unit : e' ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := by
          rw [unitSphere, mem_sphere_zero_iff_norm, bW.repr.norm_map]
          exact mem_sphere_zero_iff_norm.mp he_unit
        have hbal' : ∑ j, lam j • u' j = 0 := by
          simp_rw [u', ← map_smul bW.repr]
          rw [← map_sum bW.repr]
          have h0 : (∑ j, lam j • (⟨u j, (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (hu_orth j).2⟩ : W)) = 0 := by
            apply Subtype.ext
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
            exact hbal
          rw [h0, map_zero]
        have hcap_ge := balanced_cap_union_ge_two_caps hn u' lam hu'_unit hlam_pos hlam_sum hbal' he'_unit hα0 hα_lt
        -- Express the LHS (`P`-slice) and RHS (`L`-slice) as `sphereMeasure n (S^n \ ...)` via `hfS_map`!
        let UP : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
          ⋃ j : Fin s, {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, u' j⟫_ℝ}
        let UL : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
          {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e'⟫_ℝ} ∪
          {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, -e'⟫_ℝ}
        have hUL_eq : sphereMeasure n UL =
            2 * sphereMeasure n {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e'⟫_ℝ} := by
          have hdisj : Disjoint {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e'⟫_ℝ}
              {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, -e'⟫_ℝ} := by
            rw [Set.disjoint_left]; intro x hx1 hx2
            have h1 := hx1.2; have h2 := hx2.2; rw [inner_neg_right] at h2; linarith [hcos_α]
          have hm1 : MeasurableSet {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e'⟫_ℝ} := by
            have hopen : IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | Real.cos α < ⟪x, e'⟫_ℝ} :=
              isOpen_lt continuous_const (continuous_id.inner continuous_const)
            exact Metric.isClosed_sphere.measurableSet.inter hopen.measurableSet
          have hm2 : MeasurableSet {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, -e'⟫_ℝ} := by
            have hopen : IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | Real.cos α < ⟪x, -e'⟫_ℝ} :=
              isOpen_lt continuous_const (continuous_id.inner continuous_const)
            exact Metric.isClosed_sphere.measurableSet.inter hopen.measurableSet
          have hsame : sphereMeasure n {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, -e'⟫_ℝ} =
              sphereMeasure n {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e'⟫_ℝ} := by
            rw [← lintegral_indicator_one hm2, ← lintegral_indicator_one hm1]
            change ∫⁻ X, {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, -e'⟫_ℝ}.indicator
                (fun _ => (1 : ℝ≥0∞)) X ∂sphereMeasure n =
              ∫⁻ X, {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e'⟫_ℝ}.indicator
                (fun _ => (1 : ℝ≥0∞)) X ∂sphereMeasure n
            rw [lintegral_sphereMeasure_polar hn e' he'_unit (measurable_const.indicator hm2),
              lintegral_sphereMeasure_polar hn e' he'_unit (measurable_const.indicator hm1)]
            refine lintegral_congr fun η => ?_
            have hmp : MeasurePreserving (fun t : ℝ => Real.pi - t) volume volume := by
              have h1 := (measurePreserving_add_left (volume : Measure ℝ) Real.pi).comp
                (Measure.measurePreserving_neg (volume : Measure ℝ))
              convert h1 using 1; ext t; simp [sub_eq_add_neg]
            have hemb : MeasurableEmbedding (fun t : ℝ => Real.pi - t) := (Homeomorph.subLeft Real.pi).measurableEmbedding
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
              ← hmp.lintegral_comp_emb hemb]
            refine lintegral_congr fun t => ?_
            by_cases ht : t ∈ Ioo (0 : ℝ) Real.pi
            · have ht' : Real.pi - t ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [ht.2], by linarith [ht.1]⟩
              rw [indicator_of_mem ht', indicator_of_mem ht, Real.sin_pi_sub, Real.cos_pi_sub]
              congr 1
              have hηo : ⟪(η.1 : EuclideanSpace ℝ (Fin (n + 1))), e'⟫_ℝ = 0 :=
                (Submodule.mem_orthogonal_singleton_iff_inner_left).mp η.1.2
              have he'n : ‖e'‖ = 1 := by simpa [unitSphere] using he'_unit
              have hηn : ‖(η.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp η.2
              have hu1 : (-Real.cos t) • e' + Real.sin t • (η.1 : EuclideanSpace ℝ (Fin (n + 1))) ∈
                  unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := by
                rw [unitSphere, mem_sphere_zero_iff_norm]
                have hsq : ‖(-Real.cos t) • e' + Real.sin t • (η.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
                  rw [norm_add_sq_real, norm_smul, norm_smul, he'n, hηn, mul_one, mul_one,
                    real_inner_smul_left, real_inner_smul_right, real_inner_comm, hηo]
                  simp [Real.cos_sq_add_sin_sq]
                rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
              have hu2 : Real.cos t • e' + Real.sin t • (η.1 : EuclideanSpace ℝ (Fin (n + 1))) ∈
                  unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := by
                rw [unitSphere, mem_sphere_zero_iff_norm]
                have hsq : ‖Real.cos t • e' + Real.sin t • (η.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
                  rw [norm_add_sq_real, norm_smul, norm_smul, he'n, hηn, mul_one, mul_one,
                    real_inner_smul_left, real_inner_smul_right, real_inner_comm, hηo]
                  simp [Real.cos_sq_add_sin_sq]
                rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
              have hd1 : ⟪(-Real.cos t) • e' + Real.sin t • (η.1 : EuclideanSpace ℝ (Fin (n + 1))), -e'⟫_ℝ = Real.cos t := by
                simp [inner_add_left, inner_neg_right, real_inner_smul_left, hηo, he'n]
              have hd2 : ⟪Real.cos t • e' + Real.sin t • (η.1 : EuclideanSpace ℝ (Fin (n + 1))), e'⟫_ℝ = Real.cos t := by
                simp [inner_add_left, real_inner_smul_left, hηo, he'n]
              by_cases hc : Real.cos α < Real.cos t
              · rw [indicator_of_mem (s := {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, -e'⟫_ℝ})
                    ⟨hu1, by rw [hd1]; exact hc⟩,
                  indicator_of_mem (s := {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e'⟫_ℝ})
                    ⟨hu2, by rw [hd2]; exact hc⟩]
              · rw [indicator_of_notMem (s := {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, -e'⟫_ℝ})
                    (fun hm => hc (by rw [← hd1]; exact hm.2)),
                  indicator_of_notMem (s := {x ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) | Real.cos α < ⟪x, e'⟫_ℝ})
                    (fun hm => hc (by rw [← hd2]; exact hm.2))]
            · have ht' : Real.pi - t ∉ Ioo (0 : ℝ) Real.pi := fun hm => ht ⟨by linarith [hm.2], by linarith [hm.1]⟩
              rw [indicator_of_notMem ht', indicator_of_notMem ht]
          rw [measure_union hdisj hm2, hsame, two_mul]
        have hUL_le_UP : sphereMeasure n UL ≤ sphereMeasure n UP := by rw [hUL_eq]; exact hcap_ge
        -- Convert both `(subspaceVolume W).toSphere` integrals to `sphereMeasure n (S^n \ UP)` and `sphereMeasure n (S^n \ UL)`!
        have hUP_meas : MeasurableSet UP := MeasurableSet.iUnion fun j => by
          have hopen : IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | Real.cos α < ⟪x, u' j⟫_ℝ} :=
            isOpen_lt continuous_const (continuous_id.inner continuous_const)
          exact Metric.isClosed_sphere.measurableSet.inter hopen.measurableSet
        have hUL_meas : MeasurableSet UL := by
          have hopen1 : IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | Real.cos α < ⟪x, e'⟫_ℝ} :=
            isOpen_lt continuous_const (continuous_id.inner continuous_const)
          have hopen2 : IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | Real.cos α < ⟪x, -e'⟫_ℝ} :=
            isOpen_lt continuous_const (continuous_id.inner continuous_const)
          exact (Metric.isClosed_sphere.measurableSet.inter hopen1.measurableSet).union
            (Metric.isClosed_sphere.measurableSet.inter hopen2.measurableSet)
        have hLHS_id : (∫⁻ ξ : Metric.sphere (0 : W) 1,
            P.indicator (fun _ => (1 : ℝ≥0∞)) (Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1 + 1))))
            ∂(subspaceVolume W).toSphere) =
            sphereMeasure n (unitSphere (EuclideanSpace ℝ (Fin (n + 1))) \ UP) := by
          have hm : MeasurableSet (unitSphere (EuclideanSpace ℝ (Fin (n + 1))) \ UP) :=
            Metric.isClosed_sphere.measurableSet.diff hUP_meas
          have hmS : MeasurableSet (Subtype.val ⁻¹' (unitSphere (EuclideanSpace ℝ (Fin (n + 1))) \ UP) :
              Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
            (measurableEmbedding_unitSphere_val n).measurable hm
          unfold sphereMeasure
          rw [Measure.map_apply (measurableEmbedding_unitSphere_val n).measurable hm, ← hfS_map,
            Measure.map_apply hfS_m hmS, ← lintegral_indicator_one (hfS_m hmS)]
          change _ = ∫⁻ ξ, (fS ⁻¹' (Subtype.val ⁻¹' (unitSphere (EuclideanSpace ℝ (Fin (n + 1))) \ UP))).indicator
            (fun _ => (1 : ℝ≥0∞)) ξ ∂(subspaceVolume W).toSphere
          refine lintegral_congr fun ξ => ?_
          have hiff : Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1 + 1))) ∈ P ↔
              ξ ∈ fS ⁻¹' (Subtype.val ⁻¹' (unitSphere (EuclideanSpace ℝ (Fin (n + 1))) \ UP)) := by
            simp only [mem_preimage, Set.mem_sdiff, UP, mem_iUnion, mem_ofPred_eq, not_exists, not_and, not_lt,
              hX_unit ξ, hX_q ξ, true_and, P, fS]
            have hfS_u : bW.repr ξ.1 ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := by
              rw [unitSphere, mem_sphere_zero_iff_norm, bW.repr.norm_map]; exact mem_sphere_zero_iff_norm.mp ξ.2
            simp only [hfS_u, true_and, forall_true_left]
            refine forall_congr' fun j => ?_
            have hdot_j : ⟪Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1 + 1))), u j⟫_ℝ =
                Real.sin ρ * ⟪bW.repr ξ.1, u' j⟫_ℝ := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (u j) q,
                (hu_orth j).2, mul_zero, zero_add]
              congr 1
              exact (bW.repr.inner_map_map ξ.1 ⟨u j, (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (hu_orth j).2⟩).symm
            rw [hdot_j, hcos_α]
            have htan_eq : Real.tan ρ = Real.sin ρ / Real.cos ρ := Real.tan_eq_sin_div_cos ρ
            dsimp only [c0]
            rw [le_div_iff₀ htan_ρ, htan_eq, mul_div_assoc', div_le_iff₀ hcos_ρ, mul_comm (⟪bW.repr ξ.1, u' j⟫_ℝ)]
          by_cases hm' : Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1 + 1))) ∈ P
          · rw [indicator_of_mem hm', indicator_of_mem (hiff.mp hm')]
          · rw [indicator_of_notMem hm', indicator_of_notMem (fun h => hm' (hiff.mpr h))]
        have hRHS_id : (∫⁻ ξ : Metric.sphere (0 : W) 1,
            (stdLune q e r).indicator (fun _ => (1 : ℝ≥0∞))
              (Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1 + 1))))
            ∂(subspaceVolume W).toSphere) =
            sphereMeasure n (unitSphere (EuclideanSpace ℝ (Fin (n + 1))) \ UL) := by
          have hm : MeasurableSet (unitSphere (EuclideanSpace ℝ (Fin (n + 1))) \ UL) :=
            Metric.isClosed_sphere.measurableSet.diff hUL_meas
          have hmS : MeasurableSet (Subtype.val ⁻¹' (unitSphere (EuclideanSpace ℝ (Fin (n + 1))) \ UL) :
              Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
            (measurableEmbedding_unitSphere_val n).measurable hm
          unfold sphereMeasure
          rw [Measure.map_apply (measurableEmbedding_unitSphere_val n).measurable hm, ← hfS_map,
            Measure.map_apply hfS_m hmS, ← lintegral_indicator_one (hfS_m hmS)]
          change _ = ∫⁻ ξ, (fS ⁻¹' (Subtype.val ⁻¹' (unitSphere (EuclideanSpace ℝ (Fin (n + 1))) \ UL))).indicator
            (fun _ => (1 : ℝ≥0∞)) ξ ∂(subspaceVolume W).toSphere
          refine lintegral_congr fun ξ => ?_
          have hiff : Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1 + 1))) ∈ stdLune q e r ↔
              ξ ∈ fS ⁻¹' (Subtype.val ⁻¹' (unitSphere (EuclideanSpace ℝ (Fin (n + 1))) \ UL)) := by
            simp only [mem_preimage, Set.mem_sdiff, UL, mem_union, mem_ofPred_eq, not_or, not_and, not_lt,
              hX_unit ξ, hX_q ξ, true_and, stdLune, fS]
            have hfS_u : bW.repr ξ.1 ∈ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := by
              rw [unitSphere, mem_sphere_zero_iff_norm, bW.repr.norm_map]; exact mem_sphere_zero_iff_norm.mp ξ.2
            simp only [hfS_u, true_and, forall_true_left, inner_neg_right]
            have hdot_e : ⟪Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1 + 1))), e⟫_ℝ =
                Real.sin ρ * ⟪bW.repr ξ.1, e'⟫_ℝ := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hqe, mul_zero, zero_add]
              congr 1
              exact (bW.repr.inner_map_map ξ.1 ⟨e, (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (by rw [real_inner_comm]; exact hqe)⟩).symm
            rw [hdot_e, abs_mul, abs_of_pos hsin_ρ, hcos_α, ← le_div_iff₀' hsin_ρ, abs_le]
            have hc0_eq : Real.tan r * Real.cos ρ / Real.sin ρ = c0 := by
              simp only [c0, Real.tan_eq_sin_div_cos]
              field_simp [hsin_ρ.ne', hcos_ρ.ne']
            rw [hc0_eq]
            constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          by_cases hm' : Real.cos ρ • q + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (n + 1 + 1))) ∈ stdLune q e r
          · rw [indicator_of_mem hm', indicator_of_mem (hiff.mp hm')]
          · rw [indicator_of_notMem hm', indicator_of_notMem (fun h => hm' (hiff.mpr h))]
        rw [hLHS_id, hRHS_id]
        have hUP_sub : UP ⊆ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := iUnion_subset fun _ _ h => h.1
        have hUL_sub : UL ⊆ unitSphere (EuclideanSpace ℝ (Fin (n + 1))) := union_subset (fun _ h => h.1) (fun _ h => h.1)
        rw [measure_diff hUP_sub hUP_meas.nullMeasurableSet (measure_ne_top _ _),
          measure_diff hUL_sub hUL_meas.nullMeasurableSet (measure_ne_top _ _)]
        exact tsub_le_tsub_left hUL_le_UP _
  -- Step 4: Conclude via `sphereMeasure_stdLune_eq`!
  have hle_real : (sphereMeasure d).real K ≤ (sphereMeasure d).real (stdLune q e r) :=
    ENNReal.toReal_mono (measure_ne_top _ _) hK_le_L
  simp only [Measure.real] at hle_real ⊢
  rw [sphereMeasure_stdLune_eq (by omega) hq_unit he_unit hqe hr_pos hr_lt,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle_real
  have hEq : r / Real.pi * (sphereMeasure d (unitSphere (EuclideanSpace ℝ (Fin (d + 1))))).toReal =
      (sphereMeasure d (unitSphere (EuclideanSpace ℝ (Fin (d + 1))))).toReal / Real.pi * r := by ring
  linarith

end BezdekCap
