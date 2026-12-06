/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.S3SliceCoarea2
public import BezdekCap.Proofs.BasicGeo
public import BezdekCap.Proofs.KKT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory Filter BigOperators
open scoped InnerProductSpace ENNReal Topology

/-! ### Helper 1: Monotonicity of `MFunc` and finite subadditivity -/

lemma MFunc_mono {o : EuclideanSpace ℝ (Fin 4)} {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin 4))} (hsub : K₁ ⊆ K₂) :
    MFunc o a K₁ ≤ MFunc o a K₂ := by
  unfold MFunc
  have hcot : 0 ≤ Real.cot a := cot_nonneg_of_Ioc ha0 ha
  have hv : (sphereMeasure 3).real K₁ ≤ (sphereMeasure 3).real K₂ := measureReal_mono hsub
  have ha_rim : (rimMeasure 3 o a).real (K₁ ∩ sphericalCapRim o a) ≤
      (rimMeasure 3 o a).real (K₂ ∩ sphericalCapRim o a) :=
    measureReal_mono (inter_subset_inter_left _ hsub)
  exact add_le_add (div_le_div_of_nonneg_right hv (by positivity))
    (mul_le_mul_of_nonneg_left ha_rim (div_nonneg hcot (by positivity)))

lemma MFunc_finite_subadditive {o : EuclideanSpace ℝ (Fin 4)} {a : ℝ}
    (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin 4))) :
    MFunc o a (⋃ i, K i) ≤ ∑ i, MFunc o a (K i) := by
  unfold MFunc
  have hcot : 0 ≤ Real.cot a := cot_nonneg_of_Ioc ha0 ha
  have hv : (sphereMeasure 3).real (⋃ i, K i) ≤ ∑ i, (sphereMeasure 3).real (K i) := by
    have h1 : (⋃ i : Fin m, K i) = ⋃ i ∈ (Finset.univ : Finset (Fin m)), K i := by simp
    rw [h1]
    exact measureReal_biUnion_finset_le _ _
  have harim : (rimMeasure 3 o a).real ((⋃ i, K i) ∩ sphericalCapRim o a) ≤
      ∑ i, (rimMeasure 3 o a).real (K i ∩ sphericalCapRim o a) := by
    have h1 : (⋃ i : Fin m, K i) ∩ sphericalCapRim o a =
        ⋃ i ∈ (Finset.univ : Finset (Fin m)), (K i ∩ sphericalCapRim o a) := by
      ext x; simp
    rw [h1]
    exact measureReal_biUnion_finset_le _ _
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  exact add_le_add (div_le_div_of_nonneg_right hv (by positivity))
    (mul_le_mul_of_nonneg_left harim (div_nonneg hcot (by positivity)))

/-! ### Helper 2: `0 < MFunc o a K → 0 < (sphereMeasure 3).real K` -/

lemma closedConvexCone_add_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC : IsClosedConvexCone C) {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    x + y ∈ C := by
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ C :=
    hC.2.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have h2 := hC.2.2 _ hmid 2 (by norm_num)
  rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at h2

lemma closedConvexCone_sum_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC : IsClosedConvexCone C) {n : ℕ} (hn : 0 < n)
    {x : Fin n → H} (hx : ∀ i, x i ∈ C) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∑ i, c i • x i ∈ C := by
  have h0 : (0 : H) ∈ C := by
    have := hC.2.2 (x ⟨0, hn⟩) (hx ⟨0, hn⟩) 0 le_rfl
    simpa using this
  have hgen : ∀ s : Finset (Fin n), ∑ i ∈ s, c i • x i ∈ C := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact closedConvexCone_add_mem hC (hC.2.2 (x a) (hx a) (c a) (hc a)) ih
  exact hgen Finset.univ

/-- If a closed spherically convex `K ⊆ B(o, a)` (`0 < a ≤ π/2`) has `M(K) > 0`,
    then `Vol(K) > 0`. -/
lemma vol_pos_of_MFunc_pos
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {K : Set (EuclideanSpace ℝ (Fin 4))} (hK : IsClosedSphericallyConvex K)
    (hMpos : 0 < MFunc o a K) :
    0 < (sphereMeasure 3).real K := by
  by_contra hvol0
  push Not at hvol0
  have hv0 : (sphereMeasure 3).real K = 0 := le_antisymm hvol0 measureReal_nonneg
  rcases eq_or_lt_of_le ha with rfl | ha_lt
  · unfold MFunc at hMpos
    rw [hv0, cot_pi_div_two_eq_zero] at hMpos
    simp at hMpos
  · -- `0 < a < π/2`, `Vol(K) = 0`, so `Area(K ∩ ∂B(o, a)) > 0`!
    have hcot_pos : 0 < Real.cot a := by
      rw [Real.cot_eq_cos_div_sin]
      exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, ha_lt⟩)
        (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith))
    have hrim_pos : 0 < (rimMeasure 3 o a).real (K ∩ sphericalCapRim o a) := by
      unfold MFunc at hMpos
      rw [hv0] at hMpos
      by_contra hle; push Not at hle
      have h0 : (rimMeasure 3 o a).real (K ∩ sphericalCapRim o a) = 0 :=
        le_antisymm hle measureReal_nonneg
      rw [h0] at hMpos
      simp at hMpos
    -- Any proper subspace `S ≠ ⊤` lies in a hyperplane `w^⊥`, hence has `rimMeasure = 0`,
    -- so `K ∩ sphericalCapRim o a` cannot be contained in `S`!
    have hexists_not_mem : ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin 4)), S ≠ ⊤ →
        ∃ x ∈ K ∩ sphericalCapRim o a, x ∉ S := by
      intro S hSne
      have hfr_lt : Module.finrank ℝ S < 4 := by
        have hle := Submodule.finrank_le S
        rw [finrank_euclideanSpace_fin] at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso
          exact hSne (Submodule.eq_top_of_finrank_eq (by rw [heq, finrank_euclideanSpace_fin]))
        · exact hlt
      have horth_pos : 0 < Module.finrank ℝ Sᗮ := by
        have hsum := Submodule.finrank_add_finrank_orthogonal S
        rw [finrank_euclideanSpace_fin] at hsum
        omega
      have hne_bot : Sᗮ ≠ ⊥ := by
        intro hb; rw [hb, finrank_bot] at horth_pos; omega
      obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      let w : EuclideanSpace ℝ (Fin 4) := (‖u‖)⁻¹ • u
      have hw_unit : w ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) := by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
      have hS_sub : (S : Set (EuclideanSpace ℝ (Fin 4))) ⊆ {X | ⟪X, w⟫_ℝ = 0} := by
        intro y hy
        simp only [mem_ofPred_eq, w, real_inner_smul_right]
        rw [(Submodule.mem_orthogonal S u).mp huS y hy, mul_zero]
      have hS_zero : rimMeasure 3 o a (S : Set (EuclideanSpace ℝ (Fin 4))) = 0 :=
        measure_mono_null hS_sub (rimMeasure_hyperplane_eq_zero ho hw_unit ha0 ha_lt)
      by_contra hnot; push Not at hnot
      have hle0 : rimMeasure 3 o a (K ∩ sphericalCapRim o a) = 0 :=
        measure_mono_null hnot hS_zero
      rw [Measure.real, hle0] at hrim_pos
      simp at hrim_pos
    -- Pick 4 linearly independent points `x₀, x₁, x₂, x₃ ∈ K ∩ sphericalCapRim o a`!
    have hbot_ne : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) ≠ ⊤ := by
      intro h
      have := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) => Module.finrank ℝ S) h
      rw [finrank_bot, finrank_top, finrank_euclideanSpace_fin] at this; omega
    obtain ⟨x₀, hx₀, hx₀_n⟩ := hexists_not_mem ⊥ hbot_ne
    have hsp1_ne : Submodule.span ℝ ({x₀} : Set (EuclideanSpace ℝ (Fin 4))) ≠ ⊤ := by
      intro h; have hle := finrank_span_le_card (R := ℝ) ({x₀} : Set (EuclideanSpace ℝ (Fin 4)))
      rw [h, finrank_top, finrank_euclideanSpace_fin] at hle; simp at hle
    obtain ⟨x₁, hx₁, hx₁_n⟩ := hexists_not_mem _ hsp1_ne
    have hsp2_ne : Submodule.span ℝ ({x₀, x₁} : Set (EuclideanSpace ℝ (Fin 4))) ≠ ⊤ := by
      intro h; have hle := finrank_span_le_card (R := ℝ) ({x₀, x₁} : Set (EuclideanSpace ℝ (Fin 4)))
      rw [h, finrank_top, finrank_euclideanSpace_fin] at hle
      have hcard : ({x₀, x₁} : Set (EuclideanSpace ℝ (Fin 4))).toFinset.card ≤ 2 := by
        simpa using Finset.card_le_two (a := x₀) (b := x₁)
      omega
    obtain ⟨x₂, hx₂, hx₂_n⟩ := hexists_not_mem _ hsp2_ne
    have hsp3_ne : Submodule.span ℝ ({x₀, x₁, x₂} : Set (EuclideanSpace ℝ (Fin 4))) ≠ ⊤ := by
      intro h; have hle := finrank_span_le_card (R := ℝ) ({x₀, x₁, x₂} : Set (EuclideanSpace ℝ (Fin 4)))
      rw [h, finrank_top, finrank_euclideanSpace_fin] at hle
      have hcard : ({x₀, x₁, x₂} : Set (EuclideanSpace ℝ (Fin 4))).toFinset.card ≤ 3 := by
        have hsub : ({x₀, x₁, x₂} : Set (EuclideanSpace ℝ (Fin 4))).toFinset ⊆ {x₀, x₁, x₂} := by
          intro y hy; simp at hy ⊢; exact hy
        exact (Finset.card_le_card hsub).trans (by
          calc ({x₀, x₁, x₂} : Finset _).card ≤ ({x₁, x₂} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({x₂} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ = 3 := by simp)
      omega
    obtain ⟨x₃, hx₃, hx₃_n⟩ := hexists_not_mem _ hsp3_ne
    let xs : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![x₀, x₁, x₂, x₃]
    have hxs_mem : ∀ i, xs i ∈ K := fun i => by
      fin_cases i
      · exact hx₀.1
      · exact hx₁.1
      · exact hx₂.1
      · exact hx₃.1
    -- Define linear map `T c = ∑ i, c i • xs i` and prove it is bijective!
    let T : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      { toFun := fun c => ∑ i : Fin 4, c i • xs i
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, xs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hc
      have hc3 : c 3 = 0 := by
        by_contra h3
        have : x₃ = (-(c 0 / c 3)) • x₀ + (-(c 1 / c 3)) • x₁ + (-(c 2 / c 3)) • x₂ := by
          have h1 : c 3 • x₃ = -(c 0 • x₀ + c 1 • x₁ + c 2 • x₂) := by
            rw [eq_neg_iff_add_eq_zero]; rw [add_comm]; exact hc
          have h2 := congrArg (fun v => (c 3)⁻¹ • v) h1
          simp only [smul_smul, inv_mul_cancel₀ h3, one_smul, smul_neg, smul_add, neg_add] at h2
          simpa [div_eq_inv_mul, mul_comm, neg_smul] using h2
        apply hx₃_n
        rw [this]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      rw [hc3, zero_smul, add_zero] at hc
      have hc2 : c 2 = 0 := by
        by_contra h2
        have : x₂ = (-(c 0 / c 2)) • x₀ + (-(c 1 / c 2)) • x₁ := by
          have h1 : c 2 • x₂ = -(c 0 • x₀ + c 1 • x₁) := by
            rw [eq_neg_iff_add_eq_zero]; rw [add_comm]; exact hc
          have h2' := congrArg (fun v => (c 2)⁻¹ • v) h1
          simp only [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_neg, smul_add, neg_add] at h2'
          simpa [div_eq_inv_mul, mul_comm, neg_smul] using h2'
        apply hx₂_n
        rw [this]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      rw [hc2, zero_smul, add_zero] at hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        have : x₁ = (-(c 0 / c 1)) • x₀ := by
          have h1' : c 1 • x₁ = -(c 0 • x₀) := by
            rw [eq_neg_iff_add_eq_zero]; rw [add_comm]; exact hc
          have h2' := congrArg (fun v => (c 1)⁻¹ • v) h1'
          simp only [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg] at h2'
          simpa [div_eq_inv_mul, mul_comm, neg_smul] using h2'
        apply hx₁_n
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      rw [hc1, zero_smul, add_zero] at hc
      have hc0 : c 0 = 0 := by
        rcases smul_eq_zero.mp hc with h0 | hx0
        · exact h0
        · exact False.elim (hx₀_n (by rw [hx0]; exact Submodule.zero_mem ⊥))
      funext i; fin_cases i <;> assumption
    have hT_bij : Function.Bijective T := by
      refine ⟨hT_inj, ?_⟩
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_pi, finrank_euclideanSpace_fin]; simp)).mp hT_inj
    let eC : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (LinearEquiv.ofBijective T hT_bij).toContinuousLinearEquiv
    -- Extract the closed convex cone `C` of `K`!
    rcases hK with ⟨C, w₀, hC, hw₀, hCw₀, rfl⟩
    let p : EuclideanSpace ℝ (Fin 4) := eC (fun _ => 1)
    have hp_ne : p ≠ 0 := by
      intro h0
      have h1 : (fun _ : Fin 4 => (1 : ℝ)) = 0 := eC.injective (by rw [map_zero]; exact h0)
      have := congrFun h1 0
      norm_num at this
    let pHat : EuclideanSpace ℝ (Fin 4) := (‖p‖)⁻¹ • p
    have hpHat_unit : pHat ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) := by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp_ne)]
    have hpHat_pos : ∀ i : Fin 4, 0 < eC.symm pHat i := by
      intro i
      have h1 : eC.symm pHat = (‖p‖)⁻¹ • (fun _ : Fin 4 => (1 : ℝ)) := by
        simp only [pHat, map_smul, p, ContinuousLinearEquiv.symm_apply_apply]
      rw [h1, Pi.smul_apply, smul_eq_mul, mul_one]
      exact inv_pos.mpr (norm_pos_iff.mpr hp_ne)
    let U : Set (EuclideanSpace ℝ (Fin 4)) := {y | ∀ i : Fin 4, 0 < eC.symm y i}
    have hU_open : IsOpen U := by
      have hEq : U = ⋂ i : Fin 4, {y | 0 < eC.symm y i} := by ext y; simp [U]
      rw [hEq]
      refine isOpen_iInter_of_finite fun i => ?_
      exact isOpen_lt continuous_const ((continuous_apply i).comp eC.symm.continuous)
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open pHat hpHat_pos
    let r : ℝ := min (Real.pi / 4) (δ / 2)
    have hr_pos : 0 < r := lt_min (by positivity) (half_pos hδ_pos)
    have hr_le_pi4 : r ≤ Real.pi / 4 := min_le_left _ _
    have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    have hcap_sub : sphericalCap pHat r ⊆ C ∩ unitSphere (EuclideanSpace ℝ (Fin 4)) := by
      intro y hy
      refine ⟨?_, hy.1⟩
      have hy_dist : y ∈ Metric.ball pHat δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hy_n : ‖y‖ = 1 := by simpa [unitSphere] using hy.1
        have hp_n : ‖pHat‖ = 1 := by simpa [unitSphere] using hpHat_unit
        have hsq : ‖y - pHat‖ ^ 2 ≤ r ^ 2 := by
          have h1 : ‖y - pHat‖ ^ 2 = 2 - 2 * ⟪y, pHat⟫_ℝ := by
            rw [norm_sub_sq_real, hy_n, hp_n]; ring
          have h2 : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
            have := Real.cos_two_mul (r / 2)
            rw [show 2 * (r / 2) = r by ring] at this
            linarith [Real.sin_sq_add_cos_sq (r / 2)]
          have h3 : Real.sin (r / 2) ^ 2 ≤ (r / 2) ^ 2 := by
            have h4 : |Real.sin (r / 2)| ≤ r / 2 :=
              le_trans Real.abs_sin_le_abs (by rw [abs_of_pos (half_pos hr_pos)])
            nlinarith [sq_abs (Real.sin (r / 2)), abs_nonneg (Real.sin (r / 2))]
          linarith [hy.2]
        nlinarith [norm_nonneg (y - pHat)]
      have hy_U : ∀ i : Fin 4, 0 < eC.symm y i := hball_sub hy_dist
      have hy_eq : y = ∑ i : Fin 4, (eC.symm y i) • xs i := (eC.apply_symm_apply y).symm
      rw [hy_eq]
      exact closedConvexCone_sum_mem hC (by omega) (fun i => (hxs_mem i).1) (fun i => (hy_U i).le)
    have hcap_vol : 0 < (sphereMeasure 3).real (sphericalCap pHat r) := by
      rw [vol_s3_cap_proved hr_pos (by linarith [hr_le_pi4, Real.pi_pos]) hpHat_unit]
      have hsin_lt : Real.sin (2 * r) < 2 * r := Real.sin_lt (by linarith)
      have h2r : Real.sin (2 * r) = 2 * Real.sin r * Real.cos r := Real.sin_two_mul r
      have hpos : 0 < r - Real.sin r * Real.cos r := by linarith
      positivity
    have hle := measureReal_mono (μ := sphereMeasure 3) hcap_sub
    linarith

/-! ### Helper 3: Angular rearrangement inequality on `[0, π]` -/

/-- If `μ` is a finite measure on `ℝ` supported on `[0, π]` with `μ {0} = μ {π} = 0`,
    open-interval density `≤ 1/2` on `(-π, π)`, `μ.real (Icc 0 π) ≥ m > 0`, and
    `∫ θ in Icc 0 π, sin (θ - α) ∂μ = 0` for `α ∈ [0, π/2)`, then `m ≤ α`! -/
lemma angular_rearrangement_le
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hIoo : ∀ θ₁ θ₂ : ℝ, -Real.pi < θ₁ → θ₁ < θ₂ → θ₂ < Real.pi →
      μ (Ioo θ₁ θ₂) ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume (Ioo θ₁ θ₂))
    (hμ0 : μ {0} = 0) (hμπ : μ {Real.pi} = 0)
    {m α : ℝ} (hm_pos : 0 < m) (hα0 : 0 ≤ α) (hα : α < Real.pi / 2)
    (hmass : m ≤ μ.real (Icc 0 Real.pi))
    (hzero : ∫ θ in Icc 0 Real.pi, Real.sin (θ - α) ∂μ = 0) :
    m ≤ α := by
  -- Helper: any interior singleton `t ∈ (-π, π)` has `μ {t} = 0`.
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
      have : δ ≤ (t - (-Real.pi)) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
      linarith [ht.1]
    have ht2 : t + δ < Real.pi := by
      have : δ ≤ (Real.pi - t) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
      linarith [ht.2]
    calc
      μ {t} ≤ μ (Ioo (t - δ) (t + δ)) := measure_mono (singleton_subset_iff.mpr ⟨by linarith, by linarith⟩)
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume (Ioo (t - δ) (t + δ)) := hIoo (t - δ) (t + δ) ht1 (by linarith) ht2
      _ = ENNReal.ofReal δ := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        have : δ ≤ (ε : ℝ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        linarith [NNReal.coe_nonneg ε]
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · -- `α = 0` is impossible because `sin θ > 0` on `Ioo 0 π` and `μ (Ioo 0 π) > 0`!
    exfalso
    simp only [sub_zero] at hzero
    have hae_set : Ioo (0 : ℝ) Real.pi =ᵐ[μ] Icc (0 : ℝ) Real.pi := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · rw [Set.sdiff_eq_empty.mpr Ioo_subset_Icc_self, measure_empty]
      · have hsub : Icc (0 : ℝ) Real.pi \ Ioo (0 : ℝ) Real.pi ⊆ ({0} : Set ℝ) ∪ {Real.pi} := by
          intro x ⟨hx, hnot⟩
          by_cases h0 : x = 0
          · exact Or.inl h0
          · right
            by_contra hpi
            exact hnot ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 hpi⟩
        exact measure_mono_null hsub (measure_union_null hμ0 hμπ)
    have hzero_oo : ∫ θ in Ioo (0 : ℝ) Real.pi, Real.sin θ ∂μ = 0 := by
      rwa [setIntegral_congr_set hae_set]
    have hint_sin : IntegrableOn Real.sin (Ioo (0 : ℝ) Real.pi) μ :=
      Integrable.mono' (integrableOn_const (C := 1) (by simp))
        Real.continuous_sin.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one θ)
    have hae_zero : Real.sin =ᵐ[μ.restrict (Ioo (0 : ℝ) Real.pi)] 0 := by
      exact (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ =>
          (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
        hint_sin).mp hzero_oo
    have hμ_oo_zero : μ (Ioo (0 : ℝ) Real.pi) = 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae_zero
      rw [ae_iff] at hae_zero
      have hsub : Ioo (0 : ℝ) Real.pi ⊆ {a | ¬(a ∈ Ioo 0 Real.pi → Real.sin a = (0 : ℝ → ℝ) a)} := by
        intro θ hθ h
        exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' (h hθ)
      exact measure_mono_null hsub hae_zero
    have hμ_cc_zero : μ (Icc (0 : ℝ) Real.pi) = 0 := by
      rw [← measure_congr hae_set, hμ_oo_zero]
    rw [Measure.real, hμ_cc_zero] at hmass
    simp at hmass
    linarith
  · -- `0 < α < π/2`: apply `integral_continuous_le_half_of_Ioo_bound` to `g θ = sin α - sin (θ - α)` on `[0, 2α]`!
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
    let g : ℝ → ℝ := fun θ => Real.sin α - Real.sin (θ - α)
    have hg_cont : Continuous g := continuous_const.sub (Real.continuous_sin.comp (continuous_id.sub continuous_const))
    have hg_int : ∀ S, IntegrableOn g S μ := fun S =>
      Integrable.mono' (integrableOn_const (C := 2) (by simp))
        hg_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs]
          have h1 := Real.abs_sin_le_one α
          have h2 := Real.abs_sin_le_one (θ - α)
          have h3 := abs_sub (Real.sin α) (Real.sin (θ - α))
          linarith)
    -- On `[0, 2α]`, `0 ≤ g θ`!
    have hg_nn : ∀ θ ∈ Icc (0 : ℝ) (2 * α), 0 ≤ g θ := by
      intro θ hθ
      simp only [g, sub_nonneg]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        ⟨by linarith, hα.le⟩
        (by linarith [hθ.2])
    -- On `[2α, π]`, `g θ ≤ 0`!
    have hg_np : ∀ θ ∈ Ioc (2 * α) Real.pi, g θ ≤ 0 := by
      intro θ hθ
      simp only [g, sub_nonpos]
      by_cases hmid : θ - α ≤ Real.pi / 2
      · exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith, hα.le⟩ ⟨by linarith [hθ.1], hmid⟩ (by linarith [hθ.1])
      · push Not at hmid
        rw [← Real.sin_pi_sub (θ - α)]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith, hα.le⟩ ⟨by linarith [hθ.2], by linarith⟩ (by linarith [hθ.2])
    -- Step 1: `∫ θ in Icc 0 π, g θ ∂μ = μ.real (Icc 0 π) * sin α`!
    have hLHS : ∫ θ in Icc (0 : ℝ) Real.pi, g θ ∂μ = μ.real (Icc (0 : ℝ) Real.pi) * Real.sin α := by
      have hint_sin : IntegrableOn (fun θ => Real.sin (θ - α)) (Icc (0 : ℝ) Real.pi) μ :=
        Integrable.mono' (integrableOn_const (C := 1) (by simp))
          (Real.continuous_sin.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
      change ∫ θ in Icc (0 : ℝ) Real.pi, (Real.sin α - Real.sin (θ - α)) ∂μ = _
      rw [integral_sub (integrableOn_const (by simp)) hint_sin, hzero, sub_zero,
        setIntegral_const, smul_eq_mul]
    -- Step 2: `∫ θ in Icc 0 π, g θ ∂μ ≤ ∫ θ in Icc 0 (2α), g θ ∂μ`!
    have hsplit : ∫ θ in Icc (0 : ℝ) Real.pi, g θ ∂μ ≤ ∫ θ in Icc (0 : ℝ) (2 * α), g θ ∂μ := by
      have hunion : Icc (0 : ℝ) Real.pi = Icc (0 : ℝ) (2 * α) ∪ Ioc (2 * α) Real.pi :=
        (Icc_union_Ioc_eq_Icc (by linarith) (by linarith)).symm
      have hdisj : Disjoint (Icc (0 : ℝ) (2 * α)) (Ioc (2 * α) Real.pi) :=
        Set.disjoint_left.mpr fun θ h1 h2 => not_lt_of_ge h1.2 h2.1
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc (hg_int _) (hg_int _)]
      have hnonpos : ∫ θ in Ioc (2 * α) Real.pi, g θ ∂μ ≤ 0 :=
        setIntegral_nonpos measurableSet_Ioc hg_np
      linarith
    -- Step 3: `∫ θ in Icc 0 (2α), g θ ∂μ ≤ (1/2) * ∫ θ in 0..(2α), g θ = α * sin α`!
    have hμ2α : μ {2 * α} = 0 := hsing (2 * α) ⟨by linarith [Real.pi_pos], by linarith⟩
    have hbound : ∫ θ in Icc (0 : ℝ) (2 * α), g θ ∂μ ≤ (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * α), g θ :=
      integral_continuous_le_half_of_Ioo_bound hIoo le_rfl (by linarith) (by linarith)
        hμ0 hμ2α hg_cont.continuousOn hg_nn
    have hcalc : ∫ θ in (0 : ℝ)..(2 * α), g θ = 2 * α * Real.sin α := by
      let F : ℝ → ℝ := fun θ => θ * Real.sin α + Real.cos (θ - α)
      have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * α), HasDerivAt F (g θ) θ := fun θ _ => by
        have h1 : HasDerivAt (fun x : ℝ => x * Real.sin α) (1 * Real.sin α) θ :=
          (hasDerivAt_id θ).mul_const (Real.sin α)
        have h2 := HasDerivAt.comp θ (Real.hasDerivAt_cos (θ - α)) ((hasDerivAt_id θ).sub_const α)
        have h3 := h1.add h2
        have hfn : (fun x : ℝ => x * Real.sin α) + (Real.cos ∘ fun x => id x - α) = F := by
          ext x; rfl
        rw [hfn] at h3
        convert h3 using 1
        simp only [g]; ring
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 (2 * α))
      rw [hFTC]
      simp only [F, zero_mul, zero_add, zero_sub, Real.cos_neg]
      have h2 : 2 * α - α = α := by ring
      rw [h2]
      ring
    rw [hcalc] at hbound
    have hmul : m * Real.sin α ≤ α * Real.sin α := by
      have h1 : m * Real.sin α ≤ μ.real (Icc (0 : ℝ) Real.pi) * Real.sin α :=
        mul_le_mul_of_nonneg_right hmass hsin_pos.le
      linarith
    exact le_of_mul_le_mul_right hmul hsin_pos

/-! ### Helper 4: Theorem 1.2 for strict radius `0 < a < π / 2` -/

theorem theorem_1_2_s3_ball_lt_of_trace
    (hTrace : BBLTraceStatement)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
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
  have hvol : 0 < (sphereMeasure 3).real K := vol_pos_of_MFunc_pos ho ha0 ha.le hK hMpos
  have hL31 := lemma_3_1_s3_proj_of_trace hTrace ha0 ha ho hK hKsub hvol
  have hQne : QFunc o a K ≠ 0 := hL31.1
  let q : EuclideanSpace ℝ (Fin 4) := (‖QFunc o a K‖)⁻¹ • QFunc o a K
  have hQnorm_pos : 0 < ‖QFunc o a K‖ := norm_pos_iff.mpr hQne
  have hq_unit : q ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) := by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hQnorm_pos.le), inv_mul_cancel₀ hQnorm_pos.ne']
  have hq_norm : ‖q‖ = 1 := by simpa [unitSphere] using hq_unit
  have hM_le_a : MFunc o a K ≤ a := by
    calc MFunc o a K ≤ MFunc o a (sphericalCap o a) := MFunc_mono ha0 ha.le hKsub
      _ = a := MFunc_full_cap_proved ha0 ha.le ho
  have hM_lt_pi2 : MFunc o a K < Real.pi / 2 := lt_of_le_of_lt hM_le_a ha
  have hKne : K.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measureReal_empty] at hvol
    linarith
  have hcap_sub : sphericalCap q (MFunc o a K) ⊆ K := by
    intro x hx
    refine mem_of_forall_hemisphere hK hKne hx.1 fun w hw hKw => ?_
    have hw_norm : ‖w‖ = 1 := by simpa [unitSphere] using hw
    -- Suffices to show `sin (MFunc o a K) ≤ ⟪q, w⟫`!
    suffices hsin_le : Real.sin (MFunc o a K) ≤ ⟪q, w⟫_ℝ by
      exact (sphericalCap_subset_closedHemisphere_of_sin_le hq_unit hw hMpos.le hM_lt_pi2.le hsin_le hx).2
    -- First note `0 ≤ ⟪q, w⟫` since `0 ≤ ⟪y, w⟫` on `K`!
    have hqw_nn : 0 ≤ ⟪q, w⟫_ℝ := by
      have hintK : IntegrableOn (fun X : EuclideanSpace ℝ (Fin 4) => X) K (sphereMeasure 3) :=
        integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure 3) continuous_id.continuousOn K
      have hintA : IntegrableOn (fun X : EuclideanSpace ℝ (Fin 4) => X) (K ∩ sphericalCapRim o a) (rimMeasure 3 o a) :=
        integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho a) continuous_id.continuousOn _
      have hQw_nn : 0 ≤ ⟪QFunc o a K, w⟫_ℝ := by
        unfold QFunc
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_setIntegral_id hintK w,
          inner_setIntegral_id hintA w]
        simp only [RCLike.conj_to_real]
        have hK_meas := measurableSet_of_isClosedSphericallyConvex hK
        have hA_meas := hK_meas.inter (measurableSet_sphericalCapRim o a)
        have h1 : 0 ≤ ∫ X in K, ⟪X, w⟫_ℝ ∂(sphereMeasure 3) :=
          setIntegral_nonneg hK_meas fun X hX => hKw X hX
        have h2 : 0 ≤ ∫ X in K ∩ sphericalCapRim o a, ⟪X, w⟫_ℝ ∂(rimMeasure 3 o a) :=
          setIntegral_nonneg hA_meas fun X hX => hKw X hX.1
        have hcot : 0 ≤ Real.cot a := cot_nonneg_of_Ioc ha0 ha.le
        nlinarith
      simp only [q, inner_smul_left, RCLike.conj_to_real]
      exact mul_nonneg (inv_nonneg.mpr hQnorm_pos.le) hQw_nn
    have hqw_le1 : ⟪q, w⟫_ℝ ≤ 1 := inner_le_one_of_unitSphere hq_unit hw
    rcases eq_or_lt_of_le hqw_le1 with hqw_eq1 | hqw_lt1
    · rw [hqw_eq1]; exact Real.sin_le_one _
    · -- `0 ≤ ⟪q, w⟫ < 1`, so `q` and `w` are linearly independent and span a 2-plane `E`!
      let u : EuclideanSpace ℝ (Fin 4) := q - ⟪q, w⟫_ℝ • w
      have hu_norm_sq : ‖u‖ ^ 2 = 1 - ⟪q, w⟫_ℝ ^ 2 := by
        simp only [u]
        rw [norm_sub_sq_real, hq_norm, norm_smul, Real.norm_eq_abs, hw_norm, mul_one,
          real_inner_smul_right, sq_abs]
        ring
      have hu_pos : 0 < ‖u‖ := by
        have hsq_pos : 0 < ‖u‖ ^ 2 := by rw [hu_norm_sq]; nlinarith
        nlinarith [norm_nonneg u]
      let e₁ : EuclideanSpace ℝ (Fin 4) := (‖u‖)⁻¹ • u
      let e₂ : EuclideanSpace ℝ (Fin 4) := w
      have he₁_norm : ‖e₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have he₂_norm : ‖e₂‖ = 1 := hw_norm
      have h12 : ⟪e₁, e₂⟫_ℝ = 0 := by
        simp only [e₁, e₂, u, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hw_norm,
          RCLike.conj_to_real]
        ring
      let E : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin 4)))
      have he₁E : e₁ ∈ E := Submodule.subset_span (by simp)
      have he₂E : e₂ ∈ E := Submodule.subset_span (by simp)
      have hE_rank : Module.finrank ℝ E = 2 := by
        have ho2 : Orthonormal ℝ ![e₁, e₂] := ⟨fun i => by fin_cases i <;> assumption,
          fun i j hij => by
            fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact h12
            · rw [real_inner_comm]; exact h12
            · exact absurd rfl hij⟩
        have hrg : Set.range ![e₁, e₂] = ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin 4))) := by
          ext y; simp; tauto
        rw [show E = Submodule.span ℝ (Set.range ![e₁, e₂]) by rw [hrg],
          finrank_span_eq_card ho2.linearIndependent, Fintype.card_fin]
      have hqE : q ∈ E := by
        have hq_eq : q = ‖u‖ • e₁ + ⟪q, w⟫_ℝ • e₂ := by
          simp only [e₁, e₂, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul, u, sub_add_cancel]
        rw [hq_eq]
        exact E.add_mem (E.smul_mem _ he₁E) (E.smul_mem _ he₂E)
      -- Apply Lemma 3.1 + sliceMeasure identities on `(E, e₁, e₂)`!
      let μ : Measure ℝ := sliceMeasure o a E e₁ e₂ K
      have : IsFiniteMeasure μ := sliceMeasure_isFiniteMeasure o ho a E e₁ e₂ K
      have hIoo : ∀ θ₁ θ₂ : ℝ, -Real.pi < θ₁ → θ₁ < θ₂ → θ₂ < Real.pi →
          μ (Ioo θ₁ θ₂) ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume (Ioo θ₁ θ₂) := fun θ₁ θ₂ h1 h12' h2 =>
        (sliceMeasure_mono o a E e₁ e₂ hKsub (Ioo θ₁ θ₂)).trans
          (full_cap_interval_le_half_length ho ha0 ha hE_rank he₁E he₂E he₁_norm he₂_norm h12 h1 h12' h2)
      -- Support on `[0, π]` and zero atoms at `0` and `π`!
      have hμ_compl : μ (Icc (0 : ℝ) Real.pi)ᶜ = 0 := by
        rw [show μ (Icc (0 : ℝ) Real.pi)ᶜ = weightedCapMeasure o a E K (angleInPlane e₁ e₂ ⁻¹' (Icc (0 : ℝ) Real.pi)ᶜ) from
          Measure.map_apply (angleInPlane_measurable e₁ e₂) measurableSet_Icc.compl]
        have hdisjK : ∀ X ∈ K, X ∉ angleInPlane e₁ e₂ ⁻¹' (Icc (0 : ℝ) Real.pi)ᶜ := by
          intro X hX hnot
          apply hnot
          have hXe2 : 0 ≤ ⟪X, e₂⟫_ℝ := hKw X hX
          refine ⟨Complex.arg_nonneg_iff.mpr hXe2, Complex.arg_le_pi _⟩
        unfold weightedCapMeasure
        simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul,
          withDensity_apply _ (angleInPlane_measurable e₁ e₂ measurableSet_Icc.compl)]
        have h1 : ∫⁻ X in angleInPlane e₁ e₂ ⁻¹' (Icc (0 : ℝ) Real.pi)ᶜ, ENNReal.ofReal (projNorm E X)
            ∂(sphereMeasure 3).restrict K = 0 := by
          rw [Measure.restrict_restrict (angleInPlane_measurable e₁ e₂ measurableSet_Icc.compl)]
          have hemp : angleInPlane e₁ e₂ ⁻¹' (Icc (0 : ℝ) Real.pi)ᶜ ∩ K = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun X hX => hdisjK X hX.2 hX.1
          rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
        have h2 : ∫⁻ X in angleInPlane e₁ e₂ ⁻¹' (Icc (0 : ℝ) Real.pi)ᶜ, ENNReal.ofReal (projNorm E X)
            ∂(rimMeasure 3 o a).restrict (K ∩ sphericalCapRim o a) = 0 := by
          rw [Measure.restrict_restrict (angleInPlane_measurable e₁ e₂ measurableSet_Icc.compl)]
          have hemp : angleInPlane e₁ e₂ ⁻¹' (Icc (0 : ℝ) Real.pi)ᶜ ∩ (K ∩ sphericalCapRim o a) = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun X hX => hdisjK X hX.2.1 hX.1
          rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
        rw [h1, h2]; simp
      have hμ_hyp : ∀ t : ℝ, t = 0 ∨ t = Real.pi → μ {t} = 0 := by
        intro t ht
        rw [show μ {t} = weightedCapMeasure o a E K (angleInPlane e₁ e₂ ⁻¹' {t}) from
          Measure.map_apply (angleInPlane_measurable e₁ e₂) (measurableSet_singleton t)]
        have hsub_hyp : angleInPlane e₁ e₂ ⁻¹' {t} ⊆ {X : EuclideanSpace ℝ (Fin 4) | ⟪X, w⟫_ℝ = 0} := by
          intro X hX
          simp only [mem_preimage, mem_singleton_iff] at hX
          have hsin0 : Real.sin (angleInPlane e₁ e₂ X) = 0 := by
            rw [hX]; rcases ht with rfl | rfl <;> simp
          have h2 := (projNorm_mul_cos_sin_angleInPlane hE_rank he₁E he₂E he₁_norm he₂_norm h12 X).2
          rw [hsin0, mul_zero] at h2
          exact h2.symm
        have hH_sph : sphereMeasure 3 {X : EuclideanSpace ℝ (Fin 4) | ⟪X, w⟫_ℝ = 0} = 0 := by
          let Hw : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := (Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin 4))))ᗮ
          have hHw_eq : (Hw : Set (EuclideanSpace ℝ (Fin 4))) = {X | ⟪X, w⟫_ℝ = 0} := by
            ext X; simp [Hw, Submodule.mem_orthogonal_singleton_iff_inner_left]
          have hHw_ne : Hw ≠ ⊤ := by
            intro htop
            have hw_mem : w ∈ Hw := by rw [htop]; trivial
            have h0 : ⟪w, w⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hw_mem
            rw [real_inner_self_eq_norm_sq, hw_norm] at h0; norm_num at h0
          rw [← hHw_eq]
          exact sphereMeasure_submodule_eq_zero Hw hHw_ne
        have hH_rim : rimMeasure 3 o a {X : EuclideanSpace ℝ (Fin 4) | ⟪X, w⟫_ℝ = 0} = 0 :=
          rimMeasure_hyperplane_eq_zero ho hw ha0 ha
        have h1 : (sphereMeasure 3).restrict K (angleInPlane e₁ e₂ ⁻¹' {t}) = 0 := by
          rw [Measure.restrict_apply (angleInPlane_measurable e₁ e₂ (measurableSet_singleton t))]
          exact measure_mono_null (inter_subset_left.trans hsub_hyp) hH_sph
        have h2 : (rimMeasure 3 o a).restrict (K ∩ sphericalCapRim o a) (angleInPlane e₁ e₂ ⁻¹' {t}) = 0 := by
          rw [Measure.restrict_apply (angleInPlane_measurable e₁ e₂ (measurableSet_singleton t))]
          exact measure_mono_null (inter_subset_left.trans hsub_hyp) hH_rim
        unfold weightedCapMeasure
        simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul,
          withDensity_apply _ (angleInPlane_measurable e₁ e₂ (measurableSet_singleton t))]
        rw [setLIntegral_measure_zero _ _ h1, setLIntegral_measure_zero _ _ h2]
        simp
      have hμ0 : μ {0} = 0 := hμ_hyp 0 (Or.inl rfl)
      have hμπ : μ {Real.pi} = 0 := hμ_hyp Real.pi (Or.inr rfl)
      -- Mass lower bound `MFunc o a K ≤ μ.real (Icc 0 π)` from Lemma 3.1!
      have hmass : MFunc o a K ≤ μ.real (Icc (0 : ℝ) Real.pi) := by
        have huniv_eq : μ.real (Icc (0 : ℝ) Real.pi) = μ.real univ := by
          have h1 : μ (Icc (0 : ℝ) Real.pi) = μ univ := by
            have := measure_add_measure_compl (μ := μ) (s := Icc (0 : ℝ) Real.pi) measurableSet_Icc
            rw [hμ_compl, add_zero] at this
            exact this
          simp [Measure.real, h1]
        rw [huniv_eq, sliceMeasure_total_mass ho ha0 ha E e₁ e₂ K]
        have hproj := hL31.2 E hE_rank hqE
        have hint_sK : IntegrableOn (projNorm E) K (sphereMeasure 3) :=
          integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure 3)
            (continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).continuousOn K
        have hint_sA : IntegrableOn (projNorm E) (K ∩ sphericalCapRim o a) (rimMeasure 3 o a) :=
          integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_rimMeasure o ho a)
            (continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)).continuousOn _
        have hK_split : ∫ X in K, (2 - 3 * projNorm E X) ∂(sphereMeasure 3) =
            2 * (sphereMeasure 3).real K - 3 * ∫ X in K, projNorm E X ∂(sphereMeasure 3) := by
          rw [integral_sub (integrableOn_const (by simp)) (hint_sK.const_mul 3),
            setIntegral_const, smul_eq_mul, mul_comm, integral_const_mul]
        have hA_split : ∫ X in K ∩ sphericalCapRim o a, (1 - projNorm E X) ∂(rimMeasure 3 o a) =
            (rimMeasure 3 o a).real (K ∩ sphericalCapRim o a) -
              ∫ X in K ∩ sphericalCapRim o a, projNorm E X ∂(rimMeasure 3 o a) := by
          rw [integral_sub (integrableOn_const (by simp)) hint_sA, setIntegral_const, smul_eq_mul, mul_one]
        rw [hK_split, hA_split] at hproj
        unfold MFunc
        have hMrew : (sphereMeasure 3).real K / (2 * Real.pi) +
            Real.cot a / (4 * Real.pi) * (rimMeasure 3 o a).real (K ∩ sphericalCapRim o a) =
            (1 / (4 * Real.pi)) * (2 * (sphereMeasure 3).real K +
              Real.cot a * (rimMeasure 3 o a).real (K ∩ sphericalCapRim o a)) := by
          field_simp [Real.pi_ne_zero]; ring
        rw [hMrew]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      -- Zero moment `∫ θ in Icc 0 π, sin (θ - α) ∂μ = 0` where `α = arcsin ⟪q, w⟫`!
      let α : ℝ := Real.arcsin ⟪q, w⟫_ℝ
      have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr hqw_nn
      have hα_lt : α < Real.pi / 2 := by
        rw [← Real.arcsin_one]
        exact Real.arcsin_lt_arcsin (by linarith) hqw_lt1 le_rfl
      have hsin_α : Real.sin α = ⟪q, w⟫_ℝ := Real.sin_arcsin (by linarith) hqw_le1
      have hcos_α : Real.cos α = ‖u‖ := by
        rw [Real.cos_arcsin, ← hu_norm_sq, Real.sqrt_sq hu_pos.le]
      have hqe1 : ⟪q, e₁⟫_ℝ = Real.cos α := by
        rw [hcos_α]
        have hqu : ⟪q, u⟫_ℝ = ‖u‖ ^ 2 := by
          rw [show ⟪q, u⟫_ℝ = ⟪q, q - ⟪q, w⟫_ℝ • w⟫_ℝ from rfl, inner_sub_right,
            real_inner_smul_right q w ⟪q, w⟫_ℝ, real_inner_self_eq_norm_sq, hq_norm, hu_norm_sq]
          ring
        rw [show ⟪q, e₁⟫_ℝ = ‖u‖⁻¹ * ⟪q, u⟫_ℝ from real_inner_smul_right q u ‖u‖⁻¹, hqu]
        field_simp [hu_pos.ne']
      have hqe2 : ⟪q, e₂⟫_ℝ = Real.sin α := by
        simp only [e₂, hsin_α]
      have hzero : ∫ θ in Icc (0 : ℝ) Real.pi, Real.sin (θ - α) ∂μ = 0 := by
        have hset_eq : ∫ θ in Icc (0 : ℝ) Real.pi, Real.sin (θ - α) ∂μ =
            ∫ θ, Real.sin (θ - α) ∂μ := by
          have hae : Icc (0 : ℝ) Real.pi =ᵐ[μ] univ := by
            refine ae_eq_set.mpr ⟨by simp, ?_⟩
            simpa [Set.sdiff_eq] using hμ_compl
          rw [setIntegral_congr_set hae, setIntegral_univ]
        rw [hset_eq]
        have hsub_eq : ∀ θ, Real.sin (θ - α) = Real.sin θ * Real.cos α - Real.cos θ * Real.sin α :=
          fun θ => Real.sin_sub θ α
        simp_rw [hsub_eq]
        have hsin_int : Integrable (fun θ => Real.sin θ * Real.cos α) μ :=
          Integrable.mono' (integrable_const (1 : ℝ))
            (Real.continuous_sin.mul continuous_const).aestronglyMeasurable
            (Filter.Eventually.of_forall fun θ => by
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num))
        have hcos_int : Integrable (fun θ => Real.cos θ * Real.sin α) μ :=
          Integrable.mono' (integrable_const (1 : ℝ))
            (Real.continuous_cos.mul continuous_const).aestronglyMeasurable
            (Filter.Eventually.of_forall fun θ => by
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num))
        rw [integral_sub hsin_int hcos_int, integral_mul_const, integral_mul_const]
        obtain ⟨hm1, hm2⟩ := sliceMeasure_moments ho ha0 ha hE_rank he₁E he₂E he₁_norm he₂_norm h12 K
        change (∫ θ, Real.sin θ ∂μ) * Real.cos α - (∫ θ, Real.cos θ ∂μ) * Real.sin α = 0
        rw [hm1, hm2]
        have hQ_eq : QFunc o a K = ‖QFunc o a K‖ • q := by
          simp only [q, smul_smul, mul_inv_cancel₀ hQnorm_pos.ne', one_smul]
        rw [hQ_eq, real_inner_smul_left q e₂ ‖QFunc o a K‖, real_inner_smul_left q e₁ ‖QFunc o a K‖, hqe1, hqe2]
        ring
      have hM_le_α : MFunc o a K ≤ α :=
        angular_rearrangement_le hIoo hμ0 hμπ hMpos hα0 hα_lt hmass hzero
      rw [← hsin_α]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith, hM_lt_pi2.le⟩ ⟨by linarith, hα_lt.le⟩ hM_le_α
  exact ⟨hvol, hQne, hq_unit, hcap_sub, le_sphericalInradius hMpos.le (by linarith) hq_unit hcap_sub⟩

/-! ### Main Theorem 1.2 (including the hemisphere endpoint `a = π / 2`) -/

/-- Theorem 1.2 (Concentric weighted-centroid ball on `S^3`), parametrized over `BBLTraceStatement`. -/
theorem theorem_1_2_s3_ball_of_trace
    (hTrace : BBLTraceStatement)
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
  rcases lt_or_eq_of_le ha with ha_lt | rfl
  · exact theorem_1_2_s3_ball_lt_of_trace hTrace ha0 ha_lt ho hK hKsub hMpos
  · -- Hemisphere endpoint `a = π / 2`: approximate from inside by `a_n = π/2 - 1/(n + 2)`!
    have hvol : 0 < (sphereMeasure 3).real K := vol_pos_of_MFunc_pos ho ha0 le_rfl hK hMpos
    have hM_eq : MFunc o (Real.pi / 2) K = (1 / (2 * Real.pi)) * (sphereMeasure 3).real K := by
      unfold MFunc; rw [cot_pi_div_two_eq_zero, zero_div, zero_mul, add_zero]; ring
    have hQ_eq : QFunc o (Real.pi / 2) K = (3 : ℝ) • ∫ X in K, X ∂(sphereMeasure 3) := by
      unfold QFunc; rw [cot_pi_div_two_eq_zero, zero_smul, add_zero]
    -- Show `⟪Q(K), o⟫ > 0`, hence `Q(K) ≠ 0`!
    have hQo_pos : 0 < ⟪QFunc o (Real.pi / 2) K, o⟫_ℝ := by
      have hintK : IntegrableOn (fun X : EuclideanSpace ℝ (Fin 4) => X) K (sphereMeasure 3) :=
        integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure 3) continuous_id.continuousOn K
      rw [hQ_eq, real_inner_smul_left, inner_setIntegral_id hintK o]
      have hK_meas := measurableSet_of_isClosedSphericallyConvex hK
      have hint_dot : IntegrableOn (fun X : EuclideanSpace ℝ (Fin 4) => ⟪X, o⟫_ℝ) K (sphereMeasure 3) :=
        integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure 3)
          (continuous_id.inner continuous_const).continuousOn K
      have hnn : ∀ᵐ X ∂(sphereMeasure 3).restrict K, 0 ≤ ⟪X, o⟫_ℝ :=
        ae_restrict_of_forall_mem hK_meas fun X hX => by
          have := (hKsub hX).2; rwa [Real.cos_pi_div_two] at this
      have hne0 : ∫ X in K, ⟪X, o⟫_ℝ ∂(sphereMeasure 3) ≠ 0 := by
        intro h0
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_dot).mp h0
        have hH0 : sphereMeasure 3 {X : EuclideanSpace ℝ (Fin 4) | ⟪X, o⟫_ℝ = 0} = 0 := by
          let Ho : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
            (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin 4))))ᗮ
          have hHo_eq : (Ho : Set (EuclideanSpace ℝ (Fin 4))) = {X | ⟪X, o⟫_ℝ = 0} := by
            ext X; simp [Ho, Submodule.mem_orthogonal_singleton_iff_inner_left]
          have hHo_ne : Ho ≠ ⊤ := by
            intro htop
            have ho_mem : o ∈ Ho := by rw [htop]; trivial
            have h0' : ⟪o, o⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ho_mem
            rw [real_inner_self_eq_norm_sq, show ‖o‖ = 1 by simpa [unitSphere] using ho] at h0'; norm_num at h0'
          rw [← hHo_eq]; exact sphereMeasure_submodule_eq_zero Ho hHo_ne
        rw [Filter.EventuallyEq, ae_restrict_iff' hK_meas] at hae0
        rw [ae_iff] at hae0
        have hsubK : K ⊆ {X | ⟪X, o⟫_ℝ = 0} ∪ {X | ¬(X ∈ K → ⟪X, o⟫_ℝ = (0 : EuclideanSpace ℝ (Fin 4) → ℝ) X)} := by
          intro X hX
          by_cases h : ⟪X, o⟫_ℝ = 0
          · exact Or.inl h
          · exact Or.inr fun imp => h (imp hX)
        have hK0 : sphereMeasure 3 K = 0 := measure_mono_null hsubK (measure_union_null hH0 hae0)
        rw [Measure.real, hK0] at hvol; simp at hvol
      have hge0 : 0 ≤ ∫ X in K, ⟪X, o⟫_ℝ ∂(sphereMeasure 3) :=
        integral_nonneg_of_ae hnn
      have hpos_int : 0 < ∫ X in K, ⟪X, o⟫_ℝ ∂(sphereMeasure 3) :=
        lt_of_le_of_ne hge0 (Ne.symm hne0)
      linarith
    have hQne : QFunc o (Real.pi / 2) K ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hQo_pos; linarith
    let q : EuclideanSpace ℝ (Fin 4) := (‖QFunc o (Real.pi / 2) K‖)⁻¹ • QFunc o (Real.pi / 2) K
    have hQnorm_pos : 0 < ‖QFunc o (Real.pi / 2) K‖ := norm_pos_iff.mpr hQne
    have hq_unit : q ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) := by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hQnorm_pos.le), inv_mul_cancel₀ hQnorm_pos.ne']
    have hq_norm : ‖q‖ = 1 := by simpa [unitSphere] using hq_unit
    have hM_le_pi2 : MFunc o (Real.pi / 2) K ≤ Real.pi / 2 := by
      calc MFunc o (Real.pi / 2) K ≤ MFunc o (Real.pi / 2) (sphericalCap o (Real.pi / 2)) :=
            MFunc_mono ha0 le_rfl hKsub
        _ = Real.pi / 2 := MFunc_full_cap_proved ha0 le_rfl ho
    -- Define approximating radii `a_n = π/2 - 1/(n + 2)` and clipped sets `K_n = K ∩ B(o, a_n)`!
    let an : ℕ → ℝ := fun n => Real.pi / 2 - 1 / ((n : ℝ) + 2)
    have han_pos : ∀ n, 0 < an n := fun n => by
      simp only [an]
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [Real.two_le_pi]
    have han_lt : ∀ n, an n < Real.pi / 2 := fun n => by
      simp only [an]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have han_tend : Tendsto an atTop (𝓝 (Real.pi / 2)) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [an] using tendsto_const_nhds.sub hinv
    let Kn : ℕ → Set (EuclideanSpace ℝ (Fin 4)) := fun n => K ∩ sphericalCap o (an n)
    have hKn_conv : ∀ n, IsClosedSphericallyConvex (Kn n) := fun n =>
      isClosedSphericallyConvex_clip ho (han_pos n) (han_lt n).le hK
    -- Show `Vol(K_n) → Vol(K)`, `M_n → M`, and `Q_n → Q`!
    have hH0 : sphereMeasure 3 {X : EuclideanSpace ℝ (Fin 4) | ⟪X, o⟫_ℝ = 0} = 0 := by
      let Ho : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
        (Submodule.span ℝ ({o} : Set (EuclideanSpace ℝ (Fin 4))))ᗮ
      have hHo_eq : (Ho : Set (EuclideanSpace ℝ (Fin 4))) = {X | ⟪X, o⟫_ℝ = 0} := by
        ext X; simp [Ho, Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hHo_ne : Ho ≠ ⊤ := by
        intro htop
        have ho_mem : o ∈ Ho := by rw [htop]; trivial
        have h0' : ⟪o, o⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp ho_mem
        rw [real_inner_self_eq_norm_sq, show ‖o‖ = 1 by simpa [unitSphere] using ho] at h0'; norm_num at h0'
      rw [← hHo_eq]; exact sphereMeasure_submodule_eq_zero Ho hHo_ne
    have hKn_mono : Monotone Kn := fun n₁ n₂ hle => by
      refine inter_subset_inter_right K (sphericalCap_mono (han_pos n₁).le ?_ (by linarith [han_lt n₂, Real.pi_pos]))
      simp only [an]
      have h1 : 1 / ((n₂ : ℝ) + 2) ≤ 1 / ((n₁ : ℝ) + 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
      linarith
    have hKn_union : (⋃ n, Kn n) =ᵐ[sphereMeasure 3] K := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : (⋃ n, Kn n) ⊆ K := iUnion_subset fun _ => inter_subset_left
        rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
      · have hsub : K \ (⋃ n, Kn n) ⊆ {X : EuclideanSpace ℝ (Fin 4) | ⟪X, o⟫_ℝ = 0} := by
          intro X ⟨hXK, hnot⟩
          have hnn : 0 ≤ ⟪X, o⟫_ℝ := by
            have := (hKsub hXK).2; rwa [Real.cos_pi_div_two] at this
          by_contra hne
          have hpos : 0 < ⟪X, o⟫_ℝ := lt_of_le_of_ne hnn (Ne.symm hne)
          have hcos_tend : Tendsto (fun n => Real.cos (an n)) atTop (𝓝 0) := by
            simpa [Function.comp_def, Real.cos_pi_div_two] using
              (Real.continuous_cos.tendsto (Real.pi / 2)).comp han_tend
          obtain ⟨N, hN⟩ := (hcos_tend.eventually (gt_mem_nhds hpos)).exists
          exact hnot (mem_iUnion.mpr ⟨N, hXK, (hKsub hXK).1, hN.le⟩)
        exact measure_mono_null hsub hH0
    have hvol_tend : Tendsto (fun n => (sphereMeasure 3).real (Kn n)) atTop (𝓝 ((sphereMeasure 3).real K)) := by
      have h1 : Tendsto (fun n => sphereMeasure 3 (Kn n)) atTop (𝓝 (sphereMeasure 3 (⋃ n, Kn n))) :=
        tendsto_measure_iUnion_atTop hKn_mono
      rw [measure_congr hKn_union] at h1
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h1
    have hrim_tend : Tendsto (fun n => Real.cot (an n) * (rimMeasure 3 o (an n)).real (Kn n ∩ sphericalCapRim o (an n)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => Real.cot (an n) * (4 * Real.pi * Real.sin (an n) ^ 2)) atTop (𝓝 0) := by
        have hrew : ∀ n, Real.cot (an n) * (4 * Real.pi * Real.sin (an n) ^ 2) =
            4 * Real.pi * Real.cos (an n) * Real.sin (an n) := fun n => by
          have hsin_ne : Real.sin (an n) ≠ 0 :=
            (Real.sin_pos_of_pos_of_lt_pi (han_pos n) (by linarith [han_lt n])).ne'
          rw [Real.cot_eq_cos_div_sin]; field_simp [hsin_ne]
        simp_rw [hrew]
        have hlim : Tendsto (fun n => 4 * Real.pi * Real.cos (an n) * Real.sin (an n)) atTop
            (𝓝 (4 * Real.pi * Real.cos (Real.pi / 2) * Real.sin (Real.pi / 2))) :=
          ((tendsto_const_nhds.mul ((Real.continuous_cos.tendsto _).comp han_tend)).mul
            ((Real.continuous_sin.tendsto _).comp han_tend))
        simpa [Real.cos_pi_div_two] using hlim
      refine squeeze_zero (fun n => mul_nonneg (cot_nonneg_of_Ioc (han_pos n) (han_lt n).le) measureReal_nonneg)
        (fun n => ?_) h0
      refine mul_le_mul_of_nonneg_left ?_ (cot_nonneg_of_Ioc (han_pos n) (han_lt n).le)
      calc (rimMeasure 3 o (an n)).real (Kn n ∩ sphericalCapRim o (an n))
            ≤ (rimMeasure 3 o (an n)).real (sphericalCapRim o (an n)) := measureReal_mono inter_subset_right
        _ = 4 * Real.pi * Real.sin (an n) ^ 2 := area_s3_cap_rim_proved (han_pos n) (han_lt n) ho
    have hM_tend : Tendsto (fun n => MFunc o (an n) (Kn n)) atTop (𝓝 (MFunc o (Real.pi / 2) K)) := by
      unfold MFunc
      rw [cot_pi_div_two_eq_zero, zero_div, zero_mul, add_zero]
      have h1 := (hvol_tend.div_const (2 * Real.pi)).add (hrim_tend.div_const (4 * Real.pi))
      simpa [div_mul_eq_mul_div] using h1
    have hQ_tend : Tendsto (fun n => QFunc o (an n) (Kn n)) atTop (𝓝 (QFunc o (Real.pi / 2) K)) := by
      -- First term `3 • ∫ X in K_n, X dV → 3 • ∫ X in K, X dV` by dominated convergence!
      have h1_tend : Tendsto (fun n => ∫ X in Kn n, X ∂(sphereMeasure 3)) atTop
          (𝓝 (∫ X in K, X ∂(sphereMeasure 3))) := by
        have hK_meas := measurableSet_of_isClosedSphericallyConvex hK
        have hKn_meas : ∀ n, MeasurableSet (Kn n) := fun n =>
          measurableSet_of_isClosedSphericallyConvex (hKn_conv n)
        have hrew : ∀ n, ∫ X in Kn n, X ∂(sphereMeasure 3) =
            ∫ X, (Kn n).indicator (fun X => X) X ∂(sphereMeasure 3) := fun n =>
          (integral_indicator (hKn_meas n)).symm
        have hrewK : ∫ X in K, X ∂(sphereMeasure 3) =
            ∫ X, K.indicator (fun X => X) X ∂(sphereMeasure 3) :=
          (integral_indicator hK_meas).symm
        simp_rw [hrew, hrewK]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun n => continuous_id.aestronglyMeasurable.indicator (hKn_meas n))
          (integrable_const 1)
          (fun n => (ae_mem_unitSphere_sphereMeasure 3).mono fun X hX => by
            by_cases hm : X ∈ Kn n
            · rw [indicator_of_mem hm]; exact (show ‖X‖ = 1 by simpa [unitSphere] using hX).le
            · simp [indicator_of_notMem hm])
          ?_
        have hcompl : ∀ᵐ X ∂(sphereMeasure 3), X ∉ K \ ⋃ n, Kn n := by
          have h0 : sphereMeasure 3 (K \ ⋃ n, Kn n) = 0 := (ae_eq_set.mp hKn_union).2
          rw [ae_iff]
          convert h0 using 2
          ext X; simp
        filter_upwards [hcompl] with X hX
        by_cases hXK : X ∈ K
        · have hX_un : X ∈ ⋃ n, Kn n := by
            by_contra hnot; exact hX ⟨hXK, hnot⟩
          obtain ⟨N, hN⟩ := mem_iUnion.mp hX_un
          rw [indicator_of_mem hXK]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop N] with n hn
          exact (indicator_of_mem (hKn_mono hn hN) (fun X => X)).symm
        · rw [indicator_of_notMem hXK]
          refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
          exact (indicator_of_notMem (fun hm => hXK hm.1) (fun X => X)).symm
      -- Second term `cot(a_n) • ∫_{K_n ∩ rim} X dA → 0`!
      have h2_tend : Tendsto (fun n => Real.cot (an n) •
          ∫ X in Kn n ∩ sphericalCapRim o (an n), X ∂(rimMeasure 3 o (an n))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hrim_tend
        rw [norm_smul, Real.norm_of_nonneg (cot_nonneg_of_Ioc (han_pos n) (han_lt n).le)]
        refine mul_le_mul_of_nonneg_left ?_ (cot_nonneg_of_Ioc (han_pos n) (han_lt n).le)
        have h1 : ‖∫ X in Kn n ∩ sphericalCapRim o (an n), X ∂(rimMeasure 3 o (an n))‖ ≤
            ∫ X in Kn n ∩ sphericalCapRim o (an n), ‖X‖ ∂(rimMeasure 3 o (an n)) :=
          norm_integral_le_integral_norm _
        have h2 : ∫ X in Kn n ∩ sphericalCapRim o (an n), ‖X‖ ∂(rimMeasure 3 o (an n)) =
            (rimMeasure 3 o (an n)).real (Kn n ∩ sphericalCapRim o (an n)) := by
          have hae : ∀ᵐ X ∂(rimMeasure 3 o (an n)).restrict (Kn n ∩ sphericalCapRim o (an n)), ‖X‖ = 1 :=
            (ae_restrict_of_ae (ae_mem_unitSphere_rimMeasure o ho (an n))).mono fun X hX => by
              simpa [unitSphere] using hX
          rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
        linarith
      unfold QFunc
      rw [cot_pi_div_two_eq_zero, zero_smul, add_zero]
      simpa using (h1_tend.const_smul (3 : ℝ)).add h2_tend
    have hq_tend : Tendsto (fun n => (‖QFunc o (an n) (Kn n)‖)⁻¹ • QFunc o (an n) (Kn n)) atTop (𝓝 q) :=
      ((hQ_tend.norm.inv₀ hQnorm_pos.ne').smul hQ_tend)
    -- Every strictly interior point `y ∈ S^3` with `cos(M) < ⟪y, q⟫` lies in `K`!
    have hint_sub : ∀ y ∈ unitSphere (EuclideanSpace ℝ (Fin 4)),
        Real.cos (MFunc o (Real.pi / 2) K) < ⟪y, q⟫_ℝ → y ∈ K := by
      intro y hy hlt
      have hM_ev : ∀ᶠ n in atTop, 0 < MFunc o (an n) (Kn n) :=
        hM_tend.eventually (Ioi_mem_nhds hMpos)
      have hcos_tend : Tendsto (fun n => ⟪y, (‖QFunc o (an n) (Kn n)‖)⁻¹ • QFunc o (an n) (Kn n)⟫_ℝ -
          Real.cos (MFunc o (an n) (Kn n))) atTop (𝓝 (⟪y, q⟫_ℝ - Real.cos (MFunc o (Real.pi / 2) K))) :=
        ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hq_tend).sub
          ((Real.continuous_cos.tendsto _).comp hM_tend)
      have hlt_ev : ∀ᶠ n in atTop,
          Real.cos (MFunc o (an n) (Kn n)) < ⟪y, (‖QFunc o (an n) (Kn n)‖)⁻¹ • QFunc o (an n) (Kn n)⟫_ℝ := by
        filter_upwards [hcos_tend.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))] with n hn
        linarith
      obtain ⟨N, hMN, hltN⟩ := (hM_ev.and hlt_ev).exists
      have hres := theorem_1_2_s3_ball_lt_of_trace hTrace (han_pos N) (han_lt N) ho (hKn_conv N) inter_subset_right hMN
      exact (hres.2.2.2.1 ⟨hy, hltN.le⟩).1
    -- Close the open cap to the closed cap `sphericalCap q M ⊆ K` using closedness of `K`!
    have hcap_sub : sphericalCap q (MFunc o (Real.pi / 2) K) ⊆ K := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with heq | hlt
      · -- Approximate `x` along the segment `(1 - t) x + t q` normalized to `S^3` as `t ↓ 0`!
        let f : ℕ → EuclideanSpace ℝ (Fin 4) := fun n =>
          let t : ℝ := 1 / ((n : ℝ) + 2)
          let v : EuclideanSpace ℝ (Fin 4) := (1 - t) • x + t • q
          (‖v‖)⁻¹ • v
        have hx_norm : ‖x‖ = 1 := by simpa [unitSphere] using hx.1
        have hxq_nn : 0 ≤ ⟪x, q⟫_ℝ := by
          rw [← heq]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, hM_le_pi2⟩
        have hxq_lt1 : ⟪x, q⟫_ℝ < 1 := by
          rw [← heq]
          have h1 : Real.cos (MFunc o (Real.pi / 2) K) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hMpos.le, by linarith⟩ hMpos
          rwa [Real.cos_zero] at h1
        have hf_mem : ∀ n, f n ∈ K := fun n => by
          let t : ℝ := 1 / ((n : ℝ) + 2)
          have ht0 : 0 < t := by positivity
          have ht1 : t < 1 := by
            simp only [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
          let v : EuclideanSpace ℝ (Fin 4) := (1 - t) • x + t • q
          have hv_sq : ‖v‖ ^ 2 = (1 - t) ^ 2 + 2 * (1 - t) * t * ⟪x, q⟫_ℝ + t ^ 2 := by
            simp only [v]
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg ht0.le, hx_norm, hq_norm, mul_one, mul_one,
              inner_smul_left, inner_smul_right, RCLike.conj_to_real]
            ring
          have hv_pos : 0 < ‖v‖ := by
            have hsq_pos : 0 < ‖v‖ ^ 2 := by
              rw [hv_sq]
              nlinarith [sq_nonneg (1 - t), sq_nonneg t, mul_pos (sub_pos.mpr ht1) ht0]
            nlinarith [norm_nonneg v]
          have hv_lt1 : ‖v‖ < 1 := by
            have hsq_lt1 : ‖v‖ ^ 2 < 1 := by
              rw [hv_sq]
              nlinarith [mul_pos (sub_pos.mpr ht1) ht0]
            nlinarith [norm_nonneg v]
          have hfn_unit : f n ∈ unitSphere (EuclideanSpace ℝ (Fin 4)) := by
            simp only [f, t, v, unitSphere, mem_sphere_zero_iff_norm, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
          refine hint_sub (f n) hfn_unit ?_
          have hdot : ⟪f n, q⟫_ℝ = ((1 - t) * ⟪x, q⟫_ℝ + t) / ‖v‖ := by
            simp only [f, t, v, inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hq_norm,
              RCLike.conj_to_real, inv_mul_eq_div]
            ring
          rw [hdot, lt_div_iff₀ hv_pos, heq]
          nlinarith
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
    exact ⟨hvol, hQne, hq_unit, hcap_sub, le_sphericalInradius hMpos.le (by linarith) hq_unit hcap_sub⟩

end BezdekCap
