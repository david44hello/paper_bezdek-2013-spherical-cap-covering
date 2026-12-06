/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.BBLTraceSmooth1

@[expose] public section

noncomputable section

namespace BezdekCap

open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace ContDiff

/-- Abstract continuity of `x ↦ ∫ r in (L x)..(U x), w_j(r • X x) * r^d` for opaque `L, U, X`. -/
lemma continuousOn_radialIntegral_bounds {d : ℕ} {α : Type*} [TopologicalSpace α]
    {ε ε₀ : ℝ} (hε : ε ≤ ε₀)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ)
    {s : Set α}
    {L U : α → ℝ} {X : α → EuclideanSpace ℝ (Fin (d + 1))}
    (hL_c : ContinuousOn L s) (hU_c : ContinuousOn U s) (hX_c : ContinuousOn X s)
    (hX_n : ∀ x ∈ s, ‖X x‖ = 1)
    (hL_m : ∀ x ∈ s, L x ∈ Ioc (0 : ℝ) (1 + ε))
    (hU_m : ∀ x ∈ s, U x ∈ Ioc (0 : ℝ) (1 + ε)) :
    ContinuousOn (fun x => ∫ r in (L x)..(U x), regWeight E C m j (r • X x) * r ^ d) s := by
  have heq : EqOn (fun x => ∫ r in (L x)..(U x), regWeight E C m j (r • X x) * r ^ d)
      (fun x => (U x - L x) * ∫ v in (0 : ℝ)..1,
        regWeight E C m j (((U x - L x) * v + L x) • X x) * ((U x - L x) * v + L x) ^ d) s :=
    fun x _ => by
      have hsm := intervalIntegral.smul_integral_comp_mul_add
        (f := fun r => regWeight E C m j (r • X x) * r ^ d)
        (a := (0 : ℝ)) (b := 1) (U x - L x) (L x)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hsm
      exact hsm.symm
  refine ContinuousOn.congr ?_ heq
  have hrm : ContinuousOn (fun q : α × ℝ => (U q.1 - L q.1) * q.2 + L q.1) (s ×ˢ Icc (0 : ℝ) 1) :=
    (((hU_c.comp continuousOn_fst mapsTo_fst_prod).sub
      (hL_c.comp continuousOn_fst mapsTo_fst_prod)).mul continuousOn_snd).add
      (hL_c.comp continuousOn_fst mapsTo_fst_prod)
  have hpt : ContinuousOn (fun q : α × ℝ => ((U q.1 - L q.1) * q.2 + L q.1) • X q.1)
      (s ×ˢ Icc (0 : ℝ) 1) :=
    hrm.smul (hX_c.comp continuousOn_fst mapsTo_fst_prod)
  have hmaps : MapsTo (fun q : α × ℝ => ((U q.1 - L q.1) * q.2 + L q.1) • X q.1)
      (s ×ˢ Icc (0 : ℝ) 1) (Metric.closedBall 0 (1 + ε)) := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    have hLm := hL_m x hx
    have hUm := hU_m x hx
    have hXn := hX_n x hx
    have hr_pos : 0 < (U x - L x) * v + L x := by
      have hconv : (U x - L x) * v + L x = (1 - v) * L x + v * U x := by ring
      rw [hconv]
      rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
      · simp [hLm.1]
      · linarith [mul_nonneg (sub_nonneg.mpr hv.2) hLm.1.le, mul_pos hv_pos hUm.1]
    have hr_hi : (U x - L x) * v + L x ≤ 1 + ε := by
      have hconv : (U x - L x) * v + L x = (1 - v) * L x + v * U x := by ring
      rw [hconv]
      have h1 := mul_le_mul_of_nonneg_left hLm.2 (sub_nonneg.mpr hv.2)
      have h2 := mul_le_mul_of_nonneg_left hUm.2 hv.1
      linarith
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, hXn, mul_one]
    rwa [Real.norm_of_nonneg hr_pos.le]
  have hF_c : ContinuousOn (fun q : α × ℝ =>
      regWeight E C m j (((U q.1 - L q.1) * q.2 + L q.1) • X q.1) *
        ((U q.1 - L q.1) * q.2 + L q.1) ^ d) (s ×ˢ Icc (0 : ℝ) 1) :=
    ((regWeight_continuousOn_closedBall (E := E) (C := C) hε hmSmooth hmPos j).comp hpt hmaps).mul (hrm.pow d)
  exact (hU_c.sub hL_c).mul (continuousOn_intervalIntegral_01 hF_c)

/-- Continuity of `X ↦ radialRoot h η X t` on the unit sphere `S^d`. -/
lemma continuousOn_radialRoot_sphere {d : ℕ}
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h) (η t : ℝ) :
    ContinuousOn (fun X => radialRoot h η X t) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hS_sub : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ ({0}ᶜ : Set _) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hgrad_cont : ContinuousOn (sphericalGrad h) ({0}ᶜ) := by
    have hfd := (contDiffOn_radialZeroExt hh).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact (hdual.comp_contDiffOn hfd).continuousOn
  have h1 : ContinuousOn (fun X => -t * h X) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
    continuousOn_const.mul hh.continuous.continuousOn
  have h2 : ContinuousOn (fun X => 1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η))
      (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
    continuousOn_const.sub (continuousOn_const.mul (((hgrad_cont.mono hS_sub).norm.pow 2).add continuousOn_const))
  unfold radialRoot
  exact h1.add (Real.continuous_sqrt.comp_continuousOn h2)

/-- Reusable continuity lemma for `x ↦ ∫ r in (cos a / cos (ρf x))..(radialRoot h η (polarPt o (ξf x) (ρf x)) t), w_j(r • X) r^d`. -/
lemma continuousOn_polarRadial_param {d : ℕ} {α : Type*} [TopologicalSpace α]
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hε0 : 0 < ε) (hε : ε ≤ ε₀)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h) {η : ℝ}
    (D : PolarBBLData o a ε h η)
    {t : ℝ} (ht : t ∈ Icc (-D.δ) D.δ)
    {s : Set α}
    {ξf : α → Metric.sphere (0 : orthoSubspace o) 1} {ρf : α → ℝ}
    (hξ_c : ContinuousOn ξf s) (hρ_c : ContinuousOn ρf s)
    (hρ_m : ∀ x ∈ s, ρf x ∈ Ico (0 : ℝ) (Real.pi / 2) ∧ Real.cos a / Real.cos (ρf x) ∈ Ioc (0 : ℝ) (1 + ε)) :
    ContinuousOn (fun x =>
      ∫ r in (Real.cos a / Real.cos (ρf x))..(radialRoot h η (polarPt o (ξf x) (ρf x)) t),
        regWeight E C m j (r • polarPt o (ξf x) (ρf x)) * r ^ d) s := by
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hL_c : ContinuousOn (fun x => Real.cos a / Real.cos (ρf x)) s :=
    continuousOn_const.div (Real.continuous_cos.comp_continuousOn hρ_c) fun x hx =>
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hρ_m x hx).1.1], (hρ_m x hx).1.2⟩).ne'
  have hX_c : ContinuousOn (fun x => polarPt o (ξf x) (ρf x)) s := by
    unfold polarPt
    exact ((Real.continuous_cos.comp_continuousOn hρ_c).smul continuousOn_const).add
      ((Real.continuous_sin.comp_continuousOn hρ_c).smul
        (continuous_subtype_val.comp_continuousOn (continuous_subtype_val.comp_continuousOn hξ_c)))
  have hU_c : ContinuousOn (fun x => radialRoot h η (polarPt o (ξf x) (ρf x)) t) s :=
    (continuousOn_radialRoot_sphere hh η t).comp hX_c (fun x _ => polarPt_mem_unitSphere ho _ _)
  exact continuousOn_radialIntegral_bounds hε E C hmSmooth hmPos j hL_c hU_c hX_c
    (fun x _ => by simpa [unitSphere] using polarPt_mem_unitSphere ho (ξf x) (ρf x))
    (fun x hx => (hρ_m x hx).2)
    (fun x _ => ⟨by linarith [D.hr_lo _ (polarPt_mem_unitSphere ho (ξf x) (ρf x)) t ht],
      by linarith [D.hr_hi _ (polarPt_mem_unitSphere ho (ξf x) (ρf x)) t ht]⟩)


/-- Helper: limit of the normalized rim sliver `(1/t) * Ψ(ξ, ρ_u, t) * sin(ρ_u)^(d-1)` at fixed `(ξ, u)`. -/
lemma piece2_inner_pointwise_tendsto {d : ℕ}
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hε0 : 0 < ε) (hε : ε ≤ ε₀)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h)
    {η : ℝ} (hη : 0 < η)
    (D : PolarBBLData o a ε h η)
    (ξ : Metric.sphere (0 : orthoSubspace o) 1) {u : ℝ} (_hu : u ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t =>
      ((∫ r in (Real.cos a / Real.cos ((rhoRoot ha0 ha ho D ξ t - a) * u + a))..
          (radialRoot h η (polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) t),
          regWeight E C m j (r • polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) * r ^ d) / t) *
        Real.sin ((rhoRoot ha0 ha ho D ξ t - a) * u + a) ^ (d - 1))
      (𝓝[≠] 0)
      (𝓝 (-(1 - u) * h (rimMap o a ξ) * regWeight E C m j (rimMap o a ξ) * Real.sin a ^ (d - 1))) := by
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hρ_slope : Tendsto (fun t => (rhoRoot ha0 ha ho D ξ t - a) / t) (𝓝[≠] 0)
      (𝓝 (-Real.cot a * h (rimMap o a ξ))) :=
    tendsto_rhoRoot_sub_div ha0 ha ho hh hη D ξ
  -- `ρ_u t := (rhoRoot ξ t - a) * u + a → a`
  let ρu : ℝ → ℝ := fun t => (rhoRoot ha0 ha ho D ξ t - a) * u + a
  have hρu_tend : Tendsto ρu (𝓝[≠] 0) (𝓝 a) := by
    have hdiff : Tendsto (fun t => (rhoRoot ha0 ha ho D ξ t - a) / t * t) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hρ_slope.mul ht0
    have hdiff' : Tendsto (fun t => rhoRoot ha0 ha ho D ξ t - a) (𝓝[≠] 0) (𝓝 0) :=
      hdiff.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact div_mul_cancel₀ _ ht)
    simpa [ρu] using (hdiff'.mul_const u).add_const a
  have hXu_tend : Tendsto (fun t => polarPt o ξ (ρu t)) (𝓝[≠] 0) (𝓝 (rimMap o a ξ)) :=
    ((continuous_polarPt o).comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hρu_tend
  -- 1) Limit of `(U_u t - 1) / t → -h (rimMap o a ξ)`:
  have hS_sub : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ ({0}ᶜ : Set _) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hgrad_cont : ContinuousOn (sphericalGrad h) ({0}ᶜ) := by
    have hfd := (contDiffOn_radialZeroExt hh).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact (hdual.comp_contDiffOn hfd).continuousOn
  have hG_tend : Tendsto (fun t => ‖sphericalGrad h (polarPt o ξ (ρu t))‖ ^ 2 + η)
      (𝓝[≠] 0) (𝓝 (‖sphericalGrad h (rimMap o a ξ)‖ ^ 2 + η)) := by
    have hcont_at : ContinuousAt (fun z => ‖sphericalGrad h z‖ ^ 2 + η) (rimMap o a ξ) :=
      ((hgrad_cont.continuousAt (isOpen_compl_singleton.mem_nhds
        (hS_sub (polarPt_mem_unitSphere ho ξ a)))).norm.pow 2).add continuousAt_const
    exact hcont_at.tendsto.comp hXu_tend
  have hU_slope : Tendsto (fun t => (radialRoot h η (polarPt o ξ (ρu t)) t - 1) / t)
      (𝓝[≠] 0) (𝓝 (-h (rimMap o a ξ))) := by
    have hh_t : Tendsto (fun t => -h (polarPt o ξ (ρu t))) (𝓝[≠] 0) (𝓝 (-h (rimMap o a ξ))) :=
      (hh.continuous.continuousAt.tendsto.comp hXu_tend).neg
    have h2 : Tendsto (fun t => -(t * (‖sphericalGrad h (polarPt o ξ (ρu t))‖ ^ 2 + η) /
        (1 + Real.sqrt (1 - t ^ 2 * (‖sphericalGrad h (polarPt o ξ (ρu t))‖ ^ 2 + η)))))
        (𝓝[≠] 0) (𝓝 0) := by
      have ha' : Tendsto (fun t => t * (‖sphericalGrad h (polarPt o ξ (ρu t))‖ ^ 2 + η) /
          (1 + Real.sqrt (1 - t ^ 2 * (‖sphericalGrad h (polarPt o ξ (ρu t))‖ ^ 2 + η))))
          (𝓝[≠] 0) (𝓝 (0 * (‖sphericalGrad h (rimMap o a ξ)‖ ^ 2 + η) /
            (1 + Real.sqrt (1 - 0 ^ 2 * (‖sphericalGrad h (rimMap o a ξ)‖ ^ 2 + η))))) :=
        (ht0.mul hG_tend).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add (Real.continuous_sqrt.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := (1 : ℝ))).sub ((ht0.pow 2).mul hG_tend)))) (by norm_num)
      simpa using ha'.neg
    have hsum := hh_t.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr D.hδ_pos) D.hδ_pos),
      self_mem_nhdsWithin] with t ht ht_ne
    have ht_cc : t ∈ Icc (-D.δ) D.δ := ⟨ht.1.le, ht.2.le⟩
    have ht_ne' : t ≠ 0 := ht_ne
    set X := polarPt o ξ (ρu t)
    set G := ‖sphericalGrad h X‖ ^ 2 + η
    have hdisc : 0 ≤ 1 - t ^ 2 * G := by linarith [D.hdisc X (polarPt_mem_unitSphere ho ξ _) t ht_cc]
    have hden : 0 < 1 + Real.sqrt (1 - t ^ 2 * G) := by linarith [Real.sqrt_nonneg (1 - t ^ 2 * G)]
    have hsq : (Real.sqrt (1 - t ^ 2 * G)) ^ 2 = 1 - t ^ 2 * G := Real.sq_sqrt hdisc
    unfold radialRoot
    dsimp only [G] at hsq hden ⊢
    field_simp [ht_ne', hden.ne']; nlinarith
  -- 2) Limit of `(L_u t - 1) / t → -u * h (rimMap o a ξ)`:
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
    · simp only [q, hρa, ↓reduceIte]; simpa [slope_def_field] using hρ hρa
  have hL_slope : Tendsto (fun t => (Real.cos a / Real.cos (ρu t) - 1) / t)
      (𝓝[≠] 0) (𝓝 (-u * h (rimMap o a ξ))) := by
    have hcos_t : Tendsto (fun t => Real.cos (ρu t)) (𝓝[≠] 0) (𝓝 (Real.cos a)) :=
      Real.continuous_cos.continuousAt.tendsto.comp hρu_tend
    have hq_t : Tendsto (fun t => q (ρu t)) (𝓝[≠] 0) (𝓝 (-Real.sin a)) := hq_cont.comp hρu_tend
    have hnum : Tendsto (fun t => -q (ρu t) * (((rhoRoot ha0 ha ho D ξ t - a) / t) * u) / Real.cos (ρu t))
        (𝓝[≠] 0) (𝓝 (-(-Real.sin a) * ((-Real.cot a * h (rimMap o a ξ)) * u) / Real.cos a)) :=
      ((hq_t.neg).mul (hρ_slope.mul_const u)).div hcos_t hcos_pos.ne'
    have hlim : -(-Real.sin a) * ((-Real.cot a * h (rimMap o a ξ)) * u) / Real.cos a =
        -u * h (rimMap o a ξ) := by
      rw [Real.cot_eq_cos_div_sin]; field_simp [hsin_pos.ne', hcos_pos.ne']
    rw [hlim] at hnum
    refine hnum.congr' ?_
    have hcos_ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Real.cos (ρu t) ≠ 0 := hcos_t.eventually_ne hcos_pos.ne'
    filter_upwards [self_mem_nhdsWithin, hcos_ne] with t ht_ne hcn
    have ht_ne' : t ≠ 0 := ht_ne
    have hq_mul : q (ρu t) * (ρu t - a) = Real.cos (ρu t) - Real.cos a := by
      by_cases hρa : ρu t = a
      · rw [hρa]; simp [q]
      · simp only [q, hρa, ↓reduceIte]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr hρa)
    have hsub_ρu : ρu t - a = (rhoRoot ha0 ha ho D ξ t - a) * u := by dsimp only [ρu]; ring
    rw [hsub_ρu] at hq_mul
    have hcos_sub : Real.cos a - Real.cos (ρu t) = -q (ρu t) * ((rhoRoot ha0 ha ho D ξ t - a) * u) := by
      linarith
    calc -q (ρu t) * ((rhoRoot ha0 ha ho D ξ t - a) / t * u) / Real.cos (ρu t)
        = (-q (ρu t) * ((rhoRoot ha0 ha ho D ξ t - a) * u)) / (Real.cos (ρu t) * t) := by
          field_simp [ht_ne', hcn]
      _ = (Real.cos a - Real.cos (ρu t)) / (Real.cos (ρu t) * t) := by rw [← hcos_sub]
      _ = (Real.cos a / Real.cos (ρu t) - 1) / t := by field_simp [ht_ne', hcn]
  -- 3) Limit of `(U_u t - L_u t) / t → -(1 - u) * h (rimMap o a ξ)`:
  have hlen_slope : Tendsto (fun t =>
      (radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) / t)
      (𝓝[≠] 0) (𝓝 (-(1 - u) * h (rimMap o a ξ))) := by
    have hsub := hU_slope.sub hL_slope
    have hlim : -h (rimMap o a ξ) - -u * h (rimMap o a ξ) = -(1 - u) * h (rimMap o a ξ) := by ring
    rw [hlim] at hsub
    refine hsub.congr fun t => ?_
    ring
  -- 4) Limit of the averaged integral `∫_0^1 w_j(r_v • X_u) * r_v^d dv → w_j(rimMap o a ξ)`:
  have hL_tend : Tendsto (fun t => Real.cos a / Real.cos (ρu t)) (𝓝[≠] 0) (𝓝 1) := by
    have hc := (tendsto_const_nhds (x := Real.cos a)).div
      (Real.continuous_cos.continuousAt.tendsto.comp hρu_tend) hcos_pos.ne'
    rw [div_self hcos_pos.ne'] at hc
    exact hc.congr fun _ => rfl
  have hU_tend : Tendsto (fun t => radialRoot h η (polarPt o ξ (ρu t)) t) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := (hU_slope.mul ht0).add_const 1
    simp only [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht_ne
    have ht_ne' : t ≠ 0 := ht_ne
    field_simp [ht_ne']; ring
  obtain ⟨Mw, hMw⟩ := exists_norm_bound_on_compact (isCompact_closedBall 0 (1 + ε))
    (regWeight_continuousOn_closedBall hε hmSmooth hmPos j)
  have havg_tend : Tendsto (fun t => ∫ v in (0 : ℝ)..1,
      regWeight E C m j
        (((radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
          Real.cos a / Real.cos (ρu t)) • polarPt o ξ (ρu t)) *
        ((radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
          Real.cos a / Real.cos (ρu t)) ^ d)
      (𝓝[≠] 0) (𝓝 (regWeight E C m j (rimMap o a ξ))) := by
    have hlim_eq : regWeight E C m j (rimMap o a ξ) =
        ∫ _v in (0 : ℝ)..1, regWeight E C m j (rimMap o a ξ) := by simp
    rw [hlim_eq]
    have hL_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Real.cos a / Real.cos (ρu t) ∈ Ioo (0 : ℝ) (1 + ε) :=
      hL_tend.eventually (Ioo_mem_nhds zero_lt_one (by linarith))
    have hU_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), radialRoot h η (polarPt o ξ (ρu t)) t ∈ Ioo (0 : ℝ) (1 + ε) :=
      hU_tend.eventually (Ioo_mem_nhds zero_lt_one (by linarith))
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => max Mw 0 * (1 + ε) ^ d) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hL_ev, hU_ev] with t hLt hUt
      have hcont_v : ContinuousOn (fun v : ℝ =>
          regWeight E C m j
            (((radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
              Real.cos a / Real.cos (ρu t)) • polarPt o ξ (ρu t)) *
            ((radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
              Real.cos a / Real.cos (ρu t)) ^ d) (Icc (0 : ℝ) 1) := by
        have hrm : ContinuousOn (fun v : ℝ =>
            (radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
              Real.cos a / Real.cos (ρu t)) (Icc (0 : ℝ) 1) :=
          ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
        have hmaps : MapsTo (fun v : ℝ =>
            ((radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
              Real.cos a / Real.cos (ρu t)) • polarPt o ξ (ρu t))
            (Icc (0 : ℝ) 1) (Metric.closedBall 0 (1 + ε)) := fun v hv => by
          have hXn : ‖polarPt o ξ (ρu t)‖ = 1 := by simpa [unitSphere] using polarPt_mem_unitSphere ho ξ _
          have hr_pos : 0 < (radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
              Real.cos a / Real.cos (ρu t) := by
            have hconv : (radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
                Real.cos a / Real.cos (ρu t) = (1 - v) * (Real.cos a / Real.cos (ρu t)) +
                  v * radialRoot h η (polarPt o ξ (ρu t)) t := by ring
            rw [hconv]
            rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
            · simp [hLt.1]
            · linarith [mul_nonneg (sub_nonneg.mpr hv.2) hLt.1.le, mul_pos hv_pos hUt.1]
          have hr_hi : (radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
              Real.cos a / Real.cos (ρu t) ≤ 1 + ε := by
            have hconv : (radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
                Real.cos a / Real.cos (ρu t) = (1 - v) * (Real.cos a / Real.cos (ρu t)) +
                  v * radialRoot h η (polarPt o ξ (ρu t)) t := by ring
            rw [hconv]
            have h1 := mul_le_mul_of_nonneg_left hLt.2.le (sub_nonneg.mpr hv.2)
            have h2 := mul_le_mul_of_nonneg_left hUt.2.le hv.1
            linarith
          simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, hXn, mul_one]
          rwa [Real.norm_of_nonneg hr_pos.le]
        exact ((regWeight_continuousOn_closedBall hε hmSmooth hmPos j).comp
          (hrm.smul continuousOn_const) hmaps).mul (hrm.pow d)
      exact (hcont_v.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl)
    · filter_upwards [hL_ev, hU_ev] with t hLt hUt
      refine Eventually.of_forall fun v hv => ?_
      rw [uIoc_of_le zero_le_one] at hv
      have hXn : ‖polarPt o ξ (ρu t)‖ = 1 := by simpa [unitSphere] using polarPt_mem_unitSphere ho ξ _
      set rv := (radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
        Real.cos a / Real.cos (ρu t)
      have hr_pos : 0 < rv := by dsimp only [rv]; nlinarith [hLt.1, hUt.1, hv.1, hv.2]
      have hr_hi : rv ≤ 1 + ε := by dsimp only [rv]; nlinarith [hLt.2, hUt.2, hv.1, hv.2]
      have hmem : rv • polarPt o ξ (ρu t) ∈ Metric.closedBall 0 (1 + ε) := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, hXn, mul_one]
        rwa [Real.norm_of_nonneg hr_pos.le]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le d)]
      exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hMw _ hmem : |regWeight E C m j _| ≤ Mw).trans (le_max_left _ _))
        (pow_le_pow_left₀ hr_pos.le hr_hi d) (pow_nonneg hr_pos.le d) (le_max_right _ _)
    · refine Eventually.of_forall fun v _hv => ?_
      have hrv_tend : Tendsto (fun t =>
          (radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
            Real.cos a / Real.cos (ρu t)) (𝓝[≠] 0) (𝓝 1) := by
        simpa using ((hU_tend.sub hL_tend).mul_const v).add hL_tend
      have hpt_tend : Tendsto (fun t =>
          ((radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t)) * v +
            Real.cos a / Real.cos (ρu t)) • polarPt o ξ (ρu t))
          (𝓝[≠] 0) (𝓝 (rimMap o a ξ)) := by
        simpa using hrv_tend.smul hXu_tend
      have hrim_in : rimMap o a ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (1 + ε) := by
        have hXn : ‖rimMap o a ξ‖ = 1 := by
          rw [← polarPt_eq_rimMap]; simpa [unitSphere] using polarPt_mem_unitSphere ho ξ a
        simp [Metric.mem_ball, dist_zero_right, hXn, hε0]
      have hw_at : ContinuousAt (regWeight E C m j) (rimMap o a ξ) :=
        (regWeight_continuousOn_closedBall hε hmSmooth hmPos j).continuousAt
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hrim_in) Metric.ball_subset_closedBall)
      simpa using (hw_at.tendsto.comp hpt_tend).mul (hrv_tend.pow d)
  -- 5) Multiply `(U_u - L_u) / t`, `∫_0^1 (...) dv`, and `sin(ρu t)^(d-1)`:
  have hsin_tend : Tendsto (fun t => Real.sin (ρu t) ^ (d - 1)) (𝓝[≠] 0) (𝓝 (Real.sin a ^ (d - 1))) :=
    ((Real.continuous_sin.pow (d - 1)).continuousAt.tendsto).comp hρu_tend
  have hprod := (hlen_slope.mul havg_tend).mul hsin_tend
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht_ne
  have hsm := intervalIntegral.smul_integral_comp_mul_add
    (f := fun r => regWeight E C m j (r • polarPt o ξ (ρu t)) * r ^ d)
    (a := (0 : ℝ)) (b := 1)
    (radialRoot h η (polarPt o ξ (ρu t)) t - Real.cos a / Real.cos (ρu t))
    (Real.cos a / Real.cos (ρu t))
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hsm
  rw [← hsm]
  ring

/-- Piece 2 (rim sliver) limit:
    `(1 / t^2) * ∫ ξ, (∫ ρ in a..(rhoRoot ξ t), Ψ ξ ρ t * sin ρ ^ (d - 1)) ∂μ
      → (1/2) * cot(a) * ∫_{∂B(o, a)} w_j * h^2 dA`. -/
lemma piece2_second_order_tendsto {d : ℕ}
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hε0 : 0 < ε) (hε : ε ≤ ε₀)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h)
    {η : ℝ} (hη : 0 < η)
    (D : PolarBBLData o a ε h η) :
    Tendsto (fun t =>
      (∫ ξ, (∫ ρ in a..(rhoRoot ha0 ha ho D ξ t),
        (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))
        ∂(subspaceVolume (orthoSubspace o)).toSphere) / t ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * Real.cot a *
        ∫ X in sphericalCapRim o a, regWeight E C m j X * (h X) ^ 2 ∂(rimMeasure d o a))) := by
  let μ := (subspaceVolume (orthoSubspace o)).toSphere
  have : (subspaceVolume (orthoSubspace o)).IsAddHaarMeasure :=
    subspaceVolume_isAddHaarMeasure (orthoSubspace o)
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hS_comp : IsCompact (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := isCompact_sphere 0 1
  have hS_sub : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ ({0}ᶜ : Set _) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hS_ball : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ Metric.closedBall 0 (1 + ε) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    simp [Metric.mem_closedBall, dist_zero_right, hXn, hε0.le]
  have hgrad_cont : ContinuousOn (sphericalGrad h) ({0}ᶜ) := by
    have hfd := (contDiffOn_radialZeroExt hh).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact (hdual.comp_contDiffOn hfd).continuousOn
  obtain ⟨C_ρ, hC_ρ_pos, hlip⟩ := exists_rhoRoot_lip ha0 ha ho hh hη D
  obtain ⟨Mh, hMh⟩ := exists_norm_bound_on_compact hS_comp hh.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ := exists_norm_bound_on_compact hS_comp (hgrad_cont.mono hS_sub)
  obtain ⟨Mw, hMw⟩ := exists_norm_bound_on_compact (isCompact_closedBall 0 (1 + ε))
    (regWeight_continuousOn_closedBall hε hmSmooth hmPos j)
  let M_h := max Mh 0
  let M_g := (max Mg 0) ^ 2 + η
  let K_Δ := M_h + D.δ * M_g
  have hK_nn : 0 ≤ K_Δ := add_nonneg (le_max_right Mh 0) (mul_nonneg D.hδ_pos.le (by dsimp only [M_g]; positivity))
  have hΔ_bound : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ∀ t ∈ Icc (-D.δ) D.δ,
      |radialRoot h η X t - 1| ≤ K_Δ * |t| := fun X hX t ht => by
    set A := t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η)
    have hA_nn : 0 ≤ A := by positivity
    have hA_le : A ≤ 1 / 4 := D.hdisc X hX t ht
    have h1mA : 0 ≤ 1 - A := by linarith
    have hrt_ge : 1 - A ≤ Real.sqrt (1 - A) := by
      have hle : (1 - A) ^ 2 ≤ 1 - A := by nlinarith
      calc 1 - A = Real.sqrt ((1 - A) ^ 2) := (Real.sqrt_sq h1mA).symm
        _ ≤ Real.sqrt (1 - A) := Real.sqrt_le_sqrt hle
    have hrt_le : Real.sqrt (1 - A) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have htsq : t ^ 2 ≤ D.δ * |t| := by
      rw [← sq_abs t, sq]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ht) (abs_nonneg _)
    have hgn : ‖sphericalGrad h X‖ ^ 2 + η ≤ M_g := by
      have h1 : ‖sphericalGrad h X‖ ≤ max Mg 0 := (hMg X hX).trans (le_max_left _ _)
      dsimp only [M_g]; nlinarith [norm_nonneg (sphericalGrad h X)]
    have hA_bd : A ≤ D.δ * M_g * |t| := by
      have := mul_le_mul htsq hgn (by positivity) (mul_nonneg D.hδ_pos.le (abs_nonneg _))
      linarith
    have hth : |-t * h X| ≤ M_h * |t| := by
      rw [abs_mul, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right ((by simpa [Real.norm_eq_abs] using hMh X hX : |h X| ≤ Mh).trans (le_max_left _ _)) (abs_nonneg _)
    have hsq_abs : |Real.sqrt (1 - A) - 1| ≤ A := by rw [abs_le]; constructor <;> linarith
    unfold radialRoot
    have hrew : -t * h X + Real.sqrt (1 - A) - 1 = (-t * h X) + (Real.sqrt (1 - A) - 1) := by ring
    rw [hrew]
    calc |(-t * h X) + (Real.sqrt (1 - A) - 1)| ≤ |-t * h X| + |Real.sqrt (1 - A) - 1| := abs_add_le _ _
      _ ≤ M_h * |t| + D.δ * M_g * |t| := add_le_add hth (hsq_abs.trans hA_bd)
      _ = K_Δ * |t| := by dsimp only [K_Δ]; ring
  -- Choose `δ_sm > 0` so `ρ ∈ [a/2, (a + π/2)/2]` and `cos a / cos ρ ≤ 1 + ε` for `|t| < δ_sm`.
  let ρ_hi := (a + Real.pi / 2) / 2
  have hρ_hi_gt : a < ρ_hi := by dsimp only [ρ_hi]; linarith
  have hρ_hi_lt : ρ_hi < Real.pi / 2 := by dsimp only [ρ_hi]; linarith
  have hρ_hi_pos : 0 < ρ_hi := by linarith
  have hcos_hi_pos : 0 < Real.cos ρ_hi := Real.cos_pos_of_mem_Ioo ⟨by linarith, hρ_hi_lt⟩
  let C_L := C_ρ / Real.cos ρ_hi
  let δ_sm := min D.δ (min ((Real.pi / 2 - a) / (2 * C_ρ)) (ε / (2 * C_L)))
  have hδ_sm_pos : 0 < δ_sm :=
    lt_min D.hδ_pos (lt_min (div_pos (by linarith) (by positivity)) (div_pos hε0 (by positivity)))
  -- Uniform bound on `|(Ψ ξ ρ_u t / t) * sin(ρ_u)^(d-1)|` for `|t| < δ_sm`, `t ≠ 0`, `u ∈ [0, 1]`:
  let M_in : ℝ := (K_Δ + C_L) * (max Mw 0 * (1 + ε) ^ d)
  have h_in_bound : ∀ (ξ : Metric.sphere (0 : orthoSubspace o) 1) (t : ℝ),
      t ∈ Ioo (-δ_sm) δ_sm → t ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1,
      |((∫ r in (Real.cos a / Real.cos ((rhoRoot ha0 ha ho D ξ t - a) * u + a))..
          (radialRoot h η (polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) t),
          regWeight E C m j (r • polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) * r ^ d) / t) *
        Real.sin ((rhoRoot ha0 ha ho D ξ t - a) * u + a) ^ (d - 1)| ≤ M_in := by
    intro ξ t ht ht_ne u hu
    have ht_cc : t ∈ Icc (-D.δ) D.δ :=
      ⟨(neg_le_neg (min_le_left _ _)).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have ht_abs : |t| < δ_sm := abs_lt.mpr ht
    have hδρ_le : |rhoRoot ha0 ha ho D ξ t - a| ≤ C_ρ * |t| := hlip ξ t ht_cc
    set ρu := (rhoRoot ha0 ha ho D ξ t - a) * u + a
    have hρu_dist : |ρu - a| ≤ C_ρ * |t| := by
      have h1 : ρu - a = (rhoRoot ha0 ha ho D ξ t - a) * u := by dsimp only [ρu]; ring
      rw [h1, abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)).trans (by rw [mul_one]; exact hδρ_le)
    have hρu_lo : a / 2 < ρu := by
      have hspec := rhoRoot_spec ha0 ha ho D ξ ht_cc
      have hconv : ρu = (1 - u) * a + u * rhoRoot ha0 ha ho D ξ t := by dsimp only [ρu]; ring
      rw [hconv]
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · linarith
      · linarith [mul_nonneg (sub_nonneg.mpr hu.2) (by linarith : (0 : ℝ) ≤ a - a / 2),
          mul_pos hu_pos (by linarith [hspec.1.1] : (0 : ℝ) < rhoRoot ha0 ha ho D ξ t - a / 2)]
    have hρu_hi : ρu ≤ ρ_hi := by
      have h1 : |t| ≤ (Real.pi / 2 - a) / (2 * C_ρ) :=
        ht_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : C_ρ * |t| ≤ (Real.pi / 2 - a) / 2 := by
        have := mul_le_mul_of_nonneg_left h1 hC_ρ_pos.le
        have heq : C_ρ * ((Real.pi / 2 - a) / (2 * C_ρ)) = (Real.pi / 2 - a) / 2 := by field_simp [hC_ρ_pos.ne']
        linarith
      dsimp only [ρ_hi]; linarith [(abs_le.mp hρu_dist).2]
    have hcos_ge : Real.cos ρ_hi ≤ Real.cos ρu :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hρ_hi_pos.le, by linarith⟩ hρu_hi
    have hcos_ρu_pos : 0 < Real.cos ρu := lt_of_lt_of_le hcos_hi_pos hcos_ge
    have hL_diff : |Real.cos a / Real.cos ρu - 1| ≤ C_L * |t| := by
      have heq : Real.cos a / Real.cos ρu - 1 = (Real.cos a - Real.cos ρu) / Real.cos ρu := by
        field_simp [hcos_ρu_pos.ne']
      rw [heq, abs_div, abs_of_pos hcos_ρu_pos]
      have hcos_lip : |Real.cos a - Real.cos ρu| ≤ |ρu - a| := by
        have h1 := Real.lipschitzWith_cos.dist_le_mul a ρu
        simpa [Real.dist_eq, abs_sub_comm] using h1
      calc |Real.cos a - Real.cos ρu| / Real.cos ρu
          ≤ (C_ρ * |t|) / Real.cos ρ_hi :=
            div_le_div₀ (by positivity) (hcos_lip.trans hρu_dist) hcos_hi_pos hcos_ge
        _ = C_L * |t| := by dsimp only [C_L]; ring
    have hL_hi : Real.cos a / Real.cos ρu ≤ 1 + ε := by
      have h1 : |t| ≤ ε / (2 * C_L) := ht_abs.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : C_L * |t| ≤ ε / 2 := by
        have hCL_pos : 0 < C_L := div_pos hC_ρ_pos hcos_hi_pos
        have := mul_le_mul_of_nonneg_left h1 hCL_pos.le
        have heq : C_L * (ε / (2 * C_L)) = ε / 2 := by field_simp [hCL_pos.ne']
        linarith
      linarith [(abs_le.mp hL_diff).2]
    have hL_pos : 0 < Real.cos a / Real.cos ρu := div_pos hcos_pos hcos_ρu_pos
    have hU_pos : 0 < radialRoot h η (polarPt o ξ ρu) t := by
      linarith [D.hr_lo (polarPt o ξ ρu) (polarPt_mem_unitSphere ho ξ ρu) t ht_cc, hcos_pos]
    have hU_hi : radialRoot h η (polarPt o ξ ρu) t ≤ 1 + ε :=
      (D.hr_hi (polarPt o ξ ρu) (polarPt_mem_unitSphere ho ξ ρu) t ht_cc).le.trans (by linarith)
    have hU_diff : |radialRoot h η (polarPt o ξ ρu) t - 1| ≤ K_Δ * |t| :=
      hΔ_bound (polarPt o ξ ρu) (polarPt_mem_unitSphere ho ξ ρu) t ht_cc
    have hUL_diff : |radialRoot h η (polarPt o ξ ρu) t - Real.cos a / Real.cos ρu| ≤ (K_Δ + C_L) * |t| := by
      have hrew : radialRoot h η (polarPt o ξ ρu) t - Real.cos a / Real.cos ρu =
          (radialRoot h η (polarPt o ξ ρu) t - 1) - (Real.cos a / Real.cos ρu - 1) := by ring
      rw [hrew]
      calc _ ≤ |radialRoot h η (polarPt o ξ ρu) t - 1| + |Real.cos a / Real.cos ρu - 1| := abs_sub _ _
        _ ≤ K_Δ * |t| + C_L * |t| := add_le_add hU_diff hL_diff
        _ = (K_Δ + C_L) * |t| := by ring
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := max Mw 0 * (1 + ε) ^ d)
      (f := fun r => regWeight E C m j (r • polarPt o ξ ρu) * r ^ d)
      (a := Real.cos a / Real.cos ρu) (b := radialRoot h η (polarPt o ξ ρu) t) fun r hr => by
        have hru := uIoc_subset_uIcc hr
        rw [mem_uIcc] at hru
        have hr_pos : 0 < r := by rcases hru with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have hr_hi : r ≤ 1 + ε := by rcases hru with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
        have hXn : ‖polarPt o ξ ρu‖ = 1 := by simpa [unitSphere] using polarPt_mem_unitSphere ho ξ ρu
        have hmem : r • polarPt o ξ ρu ∈ Metric.closedBall 0 (1 + ε) := by
          simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, hXn, mul_one]
          rwa [Real.norm_of_nonneg hr_pos.le]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le d)]
        exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hMw _ hmem : |regWeight E C m j _| ≤ Mw).trans (le_max_left _ _))
          (pow_le_pow_left₀ hr_pos.le hr_hi d) (pow_nonneg hr_pos.le d) (le_max_right _ _)
    have hsin_le1 : |Real.sin ρu ^ (d - 1)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one ρu)
    rw [abs_mul, abs_div]
    calc |∫ r in (Real.cos a / Real.cos ρu)..(radialRoot h η (polarPt o ξ ρu) t),
            regWeight E C m j (r • polarPt o ξ ρu) * r ^ d| / |t| * |Real.sin ρu ^ (d - 1)|
        ≤ (max Mw 0 * (1 + ε) ^ d * ((K_Δ + C_L) * |t|) / |t|) * 1 := by
          refine mul_le_mul ?_ hsin_le1 (abs_nonneg _) (by positivity)
          refine div_le_div_of_nonneg_right ?_ (abs_nonneg t)
          calc |∫ r in (Real.cos a / Real.cos ρu)..(radialRoot h η (polarPt o ξ ρu) t),
                  regWeight E C m j (r • polarPt o ξ ρu) * r ^ d|
              ≤ max Mw 0 * (1 + ε) ^ d * |radialRoot h η (polarPt o ξ ρu) t - Real.cos a / Real.cos ρu| := by
                simpa [Real.norm_eq_abs] using hbd
            _ ≤ max Mw 0 * (1 + ε) ^ d * ((K_Δ + C_L) * |t|) :=
                mul_le_mul_of_nonneg_left hUL_diff (by positivity)
      _ = M_in := by
          have hta : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
          dsimp only [M_in]; field_simp [hta]
  -- Apply dominated convergence over `μ` to the outer `ξ`-integral!
  let F_out : ℝ → Metric.sphere (0 : orthoSubspace o) 1 → ℝ := fun t ξ =>
    (∫ ρ in a..(rhoRoot ha0 ha ho D ξ t),
      (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
        regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) / t ^ 2
  let L_out : Metric.sphere (0 : orthoSubspace o) 1 → ℝ := fun ξ =>
    (1 / 2 : ℝ) * Real.cot a * (regWeight E C m j (rimMap o a ξ) * (h (rimMap o a ξ)) ^ 2) *
      Real.sin a ^ (d - 1)
  have houter_dom : Tendsto (fun t => ∫ ξ, F_out t ξ ∂μ) (𝓝[≠] 0) (𝓝 (∫ ξ, L_out ξ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C_ρ * M_in) ?_ ?_
      (integrable_const (C_ρ * M_in)) ?_
    · -- Continuity (hence AEStronglyMeasurable) of `ξ ↦ F_out t ξ` for `|t| < δ_sm`:
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ_sm_pos) hδ_sm_pos)] with t ht
      have ht_cc : t ∈ Icc (-D.δ) D.δ :=
        ⟨(neg_le_neg (min_le_left _ _)).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
      have hρ_cont : Continuous (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
          rhoRoot ha0 ha ho D ξ t) := continuous_rhoRoot ha0 ha ho hh D ht_cc
      -- Rewrite `F_out t ξ` using `smul_integral_comp_mul_add` twice (in `u ∈ [0, 1]` and `v ∈ [0, 1]`)!
      have hcont_F : Continuous (F_out t) := by
        let ρf : Metric.sphere (0 : orthoSubspace o) 1 × ℝ → ℝ :=
          fun p => (rhoRoot ha0 ha ho D p.1 t - a) * p.2 + a
        have hF_eq : F_out t = fun ξ =>
            ((rhoRoot ha0 ha ho D ξ t - a) *
              ∫ u in (0 : ℝ)..1,
                (∫ r in (Real.cos a / Real.cos (ρf (ξ, u)))..(radialRoot h η (polarPt o ξ (ρf (ξ, u))) t),
                  regWeight E C m j (r • polarPt o ξ (ρf (ξ, u))) * r ^ d) *
                Real.sin (ρf (ξ, u)) ^ (d - 1)) / t ^ 2 := by
          ext ξ; dsimp only [F_out]; congr 1
          have hsm1 := intervalIntegral.smul_integral_comp_mul_add
            (f := fun ρ => (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
              regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))
            (a := (0 : ℝ)) (b := 1) (rhoRoot ha0 ha ho D ξ t - a) a
          simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hsm1
          exact hsm1.symm
        rw [hF_eq]
        have hρf_cont : Continuous ρf :=
          ((hρ_cont.comp continuous_fst).sub continuous_const).mul continuous_snd |>.add continuous_const
        have hρf_mem : ∀ p ∈ (univ : Set (Metric.sphere (0 : orthoSubspace o) 1)) ×ˢ Icc (0 : ℝ) 1,
            ρf p ∈ Ico (0 : ℝ) (Real.pi / 2) ∧ Real.cos a / Real.cos (ρf p) ∈ Ioc (0 : ℝ) (1 + ε) := by
          rintro ⟨ξ, u⟩ ⟨_, hu⟩
          have ht_abs : |t| < δ_sm := abs_lt.mpr ht
          have hspec := rhoRoot_spec ha0 ha ho D ξ ht_cc
          have hρu_lo : a / 2 < ρf (ξ, u) := by
            have hconv : ρf (ξ, u) = (1 - u) * a + u * rhoRoot ha0 ha ho D ξ t := by dsimp only [ρf]; ring
            rw [hconv]
            rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
            · linarith
            · linarith [mul_nonneg (sub_nonneg.mpr hu.2) (by linarith : (0 : ℝ) ≤ a - a / 2),
                mul_pos hu_pos (by linarith [hspec.1.1] : (0 : ℝ) < rhoRoot ha0 ha ho D ξ t - a / 2)]
          have hρu_dist : |ρf (ξ, u) - a| ≤ C_ρ * |t| := by
            have h1 : ρf (ξ, u) - a = (rhoRoot ha0 ha ho D ξ t - a) * u := by dsimp only [ρf]; ring
            rw [h1, abs_mul, abs_of_nonneg hu.1]
            exact (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)).trans (by rw [mul_one]; exact hlip ξ t ht_cc)
          have hρu_hi : ρf (ξ, u) ≤ ρ_hi := by
            have h1 : |t| ≤ (Real.pi / 2 - a) / (2 * C_ρ) :=
              ht_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
            have h2 : C_ρ * |t| ≤ (Real.pi / 2 - a) / 2 := by
              have := mul_le_mul_of_nonneg_left h1 hC_ρ_pos.le
              have heq : C_ρ * ((Real.pi / 2 - a) / (2 * C_ρ)) = (Real.pi / 2 - a) / 2 := by field_simp [hC_ρ_pos.ne']
              linarith
            dsimp only [ρ_hi]; linarith [(abs_le.mp hρu_dist).2]
          have hcos_ge : Real.cos ρ_hi ≤ Real.cos (ρf (ξ, u)) :=
            Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hρ_hi_pos.le, by linarith⟩ hρu_hi
          have hcos_p : 0 < Real.cos (ρf (ξ, u)) := lt_of_lt_of_le hcos_hi_pos hcos_ge
          have hL_diff : |Real.cos a / Real.cos (ρf (ξ, u)) - 1| ≤ C_L * |t| := by
            have heq : Real.cos a / Real.cos (ρf (ξ, u)) - 1 = (Real.cos a - Real.cos (ρf (ξ, u))) / Real.cos (ρf (ξ, u)) := by
              field_simp [hcos_p.ne']
            rw [heq, abs_div, abs_of_pos hcos_p]
            have hcos_lip : |Real.cos a - Real.cos (ρf (ξ, u))| ≤ |ρf (ξ, u) - a| := by
              simpa [Real.dist_eq, abs_sub_comm] using Real.lipschitzWith_cos.dist_le_mul a (ρf (ξ, u))
            calc _ ≤ (C_ρ * |t|) / Real.cos ρ_hi :=
                  div_le_div₀ (by positivity) (hcos_lip.trans hρu_dist) hcos_hi_pos hcos_ge
              _ = C_L * |t| := by dsimp only [C_L]; ring
          have hL_lt : Real.cos a / Real.cos (ρf (ξ, u)) < 1 + ε := by
            have h1 : |t| < ε / (2 * C_L) := ht_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
            have hCL_pos : 0 < C_L := div_pos hC_ρ_pos hcos_hi_pos
            have h2 : C_L * |t| < ε / 2 := by
              have := mul_lt_mul_of_pos_left h1 hCL_pos
              have heq : C_L * (ε / (2 * C_L)) = ε / 2 := by field_simp [hCL_pos.ne']
              linarith
            linarith [(abs_le.mp hL_diff).2]
          exact ⟨⟨by linarith, by linarith⟩, ⟨div_pos hcos_pos hcos_p, hL_lt.le⟩⟩
        have hrad_c := continuousOn_polarRadial_param ha0 ha hε0 hε ho E C hmSmooth hmPos j hh D ht_cc
          continuousOn_fst hρf_cont.continuousOn hρf_mem
        have hmid_c : ContinuousOn (fun p : Metric.sphere (0 : orthoSubspace o) 1 × ℝ =>
            (∫ r in (Real.cos a / Real.cos (ρf p))..(radialRoot h η (polarPt o p.1 (ρf p)) t),
              regWeight E C m j (r • polarPt o p.1 (ρf p)) * r ^ d) *
            Real.sin (ρf p) ^ (d - 1)) (univ ×ˢ Icc (0 : ℝ) 1) :=
          hrad_c.mul ((Real.continuous_sin.comp hρf_cont).pow (d - 1)).continuousOn
        rw [← continuousOn_univ]
        exact ((hρ_cont.continuousOn.sub continuousOn_const).mul
          (continuousOn_intervalIntegral_01 hmid_c)).div_const (t ^ 2)
      exact hcont_F.aestronglyMeasurable
    · -- Uniform bound `‖F_out t ξ‖ ≤ C_ρ * M_in`:
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ_sm_pos) hδ_sm_pos),
        self_mem_nhdsWithin] with t ht ht_ne
      have ht_cc : t ∈ Icc (-D.δ) D.δ :=
        ⟨(neg_le_neg (min_le_left _ _)).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
      have ht_ne' : t ≠ 0 := ht_ne
      refine Eventually.of_forall fun ξ => ?_
      have hsm := intervalIntegral.smul_integral_comp_mul_add
        (f := fun ρ => (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))
        (a := (0 : ℝ)) (b := 1) (rhoRoot ha0 ha ho D ξ t - a) a
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hsm
      have hrew : F_out t ξ = ((rhoRoot ha0 ha ho D ξ t - a) / t) *
          ∫ u in (0 : ℝ)..1,
            ((∫ r in (Real.cos a / Real.cos ((rhoRoot ha0 ha ho D ξ t - a) * u + a))..
                (radialRoot h η (polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) t),
                regWeight E C m j (r • polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) * r ^ d) / t) *
              Real.sin ((rhoRoot ha0 ha ho D ξ t - a) * u + a) ^ (d - 1) := by
        dsimp only [F_out]
        rw [← hsm]
        have hpull : (∫ u in (0 : ℝ)..1,
            ((∫ r in (Real.cos a / Real.cos ((rhoRoot ha0 ha ho D ξ t - a) * u + a))..
                (radialRoot h η (polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) t),
                regWeight E C m j (r • polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) * r ^ d) / t) *
              Real.sin ((rhoRoot ha0 ha ho D ξ t - a) * u + a) ^ (d - 1)) =
            (∫ u in (0 : ℝ)..1,
              (∫ r in (Real.cos a / Real.cos ((rhoRoot ha0 ha ho D ξ t - a) * u + a))..
                (radialRoot h η (polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) t),
                regWeight E C m j (r • polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) * r ^ d) *
              Real.sin ((rhoRoot ha0 ha ho D ξ t - a) * u + a) ^ (d - 1)) / t := by
          rw [← intervalIntegral.integral_div]
          refine intervalIntegral.integral_congr fun u _ => by ring
        rw [hpull]; field_simp [ht_ne']
      rw [Real.norm_eq_abs, hrew, abs_mul]
      have h1 : |(rhoRoot ha0 ha ho D ξ t - a) / t| ≤ C_ρ := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr ht_ne')]
        exact hlip ξ t ht_cc
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_in)
        (f := fun u =>
          ((∫ r in (Real.cos a / Real.cos ((rhoRoot ha0 ha ho D ξ t - a) * u + a))..
              (radialRoot h η (polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) t),
              regWeight E C m j (r • polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) * r ^ d) / t) *
            Real.sin ((rhoRoot ha0 ha ho D ξ t - a) * u + a) ^ (d - 1))
        (a := (0 : ℝ)) (b := 1) fun u hu => by
          rw [uIoc_of_le zero_le_one] at hu
          rw [Real.norm_eq_abs]
          exact h_in_bound ξ t ht ht_ne' u ⟨hu.1.le, hu.2⟩
      simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h2
      exact mul_le_mul h1 h2 (abs_nonneg _) hC_ρ_pos.le
    · -- Pointwise limit `F_out t ξ → L_out ξ` for every `ξ`:
      refine Eventually.of_forall fun ξ => ?_
      have hρ_slope := tendsto_rhoRoot_sub_div ha0 ha ho hh hη D ξ
      have h_int_u : Tendsto (fun t => ∫ u in (0 : ℝ)..1,
          ((∫ r in (Real.cos a / Real.cos ((rhoRoot ha0 ha ho D ξ t - a) * u + a))..
              (radialRoot h η (polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) t),
              regWeight E C m j (r • polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) * r ^ d) / t) *
            Real.sin ((rhoRoot ha0 ha ho D ξ t - a) * u + a) ^ (d - 1))
          (𝓝[≠] 0)
          (𝓝 (∫ u in (0 : ℝ)..1,
            -(1 - u) * h (rimMap o a ξ) * regWeight E C m j (rimMap o a ξ) * Real.sin a ^ (d - 1))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => M_in) ?_ ?_ intervalIntegrable_const ?_
        · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ_sm_pos) hδ_sm_pos)] with t ht
          have ht_cc : t ∈ Icc (-D.δ) D.δ :=
            ⟨(neg_le_neg (min_le_left _ _)).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
          have ht_abs : |t| < δ_sm := abs_lt.mpr ht
          -- Continuity in `u ∈ [0, 1]` by rewriting inner integral with `smul_integral_comp_mul_add`:
          have hcont_u : ContinuousOn (fun u : ℝ =>
              ((∫ r in (Real.cos a / Real.cos ((rhoRoot ha0 ha ho D ξ t - a) * u + a))..
                  (radialRoot h η (polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) t),
                  regWeight E C m j (r • polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) * r ^ d) / t) *
                Real.sin ((rhoRoot ha0 ha ho D ξ t - a) * u + a) ^ (d - 1)) (Icc (0 : ℝ) 1) := by
            let ρu : ℝ → ℝ := fun u => (rhoRoot ha0 ha ho D ξ t - a) * u + a
            have hρu_c : Continuous ρu := (continuous_const.mul continuous_id).add continuous_const
            have hρu_m : ∀ u ∈ Icc (0 : ℝ) 1,
                ρu u ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ Real.cos a / Real.cos (ρu u) ∈ Ioo (0 : ℝ) (1 + ε) := fun u hu => by
              have hspec := rhoRoot_spec ha0 ha ho D ξ ht_cc
              have hρu_lo : a / 2 < ρu u := by
                have hconv : ρu u = (1 - u) * a + u * rhoRoot ha0 ha ho D ξ t := by dsimp only [ρu]; ring
                rw [hconv]
                rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
                · linarith
                · linarith [mul_nonneg (sub_nonneg.mpr hu.2) (by linarith : (0 : ℝ) ≤ a - a / 2),
                    mul_pos hu_pos (by linarith [hspec.1.1] : (0 : ℝ) < rhoRoot ha0 ha ho D ξ t - a / 2)]
              have hρu_dist : |ρu u - a| ≤ C_ρ * |t| := by
                have h1 : ρu u - a = (rhoRoot ha0 ha ho D ξ t - a) * u := by dsimp only [ρu]; ring
                rw [h1, abs_mul, abs_of_nonneg hu.1]
                exact (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)).trans (by rw [mul_one]; exact hlip ξ t ht_cc)
              have hρu_hi : ρu u ≤ ρ_hi := by
                have h1 : |t| ≤ (Real.pi / 2 - a) / (2 * C_ρ) :=
                  ht_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
                have h2 : C_ρ * |t| ≤ (Real.pi / 2 - a) / 2 := by
                  have := mul_le_mul_of_nonneg_left h1 hC_ρ_pos.le
                  have heq : C_ρ * ((Real.pi / 2 - a) / (2 * C_ρ)) = (Real.pi / 2 - a) / 2 := by field_simp [hC_ρ_pos.ne']
                  linarith
                dsimp only [ρ_hi]; linarith [(abs_le.mp hρu_dist).2]
              have hcos_ge : Real.cos ρ_hi ≤ Real.cos (ρu u) :=
                Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hρ_hi_pos.le, by linarith⟩ hρu_hi
              have hcos_p : 0 < Real.cos (ρu u) := lt_of_lt_of_le hcos_hi_pos hcos_ge
              have hL_diff : |Real.cos a / Real.cos (ρu u) - 1| ≤ C_L * |t| := by
                have heq : Real.cos a / Real.cos (ρu u) - 1 = (Real.cos a - Real.cos (ρu u)) / Real.cos (ρu u) := by
                  field_simp [hcos_p.ne']
                rw [heq, abs_div, abs_of_pos hcos_p]
                have hcos_lip : |Real.cos a - Real.cos (ρu u)| ≤ |ρu u - a| := by
                  simpa [Real.dist_eq, abs_sub_comm] using Real.lipschitzWith_cos.dist_le_mul a (ρu u)
                calc _ ≤ (C_ρ * |t|) / Real.cos ρ_hi :=
                      div_le_div₀ (by positivity) (hcos_lip.trans hρu_dist) hcos_hi_pos hcos_ge
                  _ = C_L * |t| := by dsimp only [C_L]; ring
              have hL_lt : Real.cos a / Real.cos (ρu u) < 1 + ε := by
                have h1 : |t| < ε / (2 * C_L) := ht_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
                have hCL_pos : 0 < C_L := div_pos hC_ρ_pos hcos_hi_pos
                have h2 : C_L * |t| < ε / 2 := by
                  have := mul_lt_mul_of_pos_left h1 hCL_pos
                  have heq : C_L * (ε / (2 * C_L)) = ε / 2 := by field_simp [hCL_pos.ne']
                  linarith
                linarith [(abs_le.mp hL_diff).2]
              exact ⟨⟨by linarith, by linarith⟩, ⟨div_pos hcos_pos hcos_p, hL_lt⟩⟩
            have hΨ_c : ContinuousOn (fun u =>
                ∫ r in (Real.cos a / Real.cos (ρu u))..(radialRoot h η (polarPt o ξ (ρu u)) t),
                  regWeight E C m j (r • polarPt o ξ (ρu u)) * r ^ d) (Icc (0 : ℝ) 1) :=
              continuousOn_polarRadial_param ha0 ha hε0 hε ho E C hmSmooth hmPos j hh D ht_cc
                continuousOn_const hρu_c.continuousOn
                (fun u hu => ⟨⟨(hρu_m u hu).1.1.le, (hρu_m u hu).1.2⟩, ⟨(hρu_m u hu).2.1, (hρu_m u hu).2.2.le⟩⟩)
            exact (hΨ_c.div_const t).mul ((Real.continuous_sin.comp hρu_c).pow (d - 1)).continuousOn
          exact (hcont_u.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl)
        · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ_sm_pos) hδ_sm_pos),
            self_mem_nhdsWithin] with t ht ht_ne
          refine Eventually.of_forall fun u hu => ?_
          rw [uIoc_of_le zero_le_one] at hu
          rw [Real.norm_eq_abs]
          exact h_in_bound ξ t ht ht_ne u ⟨hu.1.le, hu.2⟩
        · refine Eventually.of_forall fun u hu => ?_
          rw [uIoc_of_le zero_le_one] at hu
          exact piece2_inner_pointwise_tendsto ha0 ha hε0 hε ho E C hmSmooth hmPos j hh hη D ξ ⟨hu.1.le, hu.2⟩
      have h_int_val : (∫ u in (0 : ℝ)..1,
          -(1 - u) * h (rimMap o a ξ) * regWeight E C m j (rimMap o a ξ) * Real.sin a ^ (d - 1)) =
          -(1 / 2 : ℝ) * h (rimMap o a ξ) * regWeight E C m j (rimMap o a ξ) * Real.sin a ^ (d - 1) := by
        have hpull : (fun u : ℝ => -(1 - u) * h (rimMap o a ξ) * regWeight E C m j (rimMap o a ξ) * Real.sin a ^ (d - 1)) =
            (fun u : ℝ => (u - 1) * (h (rimMap o a ξ) * regWeight E C m j (rimMap o a ξ) * Real.sin a ^ (d - 1))) := by
          ext u; ring
        rw [hpull, intervalIntegral.integral_mul_const]
        have hu1 : ∫ u in (0 : ℝ)..1, (u - 1 : ℝ) = -(1 / 2 : ℝ) := by
          have hid : IntervalIntegrable (fun u : ℝ => u) volume 0 1 :=
            (continuous_id : Continuous (fun u : ℝ => u)).intervalIntegrable 0 1
          rw [intervalIntegral.integral_sub hid intervalIntegrable_const,
            integral_id, intervalIntegral.integral_const]
          norm_num
        rw [hu1]; ring
      rw [h_int_val] at h_int_u
      have hprod := hρ_slope.mul h_int_u
      have hlim_eq : (-Real.cot a * h (rimMap o a ξ)) *
          (-(1 / 2 : ℝ) * h (rimMap o a ξ) * regWeight E C m j (rimMap o a ξ) * Real.sin a ^ (d - 1)) =
          L_out ξ := by dsimp only [L_out]; ring
      rw [hlim_eq] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht_ne
      have ht_ne' : t ≠ 0 := ht_ne
      have hsm := intervalIntegral.smul_integral_comp_mul_add
        (f := fun ρ => (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))
        (a := (0 : ℝ)) (b := 1) (rhoRoot ha0 ha ho D ξ t - a) a
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hsm
      dsimp only [F_out]
      rw [← hsm]
      have hpull : (∫ u in (0 : ℝ)..1,
          ((∫ r in (Real.cos a / Real.cos ((rhoRoot ha0 ha ho D ξ t - a) * u + a))..
              (radialRoot h η (polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) t),
              regWeight E C m j (r • polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) * r ^ d) / t) *
            Real.sin ((rhoRoot ha0 ha ho D ξ t - a) * u + a) ^ (d - 1)) =
          (∫ u in (0 : ℝ)..1,
            (∫ r in (Real.cos a / Real.cos ((rhoRoot ha0 ha ho D ξ t - a) * u + a))..
              (radialRoot h η (polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) t),
              regWeight E C m j (r • polarPt o ξ ((rhoRoot ha0 ha ho D ξ t - a) * u + a)) * r ^ d) *
            Real.sin ((rhoRoot ha0 ha ho D ξ t - a) * u + a) ^ (d - 1)) / t := by
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [hpull]; field_simp [ht_ne']
  -- Relate `∫ ξ, L_out ξ ∂μ` to `rimMeasure d o a` via `integral_rimMeasure_eq`!
  have hL_rim : (∫ ξ, L_out ξ ∂μ) = (1 / 2 : ℝ) * Real.cot a *
      ∫ X in sphericalCapRim o a, regWeight E C m j X * (h X) ^ 2 ∂(rimMeasure d o a) := by
    have hcont_rim : ContinuousOn (fun X => regWeight E C m j X * (h X) ^ 2)
        (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
      ((regWeight_continuousOn_closedBall hε hmSmooth hmPos j).mono hS_ball).mul
        (hh.continuous.pow 2).continuousOn
    rw [integral_rimMeasure_eq ha0 (by linarith) ho hcont_rim]
    have hpull : (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 => L_out ξ) =
        (fun ξ => ((1 / 2 : ℝ) * Real.cot a * Real.sin a ^ (d - 1)) *
          (regWeight E C m j (rimMap o a ξ) * (h (rimMap o a ξ)) ^ 2)) := by
      ext ξ; dsimp only [L_out]; ring
    rw [hpull, integral_const_mul]; ring
  rw [hL_rim] at houter_dom
  refine houter_dom.congr fun t => ?_
  dsimp only [F_out]
  rw [integral_div]

/-- Helper: continuity of `ρ ↦ Ψ ξ ρ s * sin ρ ^ (d - 1)` on `[0, b]` whenever `cos a / cos b < 1 + ε`. -/
lemma continuousOn_polarPsi {d : ℕ}
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hε0 : 0 < ε) (hε : ε ≤ ε₀)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h) {η : ℝ}
    (D : PolarBBLData o a ε h η)
    (ξ : Metric.sphere (0 : orthoSubspace o) 1)
    {s : ℝ} (hs : s ∈ Icc (-D.δ) D.δ)
    {b : ℝ} (hb0 : 0 ≤ b) (hb_half : b < Real.pi / 2)
    (hb_cos : Real.cos a / Real.cos b ≤ 1 + ε) :
    ContinuousOn (fun ρ =>
      (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) s),
        regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))
      (Icc 0 b) := by
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hcos_b : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_half⟩
  have hinner_c : ContinuousOn (fun ρ =>
      ∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) s),
        regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) (Icc 0 b) :=
    continuousOn_polarRadial_param ha0 ha hε0 hε ho E C hmSmooth hmPos j hh D hs
      continuousOn_const continuousOn_id fun ρ hρ => by
        have hcos_ge : Real.cos b ≤ Real.cos ρ :=
          Real.strictAntiOn_cos.antitoneOn ⟨hρ.1, by linarith [hρ.2]⟩ ⟨hb0, by linarith⟩ hρ.2
        have hcos_ρ : 0 < Real.cos ρ := lt_of_lt_of_le hcos_b hcos_ge
        exact ⟨⟨hρ.1, hρ.2.trans_lt hb_half⟩,
          ⟨div_pos hcos_pos hcos_ρ, (div_le_div_of_nonneg_left hcos_pos.le hcos_b hcos_ge).trans hb_cos⟩⟩
  exact hinner_c.mul (Real.continuous_sin.pow (d - 1)).continuousOn

/-- Fixed `(j, η)` weighted trace inequality for smooth `w_j`-centered `h`. -/
lemma fixed_j_eta_trace_le_zero {d : ℕ} (hd : 1 ≤ d)
    (hBBL : BorellBrascampLiebMarginal)
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hε0 : 0 < ε) (hε : ε < ε₀)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hcone : ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → t • z ∈ C)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (hgConv : ConvexOn ℝ (Icc 0 (1 + ε₀)) (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))))
    (hgMono : MonotoneOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)))
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h)
    {η : ℝ} (hη : 0 < η)
    (hmean : (∫ X in sphericalCap o a, regWeight E C m j X * h X ∂(sphereMeasure d)) = 0) :
    (∫ X in sphericalCap o a,
      (((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (h X) ^ 2 -
        regWeight E C m j X * (‖sphericalGrad h X‖ ^ 2 + η)) ∂(sphereMeasure d)) +
    Real.cot a *
      (∫ X in sphericalCapRim o a, regWeight E C m j X * (h X) ^ 2 ∂(rimMeasure d o a)) ≤ 0 := by
  obtain ⟨D⟩ := exists_polarBBLData ha0 ha ho hε0 hh hη
  let μ := (subspaceVolume (orthoSubspace o)).toSphere
  have : (subspaceVolume (orthoSubspace o)).IsAddHaarMeasure :=
    subspaceVolume_isAddHaarMeasure (orthoSubspace o)
  let G : ℝ → ℝ := fun t => ∫ z, bblIntegrand o a ε E C m j h η D.δ z t
  have hqc := marginalG_quasiconcave hBBL ha0 ha hε.le ho E hCne hCconv hmSmooth hmPos hgConv hgMono j hh D
  have hp1 := piece1_second_order_tendsto ha0 ha hε0 hε E hCne hcone hmSmooth hmPos hgMono j hh hη D hmean
  have hp2 := piece2_second_order_tendsto ha0 ha hε0 hε.le ho E C hmSmooth hmPos j hh hη D
  have hsum_tend := hp1.add hp2
  have hlim_eq :
      ((1 / 2 : ℝ) * ∫ X in sphericalCap o a,
          (((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (h X) ^ 2 -
            regWeight E C m j X * (‖sphericalGrad h X‖ ^ 2 + η)) ∂(sphereMeasure d)) +
      ((1 / 2 : ℝ) * Real.cot a *
          ∫ X in sphericalCapRim o a, regWeight E C m j X * (h X) ^ 2 ∂(rimMeasure d o a)) =
      ((∫ X in sphericalCap o a,
          (((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (h X) ^ 2 -
            regWeight E C m j X * (‖sphericalGrad h X‖ ^ 2 + η)) ∂(sphereMeasure d)) +
        Real.cot a *
          (∫ X in sphericalCapRim o a, regWeight E C m j X * (h X) ^ 2 ∂(rimMeasure d o a))) / 2 := by ring
  rw [hlim_eq] at hsum_tend
  obtain ⟨C_ρ, hC_ρ_pos, hlip⟩ := exists_rhoRoot_lip ha0 ha ho hh hη D
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  let ρ_hi := (a + Real.pi / 2) / 2
  have hρ_hi_gt : a < ρ_hi := by dsimp only [ρ_hi]; linarith
  have hρ_hi_lt : ρ_hi < Real.pi / 2 := by dsimp only [ρ_hi]; linarith
  have hρ_hi_pos : 0 < ρ_hi := by linarith
  have hcos_hi_pos : 0 < Real.cos ρ_hi := Real.cos_pos_of_mem_Ioo ⟨by linarith, hρ_hi_lt⟩
  let C_L := C_ρ / Real.cos ρ_hi
  let δ_sm := min D.δ (min ((Real.pi / 2 - a) / (2 * C_ρ)) (ε / (2 * C_L)))
  have hδ_sm_pos : 0 < δ_sm :=
    lt_min D.hδ_pos (lt_min (div_pos (by linarith) (by positivity)) (div_pos hε0 (by positivity)))
  have hG_tend : Tendsto (fun t => (G t - G 0) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (((∫ X in sphericalCap o a,
          (((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (h X) ^ 2 -
            regWeight E C m j X * (‖sphericalGrad h X‖ ^ 2 + η)) ∂(sphereMeasure d)) +
        Real.cot a *
          (∫ X in sphericalCapRim o a, regWeight E C m j X * (h X) ^ 2 ∂(rimMeasure d o a))) / 2)) := by
    refine hsum_tend.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ_sm_pos) hδ_sm_pos),
      self_mem_nhdsWithin] with t ht _ht_ne
    have ht_cc : t ∈ Icc (-D.δ) D.δ :=
      ⟨(neg_le_neg (min_le_left _ _)).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have h0_cc : (0 : ℝ) ∈ Icc (-D.δ) D.δ := ⟨by linarith [D.hδ_pos], D.hδ_pos.le⟩
    have hGt := marginalG_polar_eq hd ha0 ha hε0 hε.le ho E C hmSmooth hmPos j hh D ht_cc
    have hG0 := marginalG_polar_eq hd ha0 ha hε0 hε.le ho E C hmSmooth hmPos j hh D h0_cc
    have hp1_pol := integral_sphereMeasure_cap_polar hd ha0 (by linarith) ho
      (continuousOn_radialIntegral ha0 ha hε0 hε.le E C hmSmooth hmPos j hh D ht_cc)
    rw [hp1_pol, ← add_div]
    congr 1
    dsimp only [G]
    rw [hGt, hG0]
    let Ψ : Metric.sphere (0 : orthoSubspace o) 1 → ℝ → ℝ → ℝ := fun ξ ρ s =>
      ∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) s),
        regWeight E C m j (r • polarPt o ξ ρ) * r ^ d
    have hpt_split : ∀ ξ : Metric.sphere (0 : orthoSubspace o) 1,
        (∫ ρ in (0 : ℝ)..a,
          (∫ r in (1 : ℝ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) +
        (∫ ρ in a..(rhoRoot ha0 ha ho D ξ t), Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) =
        (∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t), Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) -
        (∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ 0), Ψ ξ ρ 0 * Real.sin ρ ^ (d - 1)) := by
      intro ξ
      rw [rhoRoot_zero ha0 ha ho D ξ]
      have hΨ_sub : ∀ ρ ∈ uIcc (0 : ℝ) a,
          Ψ ξ ρ t - Ψ ξ ρ 0 =
          ∫ r in (1 : ℝ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d := fun ρ hρ => by
        rw [uIcc_of_le ha0.le] at hρ
        have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ.2.trans_lt ha⟩
        have hL_le1 : Real.cos a / Real.cos ρ ≤ 1 := by
          rw [div_le_one hcos_ρ]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hρ.1, by linarith [hρ.2]⟩ ⟨ha0.le, by linarith⟩ hρ.2
        have hU_lo := D.hr_lo (polarPt o ξ ρ) (polarPt_mem_unitSphere ho ξ ρ) t ht_cc
        have hU_hi := D.hr_hi (polarPt o ξ ρ) (polarPt_mem_unitSphere ho ξ ρ) t ht_cc
        have hXn : ‖polarPt o ξ ρ‖ = 1 := by simpa [unitSphere] using polarPt_mem_unitSphere ho ξ ρ
        have hint_pos : ∀ a₁ b₁ : ℝ, a₁ ∈ Icc (Real.cos a / 2) (1 + ε) →
            b₁ ∈ Icc (Real.cos a / 2) (1 + ε) →
            IntervalIntegrable (fun r => regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) volume a₁ b₁ := fun a₁ b₁ ha₁ hb₁ => by
          have hmaps : MapsTo (fun r : ℝ => r • polarPt o ξ ρ) (uIcc a₁ b₁) (Metric.closedBall 0 (1 + ε)) := fun r hr => by
            rw [mem_uIcc] at hr
            have hr_pos : 0 < r := by rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [ha₁.1, hb₁.1]
            have hr_hi : r ≤ 1 + ε := by rcases hr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [ha₁.2, hb₁.2]
            simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, hXn, mul_one]
            rwa [Real.norm_of_nonneg hr_pos.le]
          exact (((regWeight_continuousOn_closedBall hε.le hmSmooth hmPos j).comp
            (continuous_id.smul continuous_const).continuousOn hmaps).mul (continuous_pow d).continuousOn).intervalIntegrable
        have hL_ge : Real.cos a / 2 ≤ Real.cos a / Real.cos ρ := by
          have hcos_le1 : Real.cos ρ ≤ 1 := Real.cos_le_one ρ
          have : Real.cos a ≤ Real.cos a / Real.cos ρ := by
            calc Real.cos a = Real.cos a / 1 := (div_one _).symm
              _ ≤ Real.cos a / Real.cos ρ := div_le_div_of_nonneg_left hcos_pos.le hcos_ρ hcos_le1
          linarith
        have h1_ge : Real.cos a / 2 ≤ (1 : ℝ) := by
          have : Real.cos a ≤ 1 := Real.cos_le_one a; linarith
        have hrad0 : radialRoot h η (polarPt o ξ ρ) 0 = 1 := by simp [radialRoot]
        dsimp only [Ψ]
        rw [hrad0]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint_pos (Real.cos a / Real.cos ρ) 1 ⟨hL_ge, by linarith⟩ ⟨h1_ge, by linarith⟩)
          (hint_pos 1 (radialRoot h η (polarPt o ξ ρ) t) ⟨h1_ge, by linarith⟩ ⟨by linarith, by linarith⟩)
        linarith
      -- Bound `b := max a (rhoRoot ξ t)` so `cos a / cos b ≤ 1 + ε`:
      set b := max a (rhoRoot ha0 ha ho D ξ t)
      have hb0 : 0 ≤ b := ha0.le.trans (le_max_left _ _)
      have ht_abs : |t| < δ_sm := abs_lt.mpr ht
      have hb_le_hi : b ≤ ρ_hi := by
        refine max_le hρ_hi_gt.le ?_
        have h1 : |t| ≤ (Real.pi / 2 - a) / (2 * C_ρ) :=
          ht_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : C_ρ * |t| ≤ (Real.pi / 2 - a) / 2 := by
          have := mul_le_mul_of_nonneg_left h1 hC_ρ_pos.le
          have heq : C_ρ * ((Real.pi / 2 - a) / (2 * C_ρ)) = (Real.pi / 2 - a) / 2 := by field_simp [hC_ρ_pos.ne']
          linarith
        dsimp only [ρ_hi]; linarith [(abs_le.mp (hlip ξ t ht_cc)).2]
      have hb_half : b < Real.pi / 2 := hb_le_hi.trans_lt hρ_hi_lt
      have hb_cos : Real.cos a / Real.cos b ≤ 1 + ε := by
        have hcos_b_ge : Real.cos ρ_hi ≤ Real.cos b :=
          Real.strictAntiOn_cos.antitoneOn ⟨hb0, by linarith⟩ ⟨hρ_hi_pos.le, by linarith⟩ hb_le_hi
        have hcos_b : 0 < Real.cos b := lt_of_lt_of_le hcos_hi_pos hcos_b_ge
        have hb_dist : |b - a| ≤ C_ρ * |t| := by
          rcases le_total a (rhoRoot ha0 ha ho D ξ t) with hle | hle
          · have : b = rhoRoot ha0 ha ho D ξ t := max_eq_right hle
            rw [this]; exact hlip ξ t ht_cc
          · have : b = a := max_eq_left hle
            rw [this, sub_self, abs_zero]; positivity
        have hL_diff : |Real.cos a / Real.cos b - 1| ≤ C_L * |t| := by
          have heq : Real.cos a / Real.cos b - 1 = (Real.cos a - Real.cos b) / Real.cos b := by
            field_simp [hcos_b.ne']
          rw [heq, abs_div, abs_of_pos hcos_b]
          have hcos_lip : |Real.cos a - Real.cos b| ≤ |b - a| := by
            simpa [Real.dist_eq, abs_sub_comm] using Real.lipschitzWith_cos.dist_le_mul a b
          calc _ ≤ (C_ρ * |t|) / Real.cos ρ_hi :=
                div_le_div₀ (by positivity) (hcos_lip.trans hb_dist) hcos_hi_pos hcos_b_ge
            _ = C_L * |t| := by dsimp only [C_L]; ring
        have h1 : |t| ≤ ε / (2 * C_L) := ht_abs.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hCL_pos : 0 < C_L := div_pos hC_ρ_pos hcos_hi_pos
        have h2 : C_L * |t| ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_left h1 hCL_pos.le
          have heq : C_L * (ε / (2 * C_L)) = ε / 2 := by field_simp [hCL_pos.ne']
          linarith
        linarith [(abs_le.mp hL_diff).2]
      have hcont_t := continuousOn_polarPsi ha0 ha hε0 hε.le ho E C hmSmooth hmPos j hh D ξ ht_cc hb0 hb_half hb_cos
      have hcont_0 := continuousOn_polarPsi ha0 ha hε0 hε.le ho E C hmSmooth hmPos j hh D ξ h0_cc hb0 hb_half hb_cos
      have hint_0a_t : IntervalIntegrable (fun ρ => Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) volume 0 a :=
        (hcont_t.mono (by rw [uIcc_of_le ha0.le]; exact Icc_subset_Icc_right (le_max_left _ _))).intervalIntegrable
      have hint_0a_0 : IntervalIntegrable (fun ρ => Ψ ξ ρ 0 * Real.sin ρ ^ (d - 1)) volume 0 a :=
        (hcont_0.mono (by rw [uIcc_of_le ha0.le]; exact Icc_subset_Icc_right (le_max_left _ _))).intervalIntegrable
      have hρ_nn : 0 ≤ rhoRoot ha0 ha ho D ξ t := by linarith [(rhoRoot_spec ha0 ha ho D ξ ht_cc).1.1]
      have hint_aρ_t : IntervalIntegrable (fun ρ => Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) volume a (rhoRoot ha0 ha ho D ξ t) :=
        (hcont_t.mono (fun ρ hρ => by
          rw [mem_uIcc] at hρ
          rcases hρ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨ha0.le.trans h1, h2.trans (le_max_right _ _)⟩
          · exact ⟨hρ_nn.trans h1, h2.trans (le_max_left _ _)⟩)).intervalIntegrable
      have hcong : (∫ ρ in (0 : ℝ)..a,
          (∫ r in (1 : ℝ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) =
          (∫ ρ in (0 : ℝ)..a, Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) -
          (∫ ρ in (0 : ℝ)..a, Ψ ξ ρ 0 * Real.sin ρ ^ (d - 1)) := by
        rw [← intervalIntegral.integral_sub hint_0a_t hint_0a_0]
        refine intervalIntegral.integral_congr fun ρ hρ => ?_
        rw [← hΨ_sub ρ hρ]; ring
      rw [hcong]
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint_0a_t hint_aρ_t
      linarith
    -- Integrate `hpt_split` over `μ`:
    -- All four outer functions are integrable on `μ` (bounded + measurable):
    have hint_A : Integrable (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
        ∫ ρ in (0 : ℝ)..a,
          (∫ r in (1 : ℝ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) μ := by
      have hc_rad := continuousOn_radialIntegral ha0 ha hε0 hε.le E C hmSmooth hmPos j hh D ht_cc
      have hcomp : Continuous (Function.uncurry
          (fun (ξ : Metric.sphere (0 : orthoSubspace o) 1) (ρ : ℝ) =>
            (∫ r in (1 : ℝ)..(radialRoot h η (polarPt o ξ ρ) t),
              regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))) :=
        (hc_rad.comp_continuous (continuous_polarPt o) (fun p => polarPt_mem_unitSphere ho p.1 p.2)).mul
          ((Real.continuous_sin.comp continuous_snd).pow (d - 1))
      have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcomp 0 a
      obtain ⟨B, hB⟩ := exists_norm_bound_on_compact isCompact_univ hc.continuousOn
      exact Integrable.mono' (integrable_const B) hc.aestronglyMeasurable
        (Eventually.of_forall fun ξ => hB ξ (mem_univ ξ))
    have hint_C : Integrable (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
        ∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t), Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) μ := by
      -- Continuous on compact `Metric.sphere 0 1`? Or just bounded + measurable!
      -- Use `smul_integral_comp_mul_add` to prove continuity on `univ`, same as above!
      have hρ_c := continuous_rhoRoot ha0 ha ho hh D ht_cc
      have hc : Continuous (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
          ∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t), Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) := by
        let ρf : Metric.sphere (0 : orthoSubspace o) 1 × ℝ → ℝ := fun p => rhoRoot ha0 ha ho D p.1 t * p.2
        have heq_ξ : (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
            ∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t), Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) =
            fun ξ => rhoRoot ha0 ha ho D ξ t *
              ∫ u in (0 : ℝ)..1, Ψ ξ (ρf (ξ, u)) t * Real.sin (ρf (ξ, u)) ^ (d - 1) := by
          ext ξ
          have hsm1 := intervalIntegral.smul_integral_comp_mul_add
            (f := fun ρ => Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) (a := (0 : ℝ)) (b := 1)
            (rhoRoot ha0 ha ho D ξ t) 0
          simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hsm1
          exact hsm1.symm
        rw [heq_ξ]
        have hρf_c : Continuous ρf := (hρ_c.comp continuous_fst).mul continuous_snd
        have hρf_m : ∀ p ∈ (univ : Set (Metric.sphere (0 : orthoSubspace o) 1)) ×ˢ Icc (0 : ℝ) 1,
            ρf p ∈ Ico (0 : ℝ) (Real.pi / 2) ∧ Real.cos a / Real.cos (ρf p) ∈ Ioc (0 : ℝ) (1 + ε) := by
          rintro ⟨ξ, u⟩ ⟨_, hu⟩
          have hspec := rhoRoot_spec ha0 ha ho D ξ ht_cc
          have ht_abs : |t| < δ_sm := abs_lt.mpr ht
          have hρ_le_hi : rhoRoot ha0 ha ho D ξ t ≤ ρ_hi := by
            have h1 : |t| ≤ (Real.pi / 2 - a) / (2 * C_ρ) :=
              ht_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
            have h2 : C_ρ * |t| ≤ (Real.pi / 2 - a) / 2 := by
              have := mul_le_mul_of_nonneg_left h1 hC_ρ_pos.le
              have heq : C_ρ * ((Real.pi / 2 - a) / (2 * C_ρ)) = (Real.pi / 2 - a) / 2 := by field_simp [hC_ρ_pos.ne']
              linarith
            dsimp only [ρ_hi]; linarith [(abs_le.mp (hlip ξ t ht_cc)).2]
          have hρu_nn : 0 ≤ ρf (ξ, u) := mul_nonneg (by linarith [hspec.1.1]) hu.1
          have hρu_le : ρf (ξ, u) ≤ rhoRoot ha0 ha ho D ξ t := by
            dsimp only [ρf]; nlinarith [hspec.1.1, hu.2]
          have hρu_hi : ρf (ξ, u) ≤ ρ_hi := hρu_le.trans hρ_le_hi
          have hcos_ge : Real.cos ρ_hi ≤ Real.cos (ρf (ξ, u)) :=
            Real.strictAntiOn_cos.antitoneOn ⟨hρu_nn, by linarith⟩ ⟨hρ_hi_pos.le, by linarith⟩ hρu_hi
          have hcos_p : 0 < Real.cos (ρf (ξ, u)) := lt_of_lt_of_le hcos_hi_pos hcos_ge
          have hL_lt : Real.cos a / Real.cos (ρf (ξ, u)) < 1 + ε := by
            have hcos_r_ge : Real.cos (rhoRoot ha0 ha ho D ξ t) ≤ Real.cos (ρf (ξ, u)) :=
              Real.strictAntiOn_cos.antitoneOn ⟨hρu_nn, by linarith⟩ ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩ hρu_le
            have hcos_r_pos : 0 < Real.cos (rhoRoot ha0 ha ho D ξ t) :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith [hspec.1.1], hspec.1.2⟩
            calc Real.cos a / Real.cos (ρf (ξ, u))
                ≤ Real.cos a / Real.cos (rhoRoot ha0 ha ho D ξ t) :=
                  div_le_div_of_nonneg_left hcos_pos.le hcos_r_pos hcos_r_ge
              _ = radialRoot h η (polarPt o ξ (rhoRoot ha0 ha ho D ξ t)) t := by
                  rw [div_eq_iff hcos_r_pos.ne']; exact hspec.2.symm
              _ < 1 + ε := (D.hr_hi _ (polarPt_mem_unitSphere ho ξ _) t ht_cc).trans (by linarith)
          exact ⟨⟨hρu_nn, hρu_hi.trans_lt hρ_hi_lt⟩, ⟨div_pos hcos_pos hcos_p, hL_lt.le⟩⟩
        have hrad_c := continuousOn_polarRadial_param ha0 ha hε0 hε.le ho E C hmSmooth hmPos j hh D ht_cc
          continuousOn_fst hρf_c.continuousOn hρf_m
        have hmid_c : ContinuousOn (fun p : Metric.sphere (0 : orthoSubspace o) 1 × ℝ =>
            Ψ p.1 (ρf p) t * Real.sin (ρf p) ^ (d - 1)) (univ ×ˢ Icc (0 : ℝ) 1) :=
          hrad_c.mul ((Real.continuous_sin.comp hρf_c).pow (d - 1)).continuousOn
        rw [← continuousOn_univ]
        exact hρ_c.continuousOn.mul (continuousOn_intervalIntegral_01 hmid_c)
      obtain ⟨B, hB⟩ := exists_norm_bound_on_compact isCompact_univ hc.continuousOn
      exact Integrable.mono' (integrable_const B) hc.aestronglyMeasurable
        (Eventually.of_forall fun ξ => hB ξ (mem_univ ξ))
    have hint_D : Integrable (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
        ∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ 0), Ψ ξ ρ 0 * Real.sin ρ ^ (d - 1)) μ := by
      let ρ0 : Metric.sphere (0 : orthoSubspace o) 1 × ℝ → ℝ := fun p => a * p.2
      have hρ0_c : Continuous ρ0 := continuous_const.mul continuous_snd
      have hc0 : Continuous (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
          ∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ 0), Ψ ξ ρ 0 * Real.sin ρ ^ (d - 1)) := by
        have heq_0 : (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
            ∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ 0), Ψ ξ ρ 0 * Real.sin ρ ^ (d - 1)) =
            fun ξ => a * ∫ u in (0 : ℝ)..1, Ψ ξ (ρ0 (ξ, u)) 0 * Real.sin (ρ0 (ξ, u)) ^ (d - 1) := by
          ext ξ
          rw [rhoRoot_zero ha0 ha ho D ξ]
          have hsm := intervalIntegral.smul_integral_comp_mul_add
            (f := fun ρ => Ψ ξ ρ 0 * Real.sin ρ ^ (d - 1)) (a := (0 : ℝ)) (b := 1) a 0
          simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hsm
          exact hsm.symm
        rw [heq_0, ← continuousOn_univ]
        have hρ0_m : ∀ p ∈ (univ : Set (Metric.sphere (0 : orthoSubspace o) 1)) ×ˢ Icc (0 : ℝ) 1,
            ρ0 p ∈ Ico (0 : ℝ) (Real.pi / 2) ∧ Real.cos a / Real.cos (ρ0 p) ∈ Ioc (0 : ℝ) (1 + ε) := by
          rintro ⟨ξ, u⟩ ⟨_, hu⟩
          have hnn : 0 ≤ a * u := mul_nonneg ha0.le hu.1
          have hle : a * u ≤ a := by nlinarith [ha0, hu.2]
          have hcos_ge : Real.cos a ≤ Real.cos (a * u) :=
            Real.strictAntiOn_cos.antitoneOn ⟨hnn, by linarith⟩ ⟨ha0.le, by linarith⟩ hle
          have hcos_au : 0 < Real.cos (a * u) := lt_of_lt_of_le hcos_pos hcos_ge
          have hdiv_le1 : Real.cos a / Real.cos (a * u) ≤ 1 := (div_le_one hcos_au).mpr hcos_ge
          exact ⟨⟨hnn, hle.trans_lt ha⟩, ⟨div_pos hcos_pos hcos_au, by linarith⟩⟩
        have hrad0 := continuousOn_polarRadial_param ha0 ha hε0 hε.le ho E C hmSmooth hmPos j hh D h0_cc
          continuousOn_fst hρ0_c.continuousOn hρ0_m
        have hmid0 : ContinuousOn (fun p : Metric.sphere (0 : orthoSubspace o) 1 × ℝ =>
            Ψ p.1 (ρ0 p) 0 * Real.sin (ρ0 p) ^ (d - 1)) (univ ×ˢ Icc (0 : ℝ) 1) :=
          hrad0.mul ((Real.continuous_sin.comp hρ0_c).pow (d - 1)).continuousOn
        exact continuousOn_const.mul (continuousOn_intervalIntegral_01 hmid0)
      obtain ⟨B, hB⟩ := exists_norm_bound_on_compact isCompact_univ hc0.continuousOn
      exact Integrable.mono' (integrable_const B) hc0.aestronglyMeasurable
        (Eventually.of_forall fun ξ => hB ξ (mem_univ ξ))
    have hint_B : Integrable (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
        ∫ ρ in a..(rhoRoot ha0 ha ho D ξ t), Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) μ := by
      have heq_B : (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
          ∫ ρ in a..(rhoRoot ha0 ha ho D ξ t), Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) =
          fun ξ =>
            ((∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t), Ψ ξ ρ t * Real.sin ρ ^ (d - 1)) -
             (∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ 0), Ψ ξ ρ 0 * Real.sin ρ ^ (d - 1))) -
            (∫ ρ in (0 : ℝ)..a,
              (∫ r in (1 : ℝ)..(radialRoot h η (polarPt o ξ ρ) t),
                regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) := by
        ext ξ; linarith [hpt_split ξ]
      rw [heq_B]
      exact (hint_C.sub hint_D).sub hint_A
    rw [← integral_add hint_A hint_B, ← integral_sub hint_C hint_D]
    exact integral_congr_ae (Eventually.of_forall hpt_split)
  exact quasiconcave_second_order_le_zero hδ_sm_pos
    (fun t ht => hqc t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩) hG_tend

/-! ## Section 5: Passage `j → ∞` and `η → 0⁺` for Smooth `f` -/

/-- Proposition 2.1 (Weighted spherical trace inequality) for smooth `f : ℝ^{d+1} → ℝ`. -/
theorem proposition_2_1_bbl_trace_smooth
    (hBBL : BorellBrascampLiebMarginal)
    {d : ℕ} (hd : 3 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    (hvol : 0 < (sphereMeasure d).real K)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (hgConv : ConvexOn ℝ (Icc 0 (1 + ε₀)) (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))))
    (hgMono : MonotoneOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)))
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hfSmooth : ContDiff ℝ ∞ f)
    (hfMean : (∫ X in K, m (projNorm E X) * f X ∂(sphereMeasure d)) = 0) :
    (∫ X in K,
      (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2)
      ∂(sphereMeasure d)) +
    Real.cot a *
      (∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (f X) ^ 2 ∂(rimMeasure d o a)) ≤
    ∫ X in K, m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2 ∂(sphereMeasure d) := by
  classical
  obtain ⟨C, _w_half, ⟨hCclosed, hCconv, hCcone⟩, _, _, hKeq⟩ := hK
  have hKclosed : IsClosed K := hKeq ▸ hCclosed.inter Metric.isClosed_sphere
  have hKmeas : MeasurableSet K := hKclosed.measurableSet
  have hKne : K.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, measureReal_empty] at hvol
    exact lt_irrefl _ hvol
  have hCne : C.Nonempty := let ⟨X, hX⟩ := hKne; ⟨X, (hKeq ▸ hX).1⟩
  have hS_comp : IsCompact (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := isCompact_sphere 0 1
  have hS_sub : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ ({0}ᶜ : Set _) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hε_pos : 0 < ε₀ / 2 := half_pos hε₀
  have hε_lt : ε₀ / 2 < ε₀ := half_lt_self hε₀
  have hS_ball : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ Metric.closedBall 0 (1 + ε₀ / 2) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    simp [Metric.mem_closedBall, dist_zero_right, hXn, hε_pos.le]
  -- Bounds on `f`, `‖sphericalGrad f‖`, `w_j`, `dr_w_j`, and positive lower bound on `m` on `[0, 1]`.
  have hgrad_cont : ContinuousOn (sphericalGrad f) ({0}ᶜ) := by
    have hfd := (contDiffOn_radialZeroExt hfSmooth).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact (hdual.comp_contDiffOn hfd).continuousOn
  obtain ⟨Mf₀, hMf₀⟩ := exists_norm_bound_on_compact hS_comp hfSmooth.continuous.continuousOn
  obtain ⟨Mg₀, hMg₀⟩ := exists_norm_bound_on_compact hS_comp (hgrad_cont.mono hS_sub)
  obtain ⟨Bw, hBw_pos, hBw⟩ := exists_uniform_bounds_regWeight E C hε₀ hmSmooth hmPos hgMono
  let Mf := max Mf₀ 0
  let Mg := max Mg₀ 0
  have hMf : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), |f X| ≤ Mf := fun X hX =>
    (by simpa [Real.norm_eq_abs] using hMf₀ X hX : |f X| ≤ Mf₀).trans (le_max_left _ _)
  have hMg : ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ‖sphericalGrad f X‖ ≤ Mg := fun X hX =>
    (hMg₀ X hX).trans (le_max_left _ _)
  -- Positive lower bound on `m` on `[0, 1]`:
  have hm_min_ex : ∃ m_min > 0, ∀ r ∈ Icc (0 : ℝ) 1, m_min ≤ m r := by
    obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      (hmSmooth.continuousOn.mono (Icc_subset_Icc_right (by linarith)))
    exact ⟨m r₀, hmPos r₀ ⟨hr₀.1, by linarith [hr₀.2]⟩, fun r hr => hmin hr⟩
  obtain ⟨m_min, hm_min_pos, hm_min⟩ := hm_min_ex
  -- For every `j`, `∫_{B(o,a)} w_j dV > 0`:
  have hden_pos : ∀ j : ℕ, 0 < ∫ X in sphericalCap o a, regWeight E C m j X ∂(sphereMeasure d) := by
    intro j
    have hw_cont : ContinuousOn (regWeight E C m j) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
      (regWeight_continuousOn_closedBall hε_lt.le hmSmooth hmPos j).mono hS_ball
    have hw_int : IntegrableOn (regWeight E C m j) (sphericalCap o a) (sphereMeasure d) := by
      refine Integrable.mono' (integrable_const Bw) ?_ ?_
      · have hm := hw_cont.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
        exact hm.mono_measure Measure.restrict_le_self
      · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
          simpa [Real.norm_eq_abs] using (hBw j X hX).1
    have hK_le : ∫ X in K, m_min ∂(sphereMeasure d) ≤
        ∫ X in sphericalCap o a, regWeight E C m j X ∂(sphereMeasure d) := by
      have h1 : ∫ X in K, m_min ∂(sphereMeasure d) ≤ ∫ X in K, regWeight E C m j X ∂(sphereMeasure d) := by
        refine setIntegral_mono_on (integrable_const m_min) (hw_int.mono_set hKsub) hKmeas fun X hX => ?_
        have hX_S : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := (hKeq ▸ hX).2
        have hX_C : X ∈ C := (hKeq ▸ hX).1
        have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX_S
        have hs_cc : projNorm E X ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, by simpa [hXn] using projNorm_le_norm_bbl E X⟩
        have hw_eq : regWeight E C m j X = m (projNorm E X) := by
          simp only [regWeight, Metric.infDist_zero_of_mem hX_C, mul_zero, add_zero]
          rw [← Real.rpow_mul (hmPos _ ⟨hs_cc.1, by linarith [hs_cc.2]⟩).le]
          have hN : ((d : ℝ) + 1) ≠ 0 := by positivity
          have hexp : -(1 : ℝ) / ((d : ℝ) + 1) * -((d : ℝ) + 1) = 1 := by field_simp
          rw [hexp, Real.rpow_one]
        rw [hw_eq]; exact hm_min _ hs_cc
      have h2 : ∫ X in K, regWeight E C m j X ∂(sphereMeasure d) ≤
          ∫ X in sphericalCap o a, regWeight E C m j X ∂(sphereMeasure d) := by
        refine setIntegral_mono_set hw_int ?_ hKsub.eventuallyLE
        exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
          have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
          change (0 : ℝ) ≤ regWeight E C m j X
          exact (regWeight_pos hmPos j (by linarith)).le
      exact h1.trans h2
    have hK_val : ∫ _X in K, m_min ∂(sphereMeasure d) = (sphereMeasure d).real K * m_min := by
      rw [setIntegral_const, smul_eq_mul]
    linarith [mul_pos hvol hm_min_pos]
  -- Define `c j` and show `|c j| ≤ Mf` and `c j → 0` as `j → ∞`!
  let c : ℕ → ℝ := fun j =>
    (∫ X in sphericalCap o a, regWeight E C m j X * f X ∂(sphereMeasure d)) /
      (∫ X in sphericalCap o a, regWeight E C m j X ∂(sphereMeasure d))
  have hc_bound : ∀ j : ℕ, |c j| ≤ Mf := by
    intro j
    have hdp := hden_pos j
    rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    have hw_cont : ContinuousOn (regWeight E C m j) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
      (regWeight_continuousOn_closedBall hε_lt.le hmSmooth hmPos j).mono hS_ball
    have hw_int : IntegrableOn (regWeight E C m j) (sphericalCap o a) (sphereMeasure d) := by
      refine Integrable.mono' (integrable_const Bw) ?_ ?_
      · have hm := hw_cont.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
        exact hm.mono_measure Measure.restrict_le_self
      · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
          simpa [Real.norm_eq_abs] using (hBw j X hX).1
    have h1 : |∫ X in sphericalCap o a, regWeight E C m j X * f X ∂(sphereMeasure d)| ≤
        ∫ X in sphericalCap o a, |regWeight E C m j X * f X| ∂(sphereMeasure d) :=
      abs_integral_le_integral_abs
    have h2 : ∫ X in sphericalCap o a, |regWeight E C m j X * f X| ∂(sphereMeasure d) ≤
        ∫ X in sphericalCap o a, Mf * regWeight E C m j X ∂(sphereMeasure d) := by
      refine integral_mono_ae ?_ (hw_int.const_mul Mf) ?_
      · have hwf_int : IntegrableOn (fun X => regWeight E C m j X * f X) (sphericalCap o a) (sphereMeasure d) := by
          refine Integrable.mono' (integrable_const (Bw * Mf)) ?_ ?_
          · have hm := (hw_cont.mul hfSmooth.continuous.continuousOn).aestronglyMeasurable
              (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
            rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
            exact hm.mono_measure Measure.restrict_le_self
          · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hBw j X hX).1 (hMf X hX) (abs_nonneg _) hBw_pos.le
        exact hwf_int.abs
      · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
          have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
          have hw_pos : 0 < regWeight E C m j X := regWeight_pos hmPos j (by linarith)
          dsimp only
          rw [abs_mul, abs_of_pos hw_pos, mul_comm]
          exact mul_le_mul_of_nonneg_right (hMf X hX) hw_pos.le
    rw [integral_const_mul] at h2
    linarith
  have hden_tend : Tendsto (fun j : ℕ => ∫ X in sphericalCap o a, regWeight E C m j X ∂(sphereMeasure d))
      atTop (𝓝 (∫ X in K, m (projNorm E X) ∂(sphereMeasure d))) := by
    have hlim_eq : ∫ X in K, m (projNorm E X) ∂(sphereMeasure d) =
        ∫ X in sphericalCap o a, (if X ∈ K then m (projNorm E X) else 0) ∂(sphereMeasure d) := by
      have hind : (fun X => if X ∈ K then m (projNorm E X) else 0) = K.indicator (fun X => m (projNorm E X)) := by
        ext X; simp [Set.indicator]
      rw [hind, setIntegral_indicator hKmeas, inter_eq_right.mpr hKsub]
    rw [hlim_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => Bw) ?_ (integrable_const Bw) ?_ ?_
    · intro j
      have hw_cont := (regWeight_continuousOn_closedBall (E := E) (C := C) hε_lt.le hmSmooth hmPos j).mono hS_ball
      have hm := hw_cont.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · intro j
      exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
        simpa [Real.norm_eq_abs] using (hBw j X hX).1
    · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX =>
        tendsto_regWeight_atTop hCclosed hCne hKeq hε₀ hmPos hX
  have hK_mass_pos : 0 < ∫ X in K, m (projNorm E X) ∂(sphereMeasure d) := by
    have hcont_m : ContinuousOn (fun X => m (projNorm E X)) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
      hmSmooth.continuousOn.comp (continuous_projNorm E).continuousOn fun X hX => by
        have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
        exact ⟨norm_nonneg _, (projNorm_le_norm_bbl E X).trans (by linarith)⟩
    obtain ⟨Bm, hBm⟩ := exists_norm_bound_on_compact hS_comp hcont_m
    have hm_int : IntegrableOn (fun X => m (projNorm E X)) K (sphereMeasure d) := by
      refine Integrable.mono' (integrable_const Bm) ?_ ?_
      · have hm := hcont_m.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
        exact hm.mono_measure Measure.restrict_le_self
      · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => hBm X hX
    have hle : ∫ _X in K, m_min ∂(sphereMeasure d) ≤ ∫ X in K, m (projNorm E X) ∂(sphereMeasure d) := by
      refine setIntegral_mono_on (integrable_const m_min) hm_int hKmeas fun X hX => ?_
      have hX_S : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := (hKeq ▸ hX).2
      have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX_S
      exact hm_min _ ⟨norm_nonneg _, by simpa [hXn] using projNorm_le_norm_bbl E X⟩
    rw [setIntegral_const, smul_eq_mul] at hle
    linarith [mul_pos hvol hm_min_pos]
  have hnum_tend : Tendsto (fun j : ℕ => ∫ X in sphericalCap o a, regWeight E C m j X * f X ∂(sphereMeasure d))
      atTop (𝓝 0) := by
    have hlim_eq : (0 : ℝ) = ∫ X in sphericalCap o a, (if X ∈ K then m (projNorm E X) * f X else 0) ∂(sphereMeasure d) := by
      have hind : (fun X => if X ∈ K then m (projNorm E X) * f X else 0) =
          K.indicator (fun X => m (projNorm E X) * f X) := by ext X; simp [Set.indicator]
      rw [hind, setIntegral_indicator hKmeas, inter_eq_right.mpr hKsub, hfMean]
    rw [hlim_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => Bw * Mf) ?_ (integrable_const (Bw * Mf)) ?_ ?_
    · intro j
      have hw_cont := (regWeight_continuousOn_closedBall (E := E) (C := C) hε_lt.le hmSmooth hmPos j).mono hS_ball
      have hm := (hw_cont.mul hfSmooth.continuous.continuousOn).aestronglyMeasurable
        (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · intro j
      exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBw j X hX).1 (hMf X hX) (abs_nonneg _) hBw_pos.le
    · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
        have h1 := tendsto_regWeight_atTop (E := E) hCclosed hCne hKeq hε₀ hmPos hX
        by_cases hXK : X ∈ K
        · simp only [hXK, ↓reduceIte] at h1 ⊢
          exact h1.mul_const (f X)
        · simp only [hXK, ↓reduceIte] at h1 ⊢
          simpa using h1.mul_const (f X)
  have hc_tend : Tendsto c atTop (𝓝 0) := by
    have h1 := hnum_tend.div hden_tend hK_mass_pos.ne'
    rw [zero_div] at h1
    exact h1.congr fun _ => rfl
  -- Now prove the trace inequality up to `+ η * ∫_K m(s) dV` for every `η > 0`, then let `η → 0⁺`!
  suffices hη_all : ∀ η > 0,
      (∫ X in K,
        (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
          m (projNorm E X) * (‖sphericalGrad f X‖ ^ 2 + η)) ∂(sphereMeasure d)) +
      Real.cot a *
        (∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (f X) ^ 2 ∂(rimMeasure d o a)) ≤ 0 by
    -- Split the `K`-integral and let `η → 0⁺`:
    have hint_lhs : IntegrableOn (fun X =>
        ((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2) K (sphereMeasure d) := by
      -- Dominated by `((d + 1) * Bw) * Mf^2` and a.e. limit of measurable functions!
      have hmeas : AEStronglyMeasurable (fun X =>
          ((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2)
          ((sphereMeasure d).restrict K) := by
        have hseq_m : ∀ j : ℕ, AEStronglyMeasurable (fun X =>
            ((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (f X) ^ 2)
            ((sphereMeasure d).restrict K) := by
          intro j
          -- `drRegWeight` is measurable because `derivWithin` of `C^1` on `Icc 0 (1 + ε₀)` is continuous!
          have hg1 : ContDiffOn ℝ 1 (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)) := fun r hr =>
            (Real.contDiffAt_rpow_const (Or.inl (hmPos r hr).ne')).comp_contDiffWithinAt r ((hmSmooth.of_le (by simp)) r hr)
          have hdg_cont : ContinuousOn (derivWithin (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀))) (Icc 0 (1 + ε₀)) :=
            hg1.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl
          have hdr_cont : ContinuousOn (drRegWeight E C m ε₀ j) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
            unfold drRegWeight
            have hmaps_s : MapsTo (projNorm E) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (Icc 0 (1 + ε₀)) := fun X hX => by
              have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
              exact ⟨norm_nonneg _, (projNorm_le_norm_bbl E X).trans (by linarith)⟩
            have hbase_c : ContinuousOn (fun X => (m (projNorm E X)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) + (j : ℝ) * Metric.infDist X C)
                (unitSphere _) :=
              (hg1.continuousOn.comp (continuous_projNorm E).continuousOn hmaps_s).add
                (continuousOn_const.mul (Metric.continuous_infDist_pt C).continuousOn)
            have hpow_c : ContinuousOn (fun X => ((m (projNorm E X)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) + (j : ℝ) * Metric.infDist X C) ^
                (-((d : ℝ) + 1) - 1)) (unitSphere _) := fun X hX => by
              have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
              exact (hbase_c X hX).rpow_const (Or.inl (regWeight_base_pos hmPos j (by linarith)).ne')
            exact (continuousOn_const.mul hpow_c).mul
              (((continuous_projNorm E).continuousOn.mul (hdg_cont.comp (continuous_projNorm E).continuousOn hmaps_s)).add
                (continuousOn_const.mul (Metric.continuous_infDist_pt C).continuousOn))
          have hw_cont := (regWeight_continuousOn_closedBall (E := E) (C := C) hε_lt.le hmSmooth hmPos j).mono hS_ball
          have htot_c : ContinuousOn (fun X => ((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (f X) ^ 2)
              (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
            ((continuousOn_const.mul hw_cont).add hdr_cont).mul (hfSmooth.continuous.pow 2).continuousOn
          have hm := htot_c.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
          rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
          exact hm.mono_measure Measure.restrict_le_self
        refine aestronglyMeasurable_of_tendsto_ae atTop hseq_m ?_
        filter_upwards [ae_restrict_mem hKmeas, ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)] with X hXK hXS
        have h1 := tendsto_regWeight_atTop (E := E) hCclosed hCne hKeq hε₀ hmPos hXS
        have h2 := tendsto_drRegWeight_atTop (E := E) hCclosed hCne hKeq hε₀ hmSmooth hmPos hXS
        simp only [hXK, ↓reduceIte] at h1 h2
        exact (((h1.const_mul (d : ℝ)).add h2).mul_const ((f X) ^ 2))
      refine Integrable.mono' (integrable_const (((d : ℝ) * Bw + Bw) * Mf ^ 2)) hmeas ?_
      filter_upwards [ae_restrict_mem hKmeas, ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)] with X hXK hXS
      have h1 := tendsto_regWeight_atTop (E := E) hCclosed hCne hKeq hε₀ hmPos hXS
      have h2 := tendsto_drRegWeight_atTop (E := E) hCclosed hCne hKeq hε₀ hmSmooth hmPos hXS
      simp only [hXK, ↓reduceIte] at h1 h2
      have hm_le : |m (projNorm E X)| ≤ Bw :=
        le_of_tendsto h1.abs (Eventually.of_forall fun j => (hBw j X hXS).1)
      have hdr_le : |projNorm E X * deriv m (projNorm E X)| ≤ Bw :=
        le_of_tendsto h2.abs (Eventually.of_forall fun j => (hBw j X hXS).2)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) (hMf X hXS) 2) (by positivity) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add ?_ hdr_le)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      exact mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg d)
    have hint_rhs : IntegrableOn (fun X => m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2) K (sphereMeasure d) := by
      have hcont_m : ContinuousOn (fun X => m (projNorm E X)) (unitSphere _) :=
        hmSmooth.continuousOn.comp (continuous_projNorm E).continuousOn fun X hX => by
          have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
          exact ⟨norm_nonneg _, (projNorm_le_norm_bbl E X).trans (by linarith)⟩
      have htot := hcont_m.mul ((hgrad_cont.mono hS_sub).norm.pow 2)
      obtain ⟨B, hB⟩ := exists_norm_bound_on_compact hS_comp htot
      refine Integrable.mono' (integrable_const B) ?_ ?_
      · have hm := htot.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
        exact hm.mono_measure Measure.restrict_le_self
      · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => hB X hX
    have hint_m : IntegrableOn (fun X => m (projNorm E X)) K (sphereMeasure d) := by
      have hcont_m : ContinuousOn (fun X => m (projNorm E X)) (unitSphere _) :=
        hmSmooth.continuousOn.comp (continuous_projNorm E).continuousOn fun X hX => by
          have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
          exact ⟨norm_nonneg _, (projNorm_le_norm_bbl E X).trans (by linarith)⟩
      obtain ⟨B, hB⟩ := exists_norm_bound_on_compact hS_comp hcont_m
      refine Integrable.mono' (integrable_const B) ?_ ?_
      · have hm := hcont_m.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
        exact hm.mono_measure Measure.restrict_le_self
      · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => hB X hX
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    let η := ε' / (∫ X in K, m (projNorm E X) ∂(sphereMeasure d))
    have hη_pos : 0 < η := div_pos hε' hK_mass_pos
    have hstep := hη_all η hη_pos
    have hsplit : (∫ X in K,
        (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
          m (projNorm E X) * (‖sphericalGrad f X‖ ^ 2 + η)) ∂(sphereMeasure d)) =
        (∫ X in K,
          (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2) ∂(sphereMeasure d)) -
        (∫ X in K, m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2 ∂(sphereMeasure d)) -
        η * (∫ X in K, m (projNorm E X) ∂(sphereMeasure d)) := by
      have hfn : (fun X =>
          ((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
            m (projNorm E X) * (‖sphericalGrad f X‖ ^ 2 + η)) =
          (fun X =>
            (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
              m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2) - η * m (projNorm E X)) := by ext X; ring
      have hint_lr : IntegrableOn (fun X =>
          ((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
            m (projNorm E X) * ‖sphericalGrad f X‖ ^ 2) K (sphereMeasure d) := hint_lhs.sub hint_rhs
      rw [hfn, integral_sub hint_lr (hint_m.const_mul η),
        integral_sub hint_lhs hint_rhs, integral_const_mul]
    rw [hsplit] at hstep
    have hη_mul : η * (∫ X in K, m (projNorm E X) ∂(sphereMeasure d)) = ε' :=
      div_mul_cancel₀ ε' hK_mass_pos.ne'
    linarith
  -- Prove `hη_all` for fixed `η > 0` by passing `j → ∞` in `fixed_j_eta_trace_le_zero`:
  intro η hη
  have hj_le : ∀ j : ℕ,
      (∫ X in sphericalCap o a,
        (((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (f X - c j) ^ 2 -
          regWeight E C m j X * (‖sphericalGrad f X‖ ^ 2 + η)) ∂(sphereMeasure d)) +
      Real.cot a *
        (∫ X in sphericalCapRim o a, regWeight E C m j X * (f X - c j) ^ 2 ∂(rimMeasure d o a)) ≤ 0 := by
    intro j
    let h_j : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z => f z - c j
    have hh_j : ContDiff ℝ ∞ h_j := hfSmooth.sub contDiff_const
    have hmean_j : (∫ X in sphericalCap o a, regWeight E C m j X * h_j X ∂(sphereMeasure d)) = 0 := by
      have hw_cont := (regWeight_continuousOn_closedBall (E := E) (C := C) hε_lt.le hmSmooth hmPos j).mono hS_ball
      have hw_int : IntegrableOn (regWeight E C m j) (sphericalCap o a) (sphereMeasure d) := by
        refine Integrable.mono' (integrable_const Bw) ?_ ?_
        · have hm := hw_cont.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
          rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
          exact hm.mono_measure Measure.restrict_le_self
        · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
            simpa [Real.norm_eq_abs] using (hBw j X hX).1
      have hwf_int : IntegrableOn (fun X => regWeight E C m j X * f X) (sphericalCap o a) (sphereMeasure d) := by
        refine Integrable.mono' (integrable_const (Bw * Mf)) ?_ ?_
        · have hm := (hw_cont.mul hfSmooth.continuous.continuousOn).aestronglyMeasurable
            (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
          rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
          exact hm.mono_measure Measure.restrict_le_self
        · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hBw j X hX).1 (hMf X hX) (abs_nonneg _) hBw_pos.le
      have hfn : (fun X => regWeight E C m j X * h_j X) =
          (fun X => regWeight E C m j X * f X - c j * regWeight E C m j X) := by
        ext X; dsimp only [h_j]; ring
      rw [hfn, integral_sub hwf_int (hw_int.const_mul (c j)), integral_const_mul]
      dsimp only [c]
      rw [div_mul_cancel₀ _ (hden_pos j).ne', sub_self]
    have htr := fixed_j_eta_trace_le_zero (by omega) hBBL ha0 ha hε_pos hε_lt ho E hCne hCconv
      (fun z hz t ht => hCcone z hz t ht) hmSmooth hmPos hgConv hgMono j hh_j hη hmean_j
    -- Replace `sphericalGrad h_j` by `sphericalGrad f` a.e. on `sphericalCap o a`!
    have hgrad_ae : ∀ᵐ X ∂((sphereMeasure d).restrict (sphericalCap o a)),
        ((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (h_j X) ^ 2 -
          regWeight E C m j X * (‖sphericalGrad h_j X‖ ^ 2 + η) =
        ((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (f X - c j) ^ 2 -
          regWeight E C m j X * (‖sphericalGrad f X‖ ^ 2 + η) :=
      (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
        rw [sphericalGrad_sub_const (c j) hX]
    rwa [integral_congr_ae hgrad_ae] at htr
  -- Pass `j → ∞` on the volume integral via Dominated Convergence:
  have hvol_tend : Tendsto (fun j : ℕ =>
      ∫ X in sphericalCap o a,
        (((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (f X - c j) ^ 2 -
          regWeight E C m j X * (‖sphericalGrad f X‖ ^ 2 + η)) ∂(sphereMeasure d))
      atTop
      (𝓝 (∫ X in K,
        (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
          m (projNorm E X) * (‖sphericalGrad f X‖ ^ 2 + η)) ∂(sphereMeasure d))) := by
    have hlim_ind : (∫ X in K,
        (((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
          m (projNorm E X) * (‖sphericalGrad f X‖ ^ 2 + η)) ∂(sphereMeasure d)) =
        ∫ X in sphericalCap o a,
          (if X ∈ K then
            ((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
              m (projNorm E X) * (‖sphericalGrad f X‖ ^ 2 + η)
          else 0) ∂(sphereMeasure d) := by
      have hind : (fun X => if X ∈ K then
            ((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
              m (projNorm E X) * (‖sphericalGrad f X‖ ^ 2 + η) else 0) =
          K.indicator (fun X => ((d : ℝ) * m (projNorm E X) + projNorm E X * deriv m (projNorm E X)) * (f X) ^ 2 -
              m (projNorm E X) * (‖sphericalGrad f X‖ ^ 2 + η)) := by ext X; simp [Set.indicator]
      rw [hind, setIntegral_indicator hKmeas, inter_eq_right.mpr hKsub]
    rw [hlim_ind]
    let B_vol := ((d : ℝ) * Bw + Bw) * (2 * Mf) ^ 2 + Bw * (Mg ^ 2 + η)
    refine tendsto_integral_of_dominated_convergence (fun _ => B_vol) ?_ (integrable_const B_vol) ?_ ?_
    · intro j
      have hg1 : ContDiffOn ℝ 1 (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)) := fun r hr =>
        (Real.contDiffAt_rpow_const (Or.inl (hmPos r hr).ne')).comp_contDiffWithinAt r ((hmSmooth.of_le (by simp)) r hr)
      have hdg_cont : ContinuousOn (derivWithin (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀))) (Icc 0 (1 + ε₀)) :=
        hg1.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl
      have hdr_cont : ContinuousOn (drRegWeight E C m ε₀ j) (unitSphere _) := by
        unfold drRegWeight
        have hmaps_s : MapsTo (projNorm E) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (Icc 0 (1 + ε₀)) := fun X hX => by
          have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
          exact ⟨norm_nonneg _, (projNorm_le_norm_bbl E X).trans (by linarith)⟩
        have hbase_c : ContinuousOn (fun X => (m (projNorm E X)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) + (j : ℝ) * Metric.infDist X C)
            (unitSphere _) :=
          (hg1.continuousOn.comp (continuous_projNorm E).continuousOn hmaps_s).add
            (continuousOn_const.mul (Metric.continuous_infDist_pt C).continuousOn)
        have hpow_c : ContinuousOn (fun X => ((m (projNorm E X)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) + (j : ℝ) * Metric.infDist X C) ^
            (-((d : ℝ) + 1) - 1)) (unitSphere _) := fun X hX => by
          have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
          exact (hbase_c X hX).rpow_const (Or.inl (regWeight_base_pos hmPos j (by linarith)).ne')
        exact (continuousOn_const.mul hpow_c).mul
          (((continuous_projNorm E).continuousOn.mul (hdg_cont.comp (continuous_projNorm E).continuousOn hmaps_s)).add
            (continuousOn_const.mul (Metric.continuous_infDist_pt C).continuousOn))
      have hw_cont := (regWeight_continuousOn_closedBall (E := E) (C := C) hε_lt.le hmSmooth hmPos j).mono hS_ball
      have htot_c : ContinuousOn (fun X =>
          ((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (f X - c j) ^ 2 -
            regWeight E C m j X * (‖sphericalGrad f X‖ ^ 2 + η))
          (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
        (((continuousOn_const.mul hw_cont).add hdr_cont).mul
          ((hfSmooth.continuous.sub continuous_const).pow 2).continuousOn).sub
          (hw_cont.mul (((hgrad_cont.mono hS_sub).norm.pow 2).add continuousOn_const))
      have hm := htot_c.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · intro j
      exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_pow]
          have hfc : |f X - c j| ≤ 2 * Mf :=
            (abs_sub _ _).trans (by linarith [hMf X hX, hc_bound j])
          refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) hfc 2) (by positivity) (by positivity)
          refine (abs_add_le _ _).trans (add_le_add ?_ (hBw j X hX).2)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
          exact mul_le_mul_of_nonneg_left (hBw j X hX).1 (Nat.cast_nonneg d)
        · rw [abs_mul, abs_of_pos (by positivity : 0 < ‖sphericalGrad f X‖ ^ 2 + η)]
          have hg2 : ‖sphericalGrad f X‖ ^ 2 + η ≤ Mg ^ 2 + η := by
            have := hMg X hX; nlinarith [norm_nonneg (sphericalGrad f X)]
          exact mul_le_mul (hBw j X hX).1 hg2 (by positivity) hBw_pos.le
    · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => by
        have h1 := tendsto_regWeight_atTop (E := E) hCclosed hCne hKeq hε₀ hmPos hX
        have h2 := tendsto_drRegWeight_atTop (E := E) hCclosed hCne hKeq hε₀ hmSmooth hmPos hX
        have hfc : Tendsto (fun j : ℕ => (f X - c j) ^ 2) atTop (𝓝 ((f X) ^ 2)) := by
          simpa using ((tendsto_const_nhds (x := f X)).sub hc_tend).pow 2
        by_cases hXK : X ∈ K
        · simp only [hXK, ↓reduceIte] at h1 h2 ⊢
          exact (((h1.const_mul (d : ℝ)).add h2).mul hfc).sub (h1.mul_const (‖sphericalGrad f X‖ ^ 2 + η))
        · simp only [hXK, ↓reduceIte] at h1 h2 ⊢
          simpa using (((h1.const_mul (d : ℝ)).add h2).mul hfc).sub (h1.mul_const (‖sphericalGrad f X‖ ^ 2 + η))
  -- Pass `j → ∞` on the rim integral via Dominated Convergence:
  have hrim_tend : Tendsto (fun j : ℕ =>
      ∫ X in sphericalCapRim o a, regWeight E C m j X * (f X - c j) ^ 2 ∂(rimMeasure d o a))
      atTop
      (𝓝 (∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (f X) ^ 2 ∂(rimMeasure d o a))) := by
    have hlim_ind : (∫ X in K ∩ sphericalCapRim o a, m (projNorm E X) * (f X) ^ 2 ∂(rimMeasure d o a)) =
        ∫ X in sphericalCapRim o a,
          (if X ∈ K then m (projNorm E X) * (f X) ^ 2 else 0) ∂(rimMeasure d o a) := by
      have hind : (fun X => if X ∈ K then m (projNorm E X) * (f X) ^ 2 else 0) =
          K.indicator (fun X => m (projNorm E X) * (f X) ^ 2) := by ext X; simp [Set.indicator]
      rw [hind, setIntegral_indicator hKmeas, inter_comm]
    rw [hlim_ind]
    have hae_S_rim : ∀ᵐ X ∂((rimMeasure d o a).restrict (sphericalCapRim o a)),
        X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) :=
      (ae_restrict_of_ae (ae_mem_rim_rimMeasure_bbl ho a)).mono fun _ h => h.1
    refine tendsto_integral_of_dominated_convergence (fun _ => Bw * (2 * Mf) ^ 2) ?_
      (integrable_const (Bw * (2 * Mf) ^ 2)) ?_ ?_
    · intro j
      have hw_cont := (regWeight_continuousOn_closedBall (E := E) (C := C) hε_lt.le hmSmooth hmPos j).mono hS_ball
      have htot_c : ContinuousOn (fun X => regWeight E C m j X * (f X - c j) ^ 2)
          (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
        hw_cont.mul ((hfSmooth.continuous.sub continuous_const).pow 2).continuousOn
      have hsupp_rim : ∀ᵐ X ∂(rimMeasure d o a), X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) :=
        (ae_mem_rim_rimMeasure_bbl ho a).mono fun _ h => h.1
      have hm := htot_c.aestronglyMeasurable (μ := rimMeasure d o a) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem hsupp_rim] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · intro j
      exact hae_S_rim.mono fun X hX => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hfc : |f X - c j| ≤ 2 * Mf := (abs_sub _ _).trans (by linarith [hMf X hX, hc_bound j])
        exact mul_le_mul (hBw j X hX).1 (pow_le_pow_left₀ (abs_nonneg _) hfc 2) (by positivity) hBw_pos.le
    · exact hae_S_rim.mono fun X hX => by
        have h1 := tendsto_regWeight_atTop (E := E) hCclosed hCne hKeq hε₀ hmPos hX
        have hfc : Tendsto (fun j : ℕ => (f X - c j) ^ 2) atTop (𝓝 ((f X) ^ 2)) := by
          simpa using ((tendsto_const_nhds (x := f X)).sub hc_tend).pow 2
        by_cases hXK : X ∈ K
        · simp only [hXK, ↓reduceIte] at h1 ⊢
          exact h1.mul hfc
        · simp only [hXK, ↓reduceIte] at h1 ⊢
          simpa using h1.mul hfc
  exact le_of_tendsto (hvol_tend.add (hrim_tend.const_mul (Real.cot a))) (Eventually.of_forall hj_le)

end BezdekCap
