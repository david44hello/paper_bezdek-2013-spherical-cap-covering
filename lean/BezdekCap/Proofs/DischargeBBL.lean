/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Hypotheses
public import BezdekCap.Proofs.DischargeBBL1D
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory Filter
open scoped ENNReal

/-! ### Part 1: N-dimensional critical Borell--Brascamp--Lieb by coordinate induction -/

/-- Critical `N`-dimensional Borell--Brascamp--Lieb inequality (`p = -1 / N`) on `Fin N → ℝ`
    for `N = n + 1 ≥ 1`, proved by induction on `n` using `bbl_1d_crit` (base case `n = 0`)
    and `bbl_1d_subcrit` (inductive step `n → n + 1`). -/
theorem bbl_pi_crit : ∀ (n : ℕ) {lam : ℝ}, 0 < lam → lam < 1 →
    ∀ {f g h : (Fin (n + 1) → ℝ) → ℝ≥0∞},
      Measurable f → Measurable g → Measurable h →
      (∀ x, f x < ⊤) → (∀ y, g y < ⊤) →
      ∫⁻ x, f x < ⊤ → ∫⁻ y, g y < ⊤ →
      (∀ x y, 0 < f x → 0 < g y →
        ENNReal.ofReal (powerMean (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ)) lam (f x).toReal (g y).toReal) ≤
          h ((1 - lam) • x + lam • y)) →
      min (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z
  | 0, lam, hl0, hl1, f, g, h, hf, hg, hh, hf_fin, hg_fin, hAtop, hBtop, hbbl => by
      let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
      have he : MeasurePreserving e volume volume :=
        measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))
      have he_symm : MeasurePreserving e.symm volume volume := he.symm
      have hf' : Measurable (f ∘ e.symm) := hf.comp e.symm.measurable
      have hg' : Measurable (g ∘ e.symm) := hg.comp e.symm.measurable
      have hh' : Measurable (h ∘ e.symm) := hh.comp e.symm.measurable
      have hA_eq : ∫⁻ x, (f ∘ e.symm) x = ∫⁻ z, f z := he_symm.lintegral_comp hf
      have hB_eq : ∫⁻ y, (g ∘ e.symm) y = ∫⁻ z, g z := he_symm.lintegral_comp hg
      have hC_eq : ∫⁻ w, (h ∘ e.symm) w = ∫⁻ z, h z := he_symm.lintegral_comp hh
      rw [← hA_eq, ← hB_eq, ← hC_eq]
      refine bbl_1d_crit hl0 hl1 hf' hg' hh'
        (fun x => hf_fin (e.symm x)) (fun y => hg_fin (e.symm y))
        (hA_eq.symm ▸ hAtop) (hB_eq.symm ▸ hBtop) ?_
      intro x y hx hy
      have hlin : e.symm ((1 - lam) * x + lam * y) = (1 - lam) • e.symm x + lam • e.symm y := by
        ext i; simp [e, MeasurableEquiv.piUnique]
      have hp_eq : -(1 : ℝ) / ((0 + 1 : ℕ) : ℝ) = -1 := by norm_num
      change ENNReal.ofReal (powerMean (-1) lam (f (e.symm x)).toReal (g (e.symm y)).toReal) ≤
        h (e.symm ((1 - lam) * x + lam * y))
      rw [hlin, ← hp_eq]
      exact hbbl (e.symm x) (e.symm y) hx hy
  | n + 1, lam, hl0, hl1, f, g, h, hf, hg, hh, hf_fin, hg_fin, hAtop, hBtop, hbbl => by
      let e : (Fin (n + 2) → ℝ) ≃ᵐ ℝ × (Fin (n + 1) → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0
      have he : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0
      have he_symm : MeasurePreserving e.symm volume volume := he.symm
      set F' : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun z' => ∫⁻ x : ℝ, f (e.symm (x, z'))
      set G' : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun z' => ∫⁻ y : ℝ, g (e.symm (y, z'))
      set H' : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun z' => ∫⁻ w : ℝ, h (e.symm (w, z'))
      have hF'_meas : Measurable F' := (hf.comp e.symm.measurable).lintegral_prod_left'
      have hG'_meas : Measurable G' := (hg.comp e.symm.measurable).lintegral_prod_left'
      have hH'_meas : Measurable H' := (hh.comp e.symm.measurable).lintegral_prod_left'
      have hF'_int : ∫⁻ z', F' z' = ∫⁻ z, f z := by
        rw [← he_symm.lintegral_comp hf]
        exact (lintegral_prod_symm _ (hf.comp e.symm.measurable).aemeasurable).symm
      have hG'_int : ∫⁻ z', G' z' = ∫⁻ z, g z := by
        rw [← he_symm.lintegral_comp hg]
        exact (lintegral_prod_symm _ (hg.comp e.symm.measurable).aemeasurable).symm
      have hH'_int : ∫⁻ z', H' z' = ∫⁻ z, h z := by
        rw [← he_symm.lintegral_comp hh]
        exact (lintegral_prod_symm _ (hh.comp e.symm.measurable).aemeasurable).symm
      -- Zero out the null set where slice integrals equal ⊤.
      set Sf : Set (Fin (n + 1) → ℝ) := {z' | F' z' = ⊤}
      set Sg : Set (Fin (n + 1) → ℝ) := {z' | G' z' = ⊤}
      have hSf_meas : MeasurableSet Sf := hF'_meas (measurableSet_singleton ⊤)
      have hSg_meas : MeasurableSet Sg := hG'_meas (measurableSet_singleton ⊤)
      set F₀ : (Fin (n + 1) → ℝ) → ℝ≥0∞ := Sfᶜ.indicator F'
      set G₀ : (Fin (n + 1) → ℝ) → ℝ≥0∞ := Sgᶜ.indicator G'
      have hF₀_meas : Measurable F₀ := hF'_meas.indicator hSf_meas.compl
      have hG₀_meas : Measurable G₀ := hG'_meas.indicator hSg_meas.compl
      have hF₀_fin : ∀ z', F₀ z' < ⊤ := by
        intro z'
        by_cases hz : z' ∈ Sf
        · simp [F₀, hz]
        · have : F' z' ≠ ⊤ := hz
          simp [F₀, hz, lt_top_iff_ne_top.mpr this]
      have hG₀_fin : ∀ z', G₀ z' < ⊤ := by
        intro z'
        by_cases hz : z' ∈ Sg
        · simp [G₀, hz]
        · have : G' z' ≠ ⊤ := hz
          simp [G₀, hz, lt_top_iff_ne_top.mpr this]
      have hF₀_ae : F₀ =ᵐ[volume] F' := by
        have hlt : ∀ᵐ z' ∂volume, F' z' < ⊤ := ae_lt_top hF'_meas (hF'_int.symm ▸ hAtop).ne
        filter_upwards [hlt] with z' hz'
        have : z' ∉ Sf := hz'.ne
        simp [F₀, this]
      have hG₀_ae : G₀ =ᵐ[volume] G' := by
        have hlt : ∀ᵐ z' ∂volume, G' z' < ⊤ := ae_lt_top hG'_meas (hG'_int.symm ▸ hBtop).ne
        filter_upwards [hlt] with z' hz'
        have : z' ∉ Sg := hz'.ne
        simp [G₀, this]
      have hF₀_int : ∫⁻ z', F₀ z' = ∫⁻ z, f z := by
        rw [lintegral_congr_ae hF₀_ae, hF'_int]
      have hG₀_int : ∫⁻ z', G₀ z' = ∫⁻ z, g z := by
        rw [lintegral_congr_ae hG₀_ae, hG'_int]
      rw [← hF₀_int, ← hG₀_int, ← hH'_int]
      refine bbl_pi_crit n hl0 hl1 hF₀_meas hG₀_meas hH'_meas
        hF₀_fin hG₀_fin (hF₀_int.symm ▸ hAtop) (hG₀_int.symm ▸ hBtop) ?_
      intro z₀' z₁' hz₀ hz₁
      have hz₀_not : z₀' ∉ Sf := by
        intro hmem; simp [F₀, hmem] at hz₀
      have hz₁_not : z₁' ∉ Sg := by
        intro hmem; simp [G₀, hmem] at hz₁
      have hF₀_eq : F₀ z₀' = F' z₀' := by simp [F₀, hz₀_not]
      have hG₀_eq : G₀ z₁' = G' z₁' := by simp [G₀, hz₁_not]
      rw [hF₀_eq] at hz₀ ⊢
      rw [hG₀_eq] at hz₁ ⊢
      have hF'z₀_top : F' z₀' < ⊤ := lt_top_iff_ne_top.mpr hz₀_not
      have hG'z₁_top : G' z₁' < ⊤ := lt_top_iff_ne_top.mpr hz₁_not
      set p : ℝ := -(1 : ℝ) / ((n + 2 : ℕ) : ℝ)
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hp_lt : p < 0 := div_neg_of_neg_of_pos (by norm_num) hn2_pos
      have hp_gt : -1 < p := by
        simp only [p]
        rw [lt_div_iff₀ hn2_pos]
        have : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos n)
        linarith
      have hq_eq : p / (1 + p) = -(1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        simp only [p]
        have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have h1 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by linarith
        have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn1_pos.ne'
        field_simp [h1, h2]
        ring
      rw [← hq_eq]
      have hf_slice : Measurable (fun x : ℝ => f (e.symm (x, z₀'))) :=
        hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
      have hg_slice : Measurable (fun y : ℝ => g (e.symm (y, z₁'))) :=
        hg.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
      have hh_slice : Measurable (fun w : ℝ => h (e.symm (w, (1 - lam) • z₀' + lam • z₁'))) :=
        hh.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
      refine bbl_1d_subcrit hp_gt hp_lt hl0 hl1 hf_slice hg_slice hh_slice
        (fun x => hf_fin _) (fun y => hg_fin _) hz₀ hF'z₀_top hz₁ hG'z₁_top ?_
      intro x y hx hy
      have hlin : e.symm ((1 - lam) * x + lam * y, (1 - lam) • z₀' + lam • z₁') =
          (1 - lam) • e.symm (x, z₀') + lam • e.symm (y, z₁') := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [e, MeasurableEquiv.piFinSuccAbove]
        · simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [hlin]
      exact hbbl (e.symm (x, z₀')) (e.symm (y, z₁')) hx hy

/-! ### Part 2: Discharge of `BorellBrascampLiebMarginal` -/

/-- Proof of the critical Borell--Brascamp--Lieb marginal quasiconcavity inequality
    (`BorellBrascampLiebMarginal`) via 1D Brunn--Minkowski, layer-cake integration,
    reverse Hölder, and coordinate induction. -/
theorem borell_brascamp_lieb_marginal_proved : BorellBrascampLiebMarginal := by
  intro N hN δ hδ F hF_nonneg hF_int hF_bbl t₀ t₁ lam ht₀ ht₁ hl0 hl1
  classical
  -- Boundary cases lam = 0 and lam = 1 are immediate.
  rcases eq_or_lt_of_le hl0 with rfl | hl0'
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact min_le_left _ _
  rcases eq_or_lt_of_le hl1 with rfl | hl1'
  · simp only [sub_self, zero_mul, one_mul, zero_add]
    exact min_le_right _ _
  -- Write N = n + 1.
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have ht_lam : (1 - lam) * t₀ + lam * t₁ ∈ Icc (-δ) δ := by
    refine ⟨?_, ?_⟩
    · nlinarith [ht₀.1, ht₁.1]
    · nlinarith [ht₀.2, ht₁.2]
  -- Pull back from EuclideanSpace ℝ (Fin (n + 1)) to (Fin (n + 1) → ℝ) via volume-preserving toLp.
  let e : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
  set f_r : (Fin (n + 1) → ℝ) → ℝ := fun x => F (e x) t₀
  set g_r : (Fin (n + 1) → ℝ) → ℝ := fun y => F (e y) t₁
  set h_r : (Fin (n + 1) → ℝ) → ℝ := fun z => F (e z) ((1 - lam) * t₀ + lam * t₁)
  have hf_int : Integrable f_r volume := (he.integrable_comp_emb e.measurableEmbedding).mpr (hF_int t₀ ht₀)
  have hg_int : Integrable g_r volume := (he.integrable_comp_emb e.measurableEmbedding).mpr (hF_int t₁ ht₁)
  have hh_int : Integrable h_r volume :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr (hF_int _ ht_lam)
  have hIf : ∫ z, F z t₀ = ∫ x, f_r x := (he.integral_comp' (g := fun z => F z t₀)).symm
  have hIg : ∫ z, F z t₁ = ∫ y, g_r y := (he.integral_comp' (g := fun z => F z t₁)).symm
  have hIh : ∫ z, F z ((1 - lam) * t₀ + lam * t₁) = ∫ w, h_r w :=
    (he.integral_comp' (g := fun z => F z ((1 - lam) * t₀ + lam * t₁))).symm
  rw [hIf, hIg, hIh]
  -- Build Borel-measurable ENNReal versions f_e ≤ ofReal ∘ f_r, g_e ≤ ofReal ∘ g_r, ofReal ∘ h_r ≤ h_e.
  set f_m := hf_int.aestronglyMeasurable.aemeasurable.mk f_r
  set g_m := hg_int.aestronglyMeasurable.aemeasurable.mk g_r
  set h_m := hh_int.aestronglyMeasurable.aemeasurable.mk h_r
  have hf_m_meas : Measurable f_m := hf_int.aestronglyMeasurable.aemeasurable.measurable_mk
  have hg_m_meas : Measurable g_m := hg_int.aestronglyMeasurable.aemeasurable.measurable_mk
  have hh_m_meas : Measurable h_m := hh_int.aestronglyMeasurable.aemeasurable.measurable_mk
  have hf_ae : f_r =ᵐ[volume] f_m := hf_int.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hg_ae : g_r =ᵐ[volume] g_m := hg_int.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hh_ae : h_r =ᵐ[volume] h_m := hh_int.aestronglyMeasurable.aemeasurable.ae_eq_mk
  obtain ⟨Nf, hNf_sub, hNf_meas, hNf_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hf_ae)
  obtain ⟨Ng, hNg_sub, hNg_meas, hNg_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hg_ae)
  obtain ⟨Nh, hNh_sub, hNh_meas, hNh_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hh_ae)
  set f_e : (Fin (n + 1) → ℝ) → ℝ≥0∞ := Nfᶜ.indicator (fun x => ENNReal.ofReal (f_m x))
  set g_e : (Fin (n + 1) → ℝ) → ℝ≥0∞ := Ngᶜ.indicator (fun y => ENNReal.ofReal (g_m y))
  set h_e : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun z => if z ∈ Nh then ⊤ else ENNReal.ofReal (h_m z)
  have hf_e_meas : Measurable f_e := (ENNReal.measurable_ofReal.comp hf_m_meas).indicator hNf_meas.compl
  have hg_e_meas : Measurable g_e := (ENNReal.measurable_ofReal.comp hg_m_meas).indicator hNg_meas.compl
  have hh_e_meas : Measurable h_e :=
    Measurable.ite hNh_meas measurable_const (ENNReal.measurable_ofReal.comp hh_m_meas)
  have hf_e_fin : ∀ x, f_e x < ⊤ := fun x => by
    by_cases hx : x ∈ Nf <;> simp [f_e, hx, ENNReal.ofReal_lt_top]
  have hg_e_fin : ∀ y, g_e y < ⊤ := fun y => by
    by_cases hy : y ∈ Ng <;> simp [g_e, hy, ENNReal.ofReal_lt_top]
  have hf_e_ae : f_e =ᵐ[volume] fun x => ENNReal.ofReal (f_r x) := by
    have hnot : ∀ᵐ x ∂volume, x ∉ Nf := by rw [ae_iff]; simpa using hNf_zero
    filter_upwards [hnot] with x hx
    have hEq : f_r x = f_m x := by
      by_contra hne; exact hx (hNf_sub hne)
    simp [f_e, hx, hEq]
  have hg_e_ae : g_e =ᵐ[volume] fun y => ENNReal.ofReal (g_r y) := by
    have hnot : ∀ᵐ y ∂volume, y ∉ Ng := by rw [ae_iff]; simpa using hNg_zero
    filter_upwards [hnot] with y hy
    have hEq : g_r y = g_m y := by
      by_contra hne; exact hy (hNg_sub hne)
    simp [g_e, hy, hEq]
  have hh_e_ae : h_e =ᵐ[volume] fun z => ENNReal.ofReal (h_r z) := by
    have hnot : ∀ᵐ z ∂volume, z ∉ Nh := by rw [ae_iff]; simpa using hNh_zero
    filter_upwards [hnot] with z hz
    have hEq : h_r z = h_m z := by
      by_contra hne; exact hz (hNh_sub hne)
    simp [h_e, hz, hEq]
  have hf_int_eq : ∫⁻ x, f_e x = ENNReal.ofReal (∫ x, f_r x) := by
    rw [lintegral_congr_ae hf_e_ae,
        ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun x => hF_nonneg _ _)]
  have hg_int_eq : ∫⁻ y, g_e y = ENNReal.ofReal (∫ y, g_r y) := by
    rw [lintegral_congr_ae hg_e_ae,
        ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun y => hF_nonneg _ _)]
  have hh_int_eq : ∫⁻ z, h_e z = ENNReal.ofReal (∫ z, h_r z) := by
    rw [lintegral_congr_ae hh_e_ae,
        ← ofReal_integral_eq_lintegral_ofReal hh_int (Eventually.of_forall fun z => hF_nonneg _ _)]
  -- Verify the BBL hypothesis for f_e, g_e, h_e.
  have hbbl_e : ∀ x y, 0 < f_e x → 0 < g_e y →
      ENNReal.ofReal (powerMean (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ)) lam (f_e x).toReal (g_e y).toReal) ≤
        h_e ((1 - lam) • x + lam • y) := by
    intro x y hx hy
    have hx_not : x ∉ Nf := by intro hmem; simp [f_e, hmem] at hx
    have hy_not : y ∉ Ng := by intro hmem; simp [g_e, hmem] at hy
    have hfx_eq : f_r x = f_m x := by by_contra hne; exact hx_not (hNf_sub hne)
    have hgy_eq : g_r y = g_m y := by by_contra hne; exact hy_not (hNg_sub hne)
    have hfe_val : f_e x = ENNReal.ofReal (f_r x) := by simp [f_e, hx_not, hfx_eq]
    have hge_val : g_e y = ENNReal.ofReal (g_r y) := by simp [g_e, hy_not, hgy_eq]
    rw [hfe_val] at hx ⊢
    rw [hge_val] at hy ⊢
    have hfx_pos : 0 < f_r x := ENNReal.ofReal_pos.mp hx
    have hgy_pos : 0 < g_r y := ENNReal.ofReal_pos.mp hy
    rw [ENNReal.toReal_ofReal hfx_pos.le, ENNReal.toReal_ofReal hgy_pos.le]
    have hpm_eq : powerMean (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ)) lam (f_r x) (g_r y) =
        ((1 - lam) * (f_r x) ^ (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ)) +
          lam * (g_r y) ^ (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ^ (-((n + 1 : ℕ) : ℝ)) := by
      unfold powerMean
      have hexp : 1 / (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ)) = -((n + 1 : ℕ) : ℝ) := by
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      rw [hexp]
    rw [hpm_eq]
    have hlin : e ((1 - lam) • x + lam • y) = (1 - lam) • e x + lam • e y := by
      ext i; rfl
    have hineq := hF_bbl (e x) (e y) t₀ t₁ lam ht₀ ht₁ hl0' hl1' hfx_pos hgy_pos
    rw [← hlin] at hineq
    have hh_le : ENNReal.ofReal (h_r ((1 - lam) • x + lam • y)) ≤
        h_e ((1 - lam) • x + lam • y) := by
      by_cases hz : ((1 - lam) • x + lam • y) ∈ Nh
      · simp [h_e, hz]
      · have hEq : h_r ((1 - lam) • x + lam • y) = h_m ((1 - lam) • x + lam • y) := by
          by_contra hne; exact hz (hNh_sub hne)
        simp [h_e, hz, hEq]
    exact le_trans (ENNReal.ofReal_le_ofReal hineq) hh_le
  have hmain := bbl_pi_crit n hl0' hl1' hf_e_meas hg_e_meas hh_e_meas
    hf_e_fin hg_e_fin (hf_int_eq.symm ▸ ENNReal.ofReal_lt_top)
    (hg_int_eq.symm ▸ ENNReal.ofReal_lt_top) hbbl_e
  rw [hf_int_eq, hg_int_eq, hh_int_eq] at hmain
  have hIf_nn : 0 ≤ ∫ x, f_r x := integral_nonneg fun x => hF_nonneg _ _
  have hIg_nn : 0 ≤ ∫ y, g_r y := integral_nonneg fun y => hF_nonneg _ _
  have hIh_nn : 0 ≤ ∫ z, h_r z := integral_nonneg fun z => hF_nonneg _ _
  rw [← ENNReal.ofReal_min] at hmain
  exact (ENNReal.ofReal_le_ofReal_iff hIh_nn).mp hmain

end BezdekCap
