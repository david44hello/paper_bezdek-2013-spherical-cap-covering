/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.BasicGeo

@[expose] public section

noncomputable section

namespace BezdekCap

open Set BigOperators
open scoped InnerProductSpace

section CylinderLift

/-- Embed `ℝ^{d+1}` into `ℝ^{d+2}` by appending a `0` in the last coordinate. -/
def liftVec {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.snoc y.ofLp 0)

/-- Project `ℝ^{d+2}` to `ℝ^{d+1}` by dropping the last coordinate. -/
def projInit {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.init z.ofLp)

/-- Construct `(y, t) ∈ ℝ^{d+2}` from `y ∈ ℝ^{d+1}` and `t ∈ ℝ`. -/
def snocVec {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.snoc y.ofLp t)

lemma projInit_snocVec {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    projInit (snocVec y t) = y := by
  ext i
  simp [projInit, snocVec, Fin.init_snoc]

lemma snocVec_projInit_last {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 2))) :
    snocVec (projInit z) (z (Fin.last (d + 1))) = z := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocVec, projInit]
  · intro j
    simp [snocVec, projInit, Fin.init]

lemma inner_snocVec {d : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (d + 1))) (t₁ t₂ : ℝ) :
    ⟪snocVec y₁ t₁, snocVec y₂ t₂⟫_ℝ = ⟪y₁, y₂⟫_ℝ + t₁ * t₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [snocVec, mul_comm]

lemma inner_liftVec_right {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 2)))
    (o : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪z, liftVec o⟫_ℝ = ⟪projInit z, o⟫_ℝ := by
  conv_lhs => rw [← snocVec_projInit_last z]
  change ⟪snocVec (projInit z) (z (Fin.last (d + 1))), snocVec o 0⟫_ℝ = ⟪projInit z, o⟫_ℝ
  rw [inner_snocVec, mul_zero, add_zero]

lemma norm_sq_snocVec {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    ‖snocVec y t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_snocVec, real_inner_self_eq_norm_sq]
  ring

lemma norm_sq_projInit_add_last {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖projInit z‖ ^ 2 + (z (Fin.last (d + 1))) ^ 2 = ‖z‖ ^ 2 := by
  have h := norm_sq_snocVec (projInit z) (z (Fin.last (d + 1)))
  rw [snocVec_projInit_last] at h
  exact h.symm

lemma norm_projInit_le {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖projInit z‖ ≤ ‖z‖ := by
  have h := norm_sq_projInit_add_last z
  nlinarith [norm_nonneg (projInit z), norm_nonneg z, sq_nonneg (z (Fin.last (d + 1)))]

lemma liftVec_mem_unitSphere {d : ℕ} {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    liftVec o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 2))) := by
  rw [mem_unitSphere_iff]
  have hsq : ‖liftVec o‖ ^ 2 = 1 := by
    change ‖snocVec o 0‖ ^ 2 = 1
    rw [norm_sq_snocVec, mem_unitSphere_iff.mp ho]
    norm_num
  nlinarith [norm_nonneg (liftVec o)]

lemma continuous_projInit {d : ℕ} :
    Continuous (projInit (d := d)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun z' hz' => ?_⟩
  rw [dist_eq_norm] at hz' ⊢
  have hsub : projInit z' - projInit z = projInit (z' - z) := by
    ext i; simp [projInit, Fin.init]
  rw [hsub]
  exact lt_of_le_of_lt (norm_projInit_le (z' - z)) hz'

lemma projInit_add {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (d + 2))) :
    projInit (z₁ + z₂) = projInit z₁ + projInit z₂ := by
  ext i; simp [projInit, Fin.init]

lemma projInit_smul {d : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin (d + 2))) :
    projInit (c • z) = c • projInit z := by
  ext i; simp [projInit, Fin.init]

lemma isClosedConvexCone_preimage_projInit {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hC : IsClosedConvexCone C) :
    IsClosedConvexCone (projInit ⁻¹' C) := by
  refine ⟨hC.1.preimage continuous_projInit, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [mem_preimage] at hx hy ⊢
    rw [projInit_add, projInit_smul, projInit_smul]
    exact hC.2.1 hx hy ha hb hab
  · intro x hx t ht
    simp only [mem_preimage] at hx ⊢
    rw [projInit_smul]
    exact hC.2.2 _ hx t ht

/-- Named step 1 of the cylinder lift (Theorem 1.1 / Remark 3.2): Coverage of `B_{S^{d+1}}(o, a)`. -/
lemma dimDescent_coverage
    {d : ℕ} {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (C : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hCcone : ∀ i, IsClosedConvexCone (C i))
    (hcov : sphericalCap o a ⊆ ⋃ i, (C i ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))) :
    sphericalCap (liftVec o) a ⊆
      ⋃ i, ((projInit ⁻¹' C i) ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 2)))) ∩
        sphericalCap (liftVec o) a := by
  intro z hz
  have hcos_nonneg : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩
  set y := projInit z with hy_def
  by_cases hy : y = 0
  · have hyo : ⟪z, liftVec o⟫_ℝ = 0 := by rw [inner_liftVec_right, ← hy_def, hy, inner_zero_left]
    have hcos0 : Real.cos a = 0 := le_antisymm (by linarith [hz.2]) hcos_nonneg
    obtain ⟨i0, hi0⟩ := mem_iUnion.mp (hcov (mem_sphericalCap_self ho))
    have h0C : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ C i0 := by
      have := (hCcone i0).2.2 o hi0.1 0 le_rfl
      simpa using this
    refine mem_iUnion.mpr ⟨i0, ⟨⟨?_, hz.1⟩, hz⟩⟩
    show projInit z ∈ C i0
    rw [← hy_def, hy]
    exact h0C
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hy_le : ‖y‖ ≤ 1 := by
      calc ‖y‖ ≤ ‖z‖ := norm_projInit_le z
        _ = 1 := mem_unitSphere_iff.mp hz.1
    let yhat : EuclideanSpace ℝ (Fin (d + 1)) := ‖y‖⁻¹ • y
    have hyhat_unit : yhat ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ (ne_of_gt hy_pos)]
    have hyhat_cap : yhat ∈ sphericalCap o a := by
      refine ⟨hyhat_unit, ?_⟩
      rw [inner_smul_left]
      simp only [conj_trivial]
      have h1 : Real.cos a ≤ ⟪y, o⟫_ℝ := by
        simpa [y, inner_liftVec_right] using hz.2
      calc Real.cos a = 1 * Real.cos a := (one_mul _).symm
        _ ≤ ‖y‖⁻¹ * Real.cos a := mul_le_mul_of_nonneg_right
            ((one_le_inv₀ hy_pos).mpr hy_le) hcos_nonneg
        _ ≤ ‖y‖⁻¹ * ⟪y, o⟫_ℝ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hy_pos.le)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hyhat_cap)
    have hyC : y ∈ C i := by
      have hsm := (hCcone i).2.2 yhat hi.1 ‖y‖ hy_pos.le
      have hy_eq : ‖y‖ • yhat = y := by
        simp [yhat, smul_smul, mul_inv_cancel₀ (ne_of_gt hy_pos)]
      rwa [hy_eq] at hsm
    exact mem_iUnion.mpr ⟨i, ⟨⟨hyC, hz.1⟩, hz⟩⟩

/-- Named step 2 of the cylinder lift (Theorem 1.1 / Remark 3.2): Inradius domination
    `r(K_i ∩ B_{S^d}(o, a)) ≥ r(K̃_i)`. -/
lemma dimDescent_inradius_domination
    {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hCcone : IsClosedConvexCone C) :
    sphericalInradius (((projInit ⁻¹' C) ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 2)))) ∩
        sphericalCap (liftVec o) a) ≤
      sphericalInradius ((C ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) ∩ sphericalCap o a) := by
  let Ktilde : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
    ((projInit ⁻¹' C) ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 2)))) ∩ sphericalCap (liftVec o) a
  let Kclip : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    (C ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) ∩ sphericalCap o a
  have hdim' : (2 : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 2))) :=
    rank_euclideanSpace_ge_two (by omega)
  by_cases hne : {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧
      ∃ p ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 2))), sphericalCap p r ⊆ Ktilde}.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨hr0, hrpi, p, hp, hsub⟩
    by_cases hr_zero : r = 0
    · rw [hr_zero]; exact sphericalInradius_nonneg Kclip
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have hcap_sub : sphericalCap p r ⊆ sphericalCap (liftVec o) a :=
        hsub.trans inter_subset_right
      obtain ⟨hr_le_a, hcos_ar⟩ := cos_sub_le_inner_of_sphericalCap_subset_cap hdim'
        hp (liftVec_mem_unitSphere ho) hr0 hrpi ha0 ha hcap_sub
      have hcos_pos : 0 < Real.cos (a - r) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      let y₀ := projInit p
      let t₀ := p (Fin.last (d + 1))
      have hy₀_inner : 0 < ⟪y₀, o⟫_ℝ := by
        have := hcos_ar
        rw [inner_liftVec_right] at this
        linarith
      have hy₀_ne : y₀ ≠ 0 := by
        intro h; rw [h, inner_zero_left] at hy₀_inner; linarith
      have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀_ne
      have hy₀_le : ‖y₀‖ ≤ 1 := by
        calc ‖y₀‖ ≤ ‖p‖ := norm_projInit_le p
          _ = 1 := mem_unitSphere_iff.mp hp
      have hp_sq : ‖y₀‖ ^ 2 + t₀ ^ 2 = 1 := by
        have := norm_sq_projInit_add_last p
        rw [mem_unitSphere_iff.mp hp, one_pow] at this
        exact this
      let q : EuclideanSpace ℝ (Fin (d + 1)) := ‖y₀‖⁻¹ • y₀
      have hq : q ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
        rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hy₀_pos.le), inv_mul_cancel₀ (ne_of_gt hy₀_pos)]
      refine le_sphericalInradius hr0 hrpi hq ?_
      intro x hx
      let z : EuclideanSpace ℝ (Fin (d + 2)) := snocVec (‖y₀‖ • x) t₀
      have hz_unit : z ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 2))) := by
        rw [mem_unitSphere_iff]
        have hsq : ‖z‖ ^ 2 = 1 := by
          rw [norm_sq_snocVec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy₀_pos.le,
            mem_unitSphere_iff.mp hx.1, mul_one, hp_sq]
        nlinarith [norm_nonneg z]
      have hzp : Real.cos r ≤ ⟪z, p⟫_ℝ := by
        have hp_eq : p = snocVec y₀ t₀ := (snocVec_projInit_last p).symm
        conv_rhs => rw [hp_eq]
        rw [inner_snocVec, inner_smul_left]
        simp only [conj_trivial]
        have hy₀_eq : y₀ = ‖y₀‖ • q := by
          simp [q, smul_smul, mul_inv_cancel₀ (ne_of_gt hy₀_pos)]
        have hx_y₀ : ⟪x, y₀⟫_ℝ = ‖y₀‖ * ⟪x, q⟫_ℝ := by
          conv_lhs => rw [hy₀_eq]
          rw [inner_smul_right]
        rw [hx_y₀]
        have hcos_le1 : Real.cos r ≤ 1 := Real.cos_le_one r
        nlinarith [hx.2, sq_nonneg ‖y₀‖, sq_nonneg t₀]
      have hz_in : z ∈ Ktilde := hsub ⟨hz_unit, hzp⟩
      have hsm_C : ‖y₀‖ • x ∈ C := by
        have := hz_in.1.1
        rwa [mem_preimage, projInit_snocVec] at this
      have hx_C : x ∈ C := by
        have := hCcone.2.2 (‖y₀‖ • x) hsm_C ‖y₀‖⁻¹ (inv_nonneg.mpr hy₀_pos.le)
        rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hy₀_pos), one_smul] at this
      have hx_cap : x ∈ sphericalCap o a := by
        refine ⟨hx.1, ?_⟩
        have hzo : Real.cos a ≤ ⟪z, liftVec o⟫_ℝ := hz_in.2.2
        rw [inner_liftVec_right, projInit_snocVec, inner_smul_left] at hzo
        simp only [conj_trivial] at hzo
        have hcos_a0 : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩
        calc Real.cos a = 1 * Real.cos a := (one_mul _).symm
          _ ≤ ‖y₀‖⁻¹ * Real.cos a := mul_le_mul_of_nonneg_right
              ((one_le_inv₀ hy₀_pos).mpr hy₀_le) hcos_a0
          _ ≤ ‖y₀‖⁻¹ * (‖y₀‖ * ⟪x, o⟫_ℝ) := mul_le_mul_of_nonneg_left hzo (inv_nonneg.mpr hy₀_pos.le)
          _ = ⟪x, o⟫_ℝ := by field_simp [ne_of_gt hy₀_pos]
      exact ⟨⟨hx_C, hx.1⟩, hx_cap⟩
  · rw [sphericalInradius, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact sphericalInradius_nonneg Kclip

/-- Remark 3.2 (Dimensional descent: Bezdek's cap-clipped covering inequality for radius `a`
    on `S^{d+1}` implies it for the same radius `a` on `S^d`, for every `d ≥ 2`). -/
theorem remark_3_2_dimensional_descent_proved
    {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    (hUp : ∀ (o' : EuclideanSpace ℝ (Fin (d + 2))),
      o' ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 2))) →
      ∀ (m : ℕ) (K' : Fin m → Set (EuclideanSpace ℝ (Fin (d + 2)))),
        (∀ i, IsClosedSphericallyConvex (K' i)) →
        sphericalCap o' a ⊆ ⋃ i, K' i →
        a ≤ ∑ i, sphericalInradius (K' i ∩ sphericalCap o' a)) :
    ∀ (o : EuclideanSpace ℝ (Fin (d + 1))),
      o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) →
      ∀ (m : ℕ) (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1)))),
        (∀ i, IsClosedSphericallyConvex (K i)) →
        sphericalCap o a ⊆ ⋃ i, K i →
        a ≤ ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  intro o ho m K hK hcov
  -- Extract closed convex cones C i for the clipped pieces K i ∩ B(o, a)
  have hKclip : ∀ i, IsClosedSphericallyConvex (K i ∩ sphericalCap o a) :=
    fun i => isClosedSphericallyConvex_clip ho ha0 ha (hK i)
  choose C w hCcone hw hCw hCeq using hKclip
  let o' := liftVec o
  have ho' : o' ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 2))) := liftVec_mem_unitSphere ho
  let K' : Fin m → Set (EuclideanSpace ℝ (Fin (d + 2))) := fun i =>
    ((projInit ⁻¹' C i) ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 2)))) ∩ sphericalCap o' a
  have hK'_conv : ∀ i, IsClosedSphericallyConvex (K' i) := by
    intro i
    have hcone_cap : IsClosedConvexCone {z : EuclideanSpace ℝ (Fin (d + 2)) |
        Real.cos a * ‖z‖ ≤ ⟪z, o'⟫_ℝ} := isClosedConvexCone_capCone (le_of_lt ha0) ha
    refine ⟨(projInit ⁻¹' C i) ∩ {z | Real.cos a * ‖z‖ ≤ ⟪z, o'⟫_ℝ}, o',
      isClosedConvexCone_inter (isClosedConvexCone_preimage_projInit (hCcone i)) hcone_cap, ho',
      ?_, ?_⟩
    · intro z hz
      have hcos0 : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩
      exact le_trans (mul_nonneg hcos0 (norm_nonneg z)) hz.2
    · ext z
      simp only [K', sphericalCap, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, _, h4⟩
        exact ⟨⟨h1, by simpa [mem_unitSphere_iff.mp h2] using h4⟩, h2⟩
      · rintro ⟨⟨h1, h4⟩, h2⟩
        exact ⟨⟨h1, h2⟩, h2, by simpa [mem_unitSphere_iff.mp h2] using h4⟩
  have hcov_C : sphericalCap o a ⊆ ⋃ i, (C i ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [← hCeq i]
    exact ⟨hi, hx⟩
  have hcov' : sphericalCap o' a ⊆ ⋃ i, K' i :=
    dimDescent_coverage ha0 ha ho C hCcone hcov_C
  have hup := hUp o' ho' m K' hK'_conv hcov'
  refine le_trans hup (Finset.sum_le_sum fun i _ => ?_)
  have hK'_idem : K' i ∩ sphericalCap o' a = K' i := inter_eq_left.mpr inter_subset_right
  rw [hK'_idem]
  have hdom := dimDescent_inradius_domination (by omega) ha0 ha ho (hCcone i)
  have hCeq_clip : (C i ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) ∩ sphericalCap o a =
      K i ∩ sphericalCap o a := by
    rw [← hCeq i]
    exact inter_eq_left.mpr inter_subset_right
  rwa [hCeq_clip] at hdom

end CylinderLift

end BezdekCap
