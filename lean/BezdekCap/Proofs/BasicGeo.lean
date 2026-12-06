/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Sphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

noncomputable section

namespace BezdekCap

open Set BigOperators
open scoped InnerProductSpace

universe u

section InnerProductGeo

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
lemma mem_unitSphere_iff {x : H} : x ∈ unitSphere H ↔ ‖x‖ = 1 := by
  simp [unitSphere]

omit [InnerProductSpace ℝ H] in
lemma unitSphere_ne_zero {x : H} (hx : x ∈ unitSphere H) : x ≠ 0 := by
  intro h
  rw [mem_unitSphere_iff, h, norm_zero] at hx
  norm_num at hx

lemma real_inner_self_of_unitSphere {x : H} (hx : x ∈ unitSphere H) : ⟪x, x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_unitSphere_iff.mp hx, one_pow]

lemma cos_smul_add_sin_smul_mem_unitSphere {q v : H}
    (hq : q ∈ unitSphere H) (hv : v ∈ unitSphere H) (horth : ⟪v, q⟫_ℝ = 0) (r : ℝ) :
    Real.cos r • q + Real.sin r • v ∈ unitSphere H := by
  rw [mem_unitSphere_iff]
  have hsq : ‖Real.cos r • q + Real.sin r • v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, real_inner_self_of_unitSphere hq, real_inner_self_of_unitSphere hv,
      horth, real_inner_comm v q]
    have := Real.sin_sq_add_cos_sq r
    nlinarith
  nlinarith [norm_nonneg (Real.cos r • q + Real.sin r • v)]

lemma cos_smul_sub_sin_smul_mem_unitSphere {q v : H}
    (hq : q ∈ unitSphere H) (hv : v ∈ unitSphere H) (horth : ⟪v, q⟫_ℝ = 0) (r : ℝ) :
    Real.cos r • q - Real.sin r • v ∈ unitSphere H := by
  have h1 : Real.cos r • q - Real.sin r • v = Real.cos r • q + Real.sin r • (-v) := by
    simp [sub_eq_add_neg]
  rw [h1]
  refine cos_smul_add_sin_smul_mem_unitSphere hq ?_ ?_ r
  · simpa [mem_unitSphere_iff] using mem_unitSphere_iff.mp hv
  · simp [horth]

lemma inner_le_one_of_unitSphere {x y : H} (hx : x ∈ unitSphere H) (hy : y ∈ unitSphere H) :
    ⟪x, y⟫_ℝ ≤ 1 := by
  have h := real_inner_le_norm x y
  rw [mem_unitSphere_iff.mp hx, mem_unitSphere_iff.mp hy, mul_one] at h
  exact h

lemma abs_inner_le_one_of_unitSphere {x y : H} (hx : x ∈ unitSphere H) (hy : y ∈ unitSphere H) :
    |⟪x, y⟫_ℝ| ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [mem_unitSphere_iff.mp hx, mem_unitSphere_iff.mp hy, mul_one] at h
  exact h

lemma neg_one_le_inner_of_unitSphere {x y : H} (hx : x ∈ unitSphere H) (hy : y ∈ unitSphere H) :
    -1 ≤ ⟪x, y⟫_ℝ :=
  (abs_le.mp (abs_inner_le_one_of_unitSphere hx hy)).1

lemma mem_sphericalCap_self {q : H} (hq : q ∈ unitSphere H) {r : ℝ} :
    q ∈ sphericalCap q r := by
  refine ⟨hq, ?_⟩
  rw [real_inner_self_of_unitSphere hq]
  exact Real.cos_le_one r

lemma sphericalCap_mono {q : H} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ Real.pi) :
    sphericalCap q r₁ ⊆ sphericalCap q r₂ := by
  intro x hx
  refine ⟨hx.1, le_trans ?_ hx.2⟩
  exact Real.strictAntiOn_cos.antitoneOn ⟨hr₁, hr₁₂.trans hr₂⟩ ⟨hr₁.trans hr₁₂, hr₂⟩ hr₁₂

lemma sphericalCap_eq_closedHemisphere {w : H} :
    sphericalCap w (Real.pi / 2) = closedHemisphere w := by
  ext x
  simp [sphericalCap, closedHemisphere, Real.cos_pi_div_two]

lemma isClosedConvexCone_inter {C₁ C₂ : Set H}
    (h₁ : IsClosedConvexCone C₁) (h₂ : IsClosedConvexCone C₂) :
    IsClosedConvexCone (C₁ ∩ C₂) := by
  refine ⟨h₁.1.inter h₂.1, h₁.2.1.inter h₂.2.1, ?_⟩
  intro x hx t ht
  exact ⟨h₁.2.2 x hx.1 t ht, h₂.2.2 x hx.2 t ht⟩

lemma isClosedConvexCone_capCone {o : H} {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 2) :
    IsClosedConvexCone {x : H | Real.cos a * ‖x‖ ≤ ⟪x, o⟫_ℝ} := by
  have hcos : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩
  refine ⟨?_, ?_, ?_⟩
  · exact isClosed_le ((continuous_const.mul continuous_norm)) (continuous_id.inner continuous_const)
  · intro x hx y hy c d hc hd _
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have htri : ‖c • x + d • y‖ ≤ c * ‖x‖ + d * ‖y‖ := by
      calc ‖c • x + d • y‖ ≤ ‖c • x‖ + ‖d • y‖ := norm_add_le _ _
        _ = |c| * ‖x‖ + |d| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = c * ‖x‖ + d * ‖y‖ := by rw [abs_of_nonneg hc, abs_of_nonneg hd]
    calc Real.cos a * ‖c • x + d • y‖
        ≤ Real.cos a * (c * ‖x‖ + d * ‖y‖) := mul_le_mul_of_nonneg_left htri hcos
      _ = c * (Real.cos a * ‖x‖) + d * (Real.cos a * ‖y‖) := by ring
      _ ≤ c * ⟪x, o⟫_ℝ + d * ⟪y, o⟫_ℝ := add_le_add
          (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
  · intro x hx t ht
    simp only [mem_ofPred_eq] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, inner_smul_left]
    simp only [conj_trivial]
    nlinarith

lemma isClosedSphericallyConvex_sphericalCap {o : H} (ho : o ∈ unitSphere H)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2) :
    IsClosedSphericallyConvex (sphericalCap o a) := by
  refine ⟨{x : H | Real.cos a * ‖x‖ ≤ ⟪x, o⟫_ℝ}, o,
    isClosedConvexCone_capCone (le_of_lt ha0) ha, ho, ?_, ?_⟩
  · intro x hx
    have hcos : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩
    exact le_trans (mul_nonneg hcos (norm_nonneg x)) hx
  · ext x
    simp only [sphericalCap, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨by simpa [mem_unitSphere_iff.mp hx] using h, hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨hx, by simpa [mem_unitSphere_iff.mp hx] using h⟩

lemma isClosedSphericallyConvex_empty {w : H} (hw : w ∈ unitSphere H) :
    IsClosedSphericallyConvex (∅ : Set H) := by
  refine ⟨∅, w, ⟨isClosed_empty, convex_empty, fun _ hx => False.elim hx⟩, hw,
    fun _ hx => False.elim hx, ?_⟩
  simp

lemma isClosedSphericallyConvex_closedHemisphere {w : H} (hw : w ∈ unitSphere H) :
    IsClosedSphericallyConvex (closedHemisphere w) := by
  rw [← sphericalCap_eq_closedHemisphere]
  exact isClosedSphericallyConvex_sphericalCap hw (by positivity) le_rfl

lemma isClosedSphericallyConvex_inter {K₁ K₂ : Set H}
    (h₁ : IsClosedSphericallyConvex K₁) (h₂ : IsClosedSphericallyConvex K₂) :
    IsClosedSphericallyConvex (K₁ ∩ K₂) := by
  rcases h₁ with ⟨C₁, w₁, hC₁, hw₁, hCw₁, rfl⟩
  rcases h₂ with ⟨C₂, w₂, hC₂, hw₂, hCw₂, rfl⟩
  refine ⟨C₁ ∩ C₂, w₁, isClosedConvexCone_inter hC₁ hC₂, hw₁,
    fun x hx => hCw₁ x hx.1, ?_⟩
  ext x
  simp only [mem_inter_iff]
  tauto

lemma isClosedSphericallyConvex_subset_unitSphere {K : Set H} (hK : IsClosedSphericallyConvex K) :
    K ⊆ unitSphere H := by
  rcases hK with ⟨_, _, _, _, _, rfl⟩
  exact inter_subset_right

lemma isClosedSphericallyConvex_isClosed {K : Set H} (hK : IsClosedSphericallyConvex K) :
    IsClosed K := by
  rcases hK with ⟨C, _, hC, _, _, rfl⟩
  exact hC.1.inter Metric.isClosed_sphere

lemma isClosedSphericallyConvex_clip {K : Set H} {o : H} (ho : o ∈ unitSphere H)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2) (hK : IsClosedSphericallyConvex K) :
    IsClosedSphericallyConvex (K ∩ sphericalCap o a) :=
  isClosedSphericallyConvex_inter hK (isClosedSphericallyConvex_sphericalCap ho ha0 ha)

lemma sphericalInradius_bddAbove (K : Set H) :
    BddAbove {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧ ∃ q ∈ unitSphere H, sphericalCap q r ⊆ K} :=
  ⟨Real.pi, fun _ hr => hr.2.1⟩

lemma sphericalInradius_empty : sphericalInradius (∅ : Set H) = 0 := by
  have h : {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧ ∃ q ∈ unitSphere H, sphericalCap q r ⊆ (∅ : Set H)} = ∅ := by
    ext r
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ _ q hq hsub
    exact hsub (mem_sphericalCap_self hq)
  rw [sphericalInradius, h, Real.sSup_empty]

lemma sphericalInradius_nonneg (K : Set H) : 0 ≤ sphericalInradius K := by
  by_cases hne : {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧ ∃ q ∈ unitSphere H, sphericalCap q r ⊆ K}.Nonempty
  · rcases hne with ⟨r, hr⟩
    exact le_trans hr.1 (le_csSup (sphericalInradius_bddAbove K) hr)
  · rw [sphericalInradius, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma sphericalInradius_le_pi (K : Set H) : sphericalInradius K ≤ Real.pi := by
  by_cases hne : {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧ ∃ q ∈ unitSphere H, sphericalCap q r ⊆ K}.Nonempty
  · exact csSup_le hne fun _ hr => hr.2.1
  · rw [sphericalInradius, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.pi_pos.le

lemma le_sphericalInradius {K : Set H} {q : H} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ Real.pi) (hq : q ∈ unitSphere H) (hsub : sphericalCap q r ⊆ K) :
    r ≤ sphericalInradius K :=
  le_csSup (sphericalInradius_bddAbove K) ⟨hr0, hr, q, hq, hsub⟩

lemma sphericalInradius_mono {K₁ K₂ : Set H} (hsub : K₁ ⊆ K₂) :
    sphericalInradius K₁ ≤ sphericalInradius K₂ := by
  by_cases hne : {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧ ∃ q ∈ unitSphere H, sphericalCap q r ⊆ K₁}.Nonempty
  · exact csSup_le hne fun r ⟨hr0, hr, q, hq, hqsub⟩ =>
      le_sphericalInradius hr0 hr hq (hqsub.trans hsub)
  · rw [sphericalInradius, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact sphericalInradius_nonneg K₂

lemma exists_unit_orth_of_rank_ge_two (hdim : 2 ≤ Module.rank ℝ H)
    {q : H} (hq : q ∈ unitSphere H) :
    ∃ v ∈ unitSphere H, ⟪v, q⟫_ℝ = 0 := by
  have hnot : ¬ (Submodule.span ℝ ({q} : Set H) = ⊤) := by
    intro htop
    have h1 : Module.rank ℝ H ≤ 1 := by
      have hr : Module.rank ℝ (Submodule.span ℝ ({q} : Set H)) = Module.rank ℝ H := by
        rw [htop, rank_top]
      rw [← hr]
      exact (rank_span_le _).trans (by simp)
    exact not_lt_of_ge h1 (lt_of_lt_of_le (by norm_num) hdim)
  obtain ⟨y, hy⟩ : ∃ y : H, y ∉ Submodule.span ℝ ({q} : Set H) := by
    by_contra hall
    push Not at hall
    apply hnot
    ext x
    simp [hall x]
  let z : H := y - ⟪y, q⟫_ℝ • q
  have hz0 : z ≠ 0 := by
    intro h
    apply hy
    have hy_eq : y = ⟪y, q⟫_ℝ • q := sub_eq_zero.mp h
    rw [hy_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hz_orth : ⟪z, q⟫_ℝ = 0 := by
    simp [z, inner_sub_left, inner_smul_left, mem_unitSphere_iff.mp hq]
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  · rw [inner_smul_left]
    simp [hz_orth]

lemma norm_sub_proj_sq {x q : H} (hx : x ∈ unitSphere H) (hq : q ∈ unitSphere H) :
    ‖x - ⟪x, q⟫_ℝ • q‖ ^ 2 = 1 - ⟪x, q⟫_ℝ ^ 2 := by
  have hinner : ⟪x - ⟪x, q⟫_ℝ • q, x - ⟪x, q⟫_ℝ • q⟫_ℝ = 1 - ⟪x, q⟫_ℝ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, real_inner_self_of_unitSphere hx, real_inner_self_of_unitSphere hq,
      real_inner_comm q x]
    ring
  rw [← real_inner_self_eq_norm_sq, hinner]

lemma inner_decomp_orth {x w q : H} (hq : q ∈ unitSphere H) :
    ⟪x, w⟫_ℝ = ⟪x, q⟫_ℝ * ⟪q, w⟫_ℝ + ⟪x - ⟪x, q⟫_ℝ • q, w - ⟪w, q⟫_ℝ • q⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial, real_inner_self_of_unitSphere hq, real_inner_comm w q]
  ring

lemma sphericalCap_subset_closedHemisphere_of_sin_le {q w : H}
    (hq : q ∈ unitSphere H) (hw : w ∈ unitSphere H)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.pi / 2)
    (hsin : Real.sin r ≤ ⟪q, w⟫_ℝ) :
    sphericalCap q r ⊆ closedHemisphere w := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [inner_decomp_orth hq]
  have hcos : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hr⟩
  have hsin0 : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc ⟨hr0, by linarith⟩
  have hxq : Real.cos r ≤ ⟪x, q⟫_ℝ := hx.2
  have h1 : ‖x - ⟪x, q⟫_ℝ • q‖ ≤ Real.sin r := by
    have hsq : ‖x - ⟪x, q⟫_ℝ • q‖ ^ 2 ≤ Real.sin r ^ 2 := by
      rw [norm_sub_proj_sq hx.1 hq, Real.sin_sq]
      nlinarith
    nlinarith [norm_nonneg (x - ⟪x, q⟫_ℝ • q)]
  have h2 : ‖w - ⟪w, q⟫_ℝ • q‖ ≤ Real.cos r := by
    have hsq : ‖w - ⟪w, q⟫_ℝ • q‖ ^ 2 ≤ Real.cos r ^ 2 := by
      rw [norm_sub_proj_sq hw hq, Real.cos_sq', real_inner_comm q w]
      nlinarith
    nlinarith [norm_nonneg (w - ⟪w, q⟫_ℝ • q)]
  have hcs : - (‖x - ⟪x, q⟫_ℝ • q‖ * ‖w - ⟪w, q⟫_ℝ • q‖) ≤
      ⟪x - ⟪x, q⟫_ℝ • q, w - ⟪w, q⟫_ℝ • q⟫_ℝ := by
    have habs := abs_real_inner_le_norm (x - ⟪x, q⟫_ℝ • q) (w - ⟪w, q⟫_ℝ • q)
    exact (abs_le.mp habs).1
  have hprod : ‖x - ⟪x, q⟫_ℝ • q‖ * ‖w - ⟪w, q⟫_ℝ • q‖ ≤ Real.sin r * Real.cos r :=
    mul_le_mul h1 h2 (norm_nonneg _) hsin0
  nlinarith

lemma sin_le_inner_of_sphericalCap_subset_closedHemisphere {q w : H}
    (hq : q ∈ unitSphere H) (hw : w ∈ unitSphere H)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.pi / 2)
    (hsub : sphericalCap q r ⊆ closedHemisphere w) :
    Real.sin r ≤ ⟪q, w⟫_ℝ := by
  have hqw0 : 0 ≤ ⟪q, w⟫_ℝ := (hsub (mem_sphericalCap_self hq)).2
  have hcos : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hr⟩
  have hsin0 : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc ⟨hr0, by linarith⟩
  let z : H := w - ⟪w, q⟫_ℝ • q
  by_cases hz : z = 0
  · have hw_eq : w = ⟪w, q⟫_ℝ • q := sub_eq_zero.mp hz
    have hnorm : |⟪w, q⟫_ℝ| = 1 := by
      have := congrArg norm hw_eq
      rw [mem_unitSphere_iff.mp hw, norm_smul, mem_unitSphere_iff.mp hq, mul_one, Real.norm_eq_abs] at this
      exact this.symm
    rw [real_inner_comm] at hnorm
    rw [abs_of_nonneg hqw0] at hnorm
    rw [hnorm]
    exact Real.sin_le_one r
  · let v : H := ‖z‖⁻¹ • z
    have hv : v ∈ unitSphere H := by
      rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have hvq : ⟪v, q⟫_ℝ = 0 := by
      simp [v, z, inner_smul_left, inner_sub_left, mem_unitSphere_iff.mp hq]
    have hvw : ⟪v, w⟫_ℝ = ‖z‖ := by
      have hzw : ⟪z, w⟫_ℝ = ‖z‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        have hz_orth : ⟪z, q⟫_ℝ = 0 := by
          simp [z, inner_sub_left, inner_smul_left, mem_unitSphere_iff.mp hq]
        calc ⟪z, w⟫_ℝ = ⟪z, z + ⟪w, q⟫_ℝ • q⟫_ℝ := by simp [z]
          _ = ⟪z, z⟫_ℝ + ⟪w, q⟫_ℝ * ⟪z, q⟫_ℝ := by rw [inner_add_right, inner_smul_right]
          _ = ⟪z, z⟫_ℝ := by rw [hz_orth, mul_zero, add_zero]
      rw [inner_smul_left]
      simp only [conj_trivial, hzw]
      field_simp [norm_ne_zero_iff.mpr hz]
    let x : H := Real.cos r • q - Real.sin r • v
    have hx_sphere : x ∈ unitSphere H := cos_smul_sub_sin_smul_mem_unitSphere hq hv hvq r
    have hxq : ⟪x, q⟫_ℝ = Real.cos r := by
      simp [x, inner_sub_left, inner_smul_left, mem_unitSphere_iff.mp hq, hvq]
    have hxw : 0 ≤ ⟪x, w⟫_ℝ := (hsub ⟨hx_sphere, hxq.ge⟩).2
    have hxw_eq : ⟪x, w⟫_ℝ = Real.cos r * ⟪q, w⟫_ℝ - Real.sin r * ‖z‖ := by
      simp [x, inner_sub_left, inner_smul_left, hvw]
    have hineq : Real.sin r * ‖z‖ ≤ Real.cos r * ⟪q, w⟫_ℝ := by linarith
    have hsq1 : (Real.sin r * ‖z‖) ^ 2 ≤ (Real.cos r * ⟪q, w⟫_ℝ) ^ 2 := by
      nlinarith [mul_nonneg hsin0 (norm_nonneg z), mul_nonneg hcos hqw0]
    have hzsq : ‖z‖ ^ 2 = 1 - ⟪q, w⟫_ℝ ^ 2 := by
      dsimp only [z]
      rw [norm_sub_proj_sq hw hq, real_inner_comm q w]
    have hsin2 : Real.sin r ^ 2 ≤ ⟪q, w⟫_ℝ ^ 2 := by
      have htrig := Real.sin_sq_add_cos_sq r
      nlinarith
    nlinarith

lemma sphericalCap_subset_closedHemisphere_iff {q w : H}
    (hq : q ∈ unitSphere H) (hw : w ∈ unitSphere H)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.pi / 2) :
    sphericalCap q r ⊆ closedHemisphere w ↔ Real.sin r ≤ ⟪q, w⟫_ℝ :=
  ⟨sin_le_inner_of_sphericalCap_subset_closedHemisphere hq hw hr0 hr,
   sphericalCap_subset_closedHemisphere_of_sin_le hq hw hr0 hr⟩

lemma sphericalInradius_le_pi_div_two_of_hemisphere (hdim : 2 ≤ Module.rank ℝ H)
    {K : Set H} {w : H} (hw : w ∈ unitSphere H) (hsub : K ⊆ closedHemisphere w) :
    sphericalInradius K ≤ Real.pi / 2 := by
  by_cases hne : {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧ ∃ q ∈ unitSphere H, sphericalCap q r ⊆ K}.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨hr0, hrpi, q, hq, hqsub⟩
    by_contra hgt
    push Not at hgt
    have hqw : 0 ≤ ⟪q, w⟫_ℝ := (hsub (hqsub (mem_sphericalCap_self hq))).2
    have hcos_neg : Real.cos r < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
    have hsin_nonneg : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc ⟨hr0, hrpi⟩
    obtain ⟨v, hv, hvq⟩ := exists_unit_orth_of_rank_ge_two hdim hq
    -- pick sign so ⟪v', w⟫ ≤ 0
    have hex : ∃ v' ∈ unitSphere H, ⟪v', q⟫_ℝ = 0 ∧ ⟪v', w⟫_ℝ ≤ 0 := by
      by_cases hvw : ⟪v, w⟫_ℝ ≤ 0
      · exact ⟨v, hv, hvq, hvw⟩
      · refine ⟨-v, ?_, ?_, ?_⟩
        · simpa [mem_unitSphere_iff] using mem_unitSphere_iff.mp hv
        · simp [hvq]
        · simp only [inner_neg_left]; linarith
    rcases hex with ⟨v', hv', hv'q, hv'w⟩
    let x : H := Real.cos r • q + Real.sin r • v'
    have hx_sphere : x ∈ unitSphere H := cos_smul_add_sin_smul_mem_unitSphere hq hv' hv'q r
    have hxq : ⟪x, q⟫_ℝ = Real.cos r := by
      simp [x, inner_add_left, inner_smul_left, mem_unitSphere_iff.mp hq, hv'q]
    have hxw : 0 ≤ ⟪x, w⟫_ℝ := (hsub (hqsub ⟨hx_sphere, hxq.ge⟩)).2
    have hxw_eq : ⟪x, w⟫_ℝ = Real.cos r * ⟪q, w⟫_ℝ + Real.sin r * ⟪v', w⟫_ℝ := by
      simp [x, inner_add_left, inner_smul_left]
    -- if ⟪q, w⟫ > 0, then cos r * ⟪q, w⟫ < 0 and sin r * ⟪v', w⟫ ≤ 0 -> contradiction;
    -- if ⟪q, w⟫ = 0, pick w itself as -v' (since w ⊥ q)!
    by_cases hqw0 : ⟪q, w⟫_ℝ = 0
    · let x2 : H := Real.cos r • q + Real.sin r • (-w)
      have hx2_sphere : x2 ∈ unitSphere H := by
        refine cos_smul_add_sin_smul_mem_unitSphere hq ?_ ?_ r
        · simpa [mem_unitSphere_iff] using mem_unitSphere_iff.mp hw
        · rw [inner_neg_left, real_inner_comm q w, hqw0, neg_zero]
      have hx2q : ⟪x2, q⟫_ℝ = Real.cos r := by
        simp [x2, inner_add_left, inner_smul_left, inner_neg_left,
          mem_unitSphere_iff.mp hq, real_inner_comm q w, hqw0]
      have hx2w : 0 ≤ ⟪x2, w⟫_ℝ := (hsub (hqsub ⟨hx2_sphere, hx2q.ge⟩)).2
      have hx2w_eq : ⟪x2, w⟫_ℝ = -Real.sin r := by
        simp [x2, inner_add_left, inner_smul_left, inner_neg_left,
          mem_unitSphere_iff.mp hw, hqw0]
      by_cases hr_lt_pi : r < Real.pi
      · have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi (by linarith) hr_lt_pi
        linarith
      · have hr_eq_pi : r = Real.pi := le_antisymm hrpi (not_lt.mp hr_lt_pi)
        have hnegw : -w ∈ sphericalCap q r := by
          refine ⟨by simpa [mem_unitSphere_iff] using mem_unitSphere_iff.mp hw, ?_⟩
          rw [hr_eq_pi, Real.cos_pi, inner_neg_left, real_inner_comm q w, hqw0]
          norm_num
        have := (hsub (hqsub hnegw)).2
        rw [inner_neg_left, real_inner_self_of_unitSphere hw] at this
        norm_num at this
    · have hqw_pos : 0 < ⟪q, w⟫_ℝ := lt_of_le_of_ne hqw (Ne.symm hqw0)
      nlinarith
  · rw [sphericalInradius, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    positivity

lemma sphericalInradius_le_pi_div_two_of_convex (hdim : 2 ≤ Module.rank ℝ H)
    {K : Set H} (hK : IsClosedSphericallyConvex K) :
    sphericalInradius K ≤ Real.pi / 2 := by
  rcases hK with ⟨C, w, _, hw, hCw, rfl⟩
  exact sphericalInradius_le_pi_div_two_of_hemisphere hdim hw fun x hx => ⟨hx.2, hCw x hx.1⟩

/-- If `B(q, r) ⊆ B(o, a)` with `0 ≤ r ≤ a ≤ π/2` and `dim H ≥ 2`, then `r ≤ a` and
    `cos(a - r) ≤ ⟪q, o⟫`. -/
lemma cos_sub_le_inner_of_sphericalCap_subset_cap (hdim : 2 ≤ Module.rank ℝ H)
    {q o : H} (hq : q ∈ unitSphere H) (ho : o ∈ unitSphere H)
    {r a : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.pi) (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    (hsub : sphericalCap q r ⊆ sphericalCap o a) :
    r ≤ a ∧ Real.cos (a - r) ≤ ⟪q, o⟫_ℝ := by
  have hcap_hemi : sphericalCap o a ⊆ closedHemisphere o := by
    rw [← sphericalCap_eq_closedHemisphere]
    exact sphericalCap_mono (le_of_lt ha0) ha (by linarith [Real.pi_pos])
  have hr_le_half : r ≤ Real.pi / 2 := by
    have := sphericalInradius_le_pi_div_two_of_hemisphere hdim ho hcap_hemi
    exact le_trans (le_sphericalInradius hr0 hr hq hsub) this
  have hqo : Real.cos a ≤ ⟪q, o⟫_ℝ := (hsub (mem_sphericalCap_self hq)).2
  have hqo_le : ⟪q, o⟫_ℝ ≤ 1 := inner_le_one_of_unitSphere hq ho
  have hqo_neg : -1 ≤ ⟪q, o⟫_ℝ := neg_one_le_inner_of_unitSphere hq ho
  let θ : ℝ := Real.arccos ⟪q, o⟫_ℝ
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le_a : θ ≤ a := by
    have hcos_θ : Real.cos θ = ⟪q, o⟫_ℝ := Real.cos_arccos hqo_neg hqo_le
    by_contra hgt
    push Not at hgt
    have := Real.strictAntiOn_cos ⟨le_of_lt ha0, by linarith⟩
      ⟨hθ0, Real.arccos_le_pi _⟩ hgt
    linarith
  have hcos_θ : Real.cos θ = ⟪q, o⟫_ℝ := Real.cos_arccos hqo_neg hqo_le
  have hsin_θ : Real.sin θ = Real.sqrt (1 - ⟪q, o⟫_ℝ ^ 2) := Real.sin_arccos _
  -- construct unit v ⊥ q with ⟪v, o⟫ = -sin θ
  have hex_v : ∃ v ∈ unitSphere H, ⟪v, q⟫_ℝ = 0 ∧ ⟪v, o⟫_ℝ = -Real.sin θ := by
    let z : H := o - ⟪o, q⟫_ℝ • q
    by_cases hz : z = 0
    · have hz_norm : ‖z‖ ^ 2 = 0 := by simp [hz]
      rw [norm_sub_proj_sq ho hq, real_inner_comm q o] at hz_norm
      have hsin0 : Real.sin θ = 0 := by rw [hsin_θ, hz_norm, Real.sqrt_zero]
      obtain ⟨v, hv, hvq⟩ := exists_unit_orth_of_rank_ge_two hdim hq
      have ho_eq : o = ⟪o, q⟫_ℝ • q := sub_eq_zero.mp hz
      refine ⟨v, hv, hvq, ?_⟩
      rw [ho_eq, inner_smul_right, hvq, mul_zero, hsin0, neg_zero]
    · refine ⟨-(‖z‖⁻¹ • z), ?_, ?_, ?_⟩
      · rw [mem_unitSphere_iff, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      · simp [z, inner_neg_left, inner_smul_left, inner_sub_left, mem_unitSphere_iff.mp hq]
      · have hzo : ⟪z, o⟫_ℝ = ‖z‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          have hzq : ⟪z, q⟫_ℝ = 0 := by
            simp [z, inner_sub_left, inner_smul_left, mem_unitSphere_iff.mp hq]
          calc ⟪z, o⟫_ℝ = ⟪z, z + ⟪o, q⟫_ℝ • q⟫_ℝ := by simp [z]
            _ = ⟪z, z⟫_ℝ + ⟪o, q⟫_ℝ * ⟪z, q⟫_ℝ := by rw [inner_add_right, inner_smul_right]
            _ = ⟪z, z⟫_ℝ := by rw [hzq, mul_zero, add_zero]
        have hznorm : ‖z‖ = Real.sin θ := by
          rw [hsin_θ, ← Real.sqrt_sq (norm_nonneg z), norm_sub_proj_sq ho hq, real_inner_comm q o]
        rw [inner_neg_left, inner_smul_left]
        simp only [conj_trivial, hzo]
        have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        rw [← hznorm]
        field_simp [hne]
  rcases hex_v with ⟨v, hv, hvq, hvo⟩
  let x : H := Real.cos r • q + Real.sin r • v
  have hx_sphere : x ∈ unitSphere H := cos_smul_add_sin_smul_mem_unitSphere hq hv hvq r
  have hxq : ⟪x, q⟫_ℝ = Real.cos r := by
    simp [x, inner_add_left, inner_smul_left, mem_unitSphere_iff.mp hq, hvq]
  have hxo : Real.cos a ≤ ⟪x, o⟫_ℝ := (hsub ⟨hx_sphere, hxq.ge⟩).2
  have hxo_eq : ⟪x, o⟫_ℝ = Real.cos (r + θ) := by
    rw [Real.cos_add]
    simp [x, inner_add_left, inner_smul_left, hcos_θ, hvo]
    ring
  have hrθ_le_a : r + θ ≤ a := by
    by_contra hgt
    push Not at hgt
    have := Real.strictAntiOn_cos ⟨le_of_lt ha0, by linarith⟩
      ⟨by linarith, by linarith⟩ hgt
    linarith
  refine ⟨by linarith, ?_⟩
  rw [← hcos_θ]
  exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- Section 1: clipped vs. unclipped covering equivalence for `0 < a ≤ π/2`. -/
theorem clipped_unclipped_equiv_proved {o : H} (ho : o ∈ unitSphere H)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {m : ℕ} (K : Fin m → Set H) (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    (∀ i, IsClosedSphericallyConvex (K i ∩ sphericalCap o a)) ∧
    (sphericalCap o a ⊆ ⋃ i, (K i ∩ sphericalCap o a)) ∧
    (∑ i, sphericalInradius (K i ∩ sphericalCap o a) ≤ ∑ i, sphericalInradius (K i)) := by
  refine ⟨fun i => isClosedSphericallyConvex_clip ho ha0 ha (hK i), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i, hi, hx⟩
  · exact Finset.sum_le_sum fun i _ => sphericalInradius_mono inter_subset_left

end InnerProductGeo

section ContactWeight

lemma contactWeight_eq_tan_proved {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    contactWeight r = Real.tan r / (1 + Real.tan r) := by
  have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith, hr⟩
  have hsin_nonneg : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc ⟨hr0, by linarith⟩
  have hcos_ne : Real.cos r ≠ 0 := ne_of_gt hcos_pos
  have hsum_pos : 0 < Real.cos r + Real.sin r := by linarith
  rw [contactWeight, Real.tan_eq_sin_div_cos]
  field_simp [hcos_ne, ne_of_gt hsum_pos]

lemma contactWeight_pi_div_two_proved : contactWeight (Real.pi / 2) = 1 := by
  simp [contactWeight, Real.sin_pi_div_two, Real.cos_pi_div_two]

lemma contactWeight_zero : contactWeight 0 = 0 := by
  simp [contactWeight]

lemma contactWeight_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.pi / 2) :
    0 ≤ contactWeight r := by
  have hcos : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hr⟩
  have hsin : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc ⟨hr0, by linarith⟩
  exact div_nonneg hsin (add_nonneg hcos hsin)

lemma contactWeight_le_self {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.pi / 2) :
    contactWeight r ≤ r := by
  have hcos : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hr⟩
  have hsin : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc ⟨hr0, by linarith⟩
  have hsum_ge : 1 ≤ Real.cos r + Real.sin r := by
    have hsq : (Real.cos r + Real.sin r) ^ 2 = 1 + 2 * Real.cos r * Real.sin r := by
      have := Real.sin_sq_add_cos_sq r; nlinarith
    have : 1 ≤ (Real.cos r + Real.sin r) ^ 2 := by nlinarith [mul_nonneg hcos hsin]
    nlinarith [add_nonneg hcos hsin]
  have hsin_le_r : Real.sin r ≤ r := Real.sin_le hr0
  calc contactWeight r = Real.sin r / (Real.cos r + Real.sin r) := rfl
    _ ≤ Real.sin r / 1 := div_le_div_of_nonneg_left hsin zero_lt_one hsum_ge
    _ = Real.sin r := div_one _
    _ ≤ r := hsin_le_r

lemma contactWeight_monoOn : MonotoneOn contactWeight (Icc 0 (Real.pi / 2)) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hpi := Real.pi_pos
  have hc1 : 0 ≤ Real.cos r₁ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr₁.1], hr₁.2⟩
  have hs1 : 0 ≤ Real.sin r₁ := Real.sin_nonneg_of_mem_Icc ⟨hr₁.1, by linarith [hr₁.2]⟩
  have hc2 : 0 ≤ Real.cos r₂ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr₂.1], hr₂.2⟩
  have hs2 : 0 ≤ Real.sin r₂ := Real.sin_nonneg_of_mem_Icc ⟨hr₂.1, by linarith [hr₂.2]⟩
  have hp1 : 0 < Real.cos r₁ + Real.sin r₁ := by
    have := Real.sin_sq_add_cos_sq r₁; nlinarith
  have hp2 : 0 < Real.cos r₂ + Real.sin r₂ := by
    have := Real.sin_sq_add_cos_sq r₂; nlinarith
  rw [contactWeight, contactWeight, div_le_div_iff₀ hp1 hp2]
  have hsin_le : Real.sin r₁ ≤ Real.sin r₂ :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hr₁.1], hr₁.2⟩ ⟨by linarith [hr₂.1], hr₂.2⟩ hle
  have hcos_le : Real.cos r₂ ≤ Real.cos r₁ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hr₁.1, by linarith [hr₁.2]⟩ ⟨hr₂.1, by linarith [hr₂.2]⟩ hle
  nlinarith

lemma contactWeight_continuousOn : ContinuousOn contactWeight (Icc 0 (Real.pi / 2)) := by
  refine ContinuousOn.div Real.continuous_sin.continuousOn
    (Real.continuous_cos.continuousOn.add Real.continuous_sin.continuousOn) ?_
  intro r hr
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1], hr.2⟩
  have hs : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc ⟨hr.1, by linarith [hr.2]⟩
  have := Real.sin_sq_add_cos_sq r
  nlinarith

end ContactWeight

lemma rank_euclideanSpace_ge_two {d : ℕ} (hd : 1 ≤ d) :
    (2 : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [← Module.finrank_eq_rank]
  simp only [finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 2 ≤ d + 1)

end BezdekCap
