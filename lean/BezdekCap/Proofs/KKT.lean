/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.BasicGeo
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

noncomputable section

namespace BezdekCap

open Set BigOperators
open scoped InnerProductSpace

section BipolarFiniteDim

/-- Closed convex cone bipolar duality in any real Hilbert space: if `C` is a closed convex cone
    containing `0` and `x ∉ C`, there is a unit inward supporting normal `w ∈ S(H)` of `C` with
    `⟪x, w⟫ < 0`. -/
lemma exists_unit_normal_sep_cone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC : IsClosedConvexCone C) (h0 : (0 : H) ∈ C)
    {x : H} (hx : x ∉ C) :
    ∃ w ∈ unitSphere H, (∀ y ∈ C, (0 : ℝ) ≤ ⟪y, w⟫_ℝ) ∧ ⟪x, w⟫_ℝ < 0 := by
  obtain ⟨f, u, hfu, hfx⟩ := geometric_hahn_banach_closed_point hC.2.1 hC.1 hx
  have hu_pos : 0 < u := by
    have := hfu 0 h0
    simpa using this
  have hf_nonpos : ∀ y ∈ C, f y ≤ 0 := by
    intro y hy
    by_contra hpos
    push Not at hpos
    let t : ℝ := u / f y + 1
    have ht0 : 0 ≤ t := by positivity
    have hty : t • y ∈ C := hC.2.2 y hy t ht0
    have hlt := hfu (t • y) hty
    rw [map_smul, smul_eq_mul] at hlt
    have hval : t * f y = u + f y := by
      dsimp [t]
      field_simp [ne_of_gt hpos]
    linarith
  let v : H := -((InnerProductSpace.toDual ℝ H).symm f)
  have hv_inner : ∀ y : H, ⟪y, v⟫_ℝ = -f y := by
    intro y
    simp only [v, inner_neg_right]
    rw [real_inner_comm]
    simp [InnerProductSpace.toDual_symm_apply]
  have hxv : ⟪x, v⟫_ℝ < 0 := by
    rw [hv_inner]; linarith
  have hv_ne : v ≠ 0 := by
    intro h; rw [h, inner_zero_right] at hxv; linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ (ne_of_gt hv_pos)]
  · intro y hy
    rw [inner_smul_right, hv_inner]
    exact mul_nonneg (inv_nonneg.mpr hv_pos.le) (neg_nonneg.mpr (hf_nonpos y hy))
  · rw [inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hv_pos) hxv

/-- A nonempty closed spherically convex set `K` in a real Hilbert space equals the intersection
    of all closed hemispheres containing `K`. -/
lemma mem_of_forall_hemisphere {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hK : IsClosedSphericallyConvex K) (hne : K.Nonempty)
    {x : H} (hx : x ∈ unitSphere H)
    (hwall : ∀ w ∈ unitSphere H, (∀ y ∈ K, (0 : ℝ) ≤ ⟪y, w⟫_ℝ) → (0 : ℝ) ≤ ⟪x, w⟫_ℝ) :
    x ∈ K := by
  rcases hK with ⟨C, w₀, hC, hw₀, hCw₀, rfl⟩
  refine ⟨?_, hx⟩
  by_contra hxC
  obtain ⟨y₀, hy₀C, _⟩ := hne
  have h0C : (0 : H) ∈ C := by
    have := hC.2.2 y₀ hy₀C 0 le_rfl
    simpa using this
  obtain ⟨w, hw, hCw, hxw⟩ := exists_unit_normal_sep_cone hC h0C hxC
  have hKw : ∀ y ∈ C ∩ unitSphere H, (0 : ℝ) ≤ ⟪y, w⟫_ℝ := fun y hy => hCw y hy.1
  have := hwall w hw hKw
  linarith

/-- Caratheodory compactness: in finite-dimensional `ℝ^{d+1}`, any point in the closure of the
    convex hull of a compact nonempty set `U` is a convex combination of at most `d + 2` points
    of `U`. -/
private lemma exists_convex_comb_of_mem_closure_convexHull {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU_compact : IsCompact U) (hU_ne : U.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin (d + 1))} (hx₀ : x₀ ∈ closure (convexHull ℝ U)) :
    ∃ (wt : Fin (d + 2) → ℝ) (pts : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1))),
      (∀ k, wt k ∈ Icc (0 : ℝ) 1) ∧
      (∑ k, wt k = 1) ∧
      (∀ k, pts k ∈ U) ∧
      (∑ k, wt k • pts k = x₀) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let N : ℕ := d + 2
  obtain ⟨u₀, hu₀⟩ := hU_ne
  let Δ : Set (Fin N → ℝ) := {wt | (∀ k, wt k ∈ Icc (0 : ℝ) 1) ∧ ∑ k, wt k = 1}
  have hΔ_compact : IsCompact Δ := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin N => Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hcl : IsClosed Δ := by
      have h1 : IsClosed (Set.univ.pi fun _ : Fin N => Icc (0 : ℝ) 1) :=
        isClosed_set_pi fun _ _ => isClosed_Icc
      have h2 : IsClosed {wt : Fin N → ℝ | ∑ k, wt k = 1} :=
        isClosed_eq (continuous_finset_sum _ fun k _ => continuous_apply k) continuous_const
      convert h1.inter h2 using 1
      ext wt
      simp only [Δ, mem_inter_iff, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
    exact hbox.of_isClosed_subset hcl fun wt hwt k _ => hwt.1 k
  let K₀ : Set ((Fin N → ℝ) × (Fin N → E)) := Δ ×ˢ (Set.univ.pi fun _ : Fin N => U)
  have hK₀_compact : IsCompact K₀ :=
    hΔ_compact.prod (isCompact_univ_pi fun _ => hU_compact)
  let Φ : (Fin N → ℝ) × (Fin N → E) → E := fun p => ∑ k, p.1 k • p.2 k
  have hΦ_cont : Continuous Φ :=
    continuous_finset_sum _ fun k _ =>
      ((continuous_apply k).comp continuous_fst).smul ((continuous_apply k).comp continuous_snd)
  have hconv_sub : convexHull ℝ U ⊆ Φ '' K₀ := by
    intro x hx
    obtain ⟨ι, hfin, z, w_wt, hzU, hind, hwpos, hsum1, hcomb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ N := by
      have h1 := hind.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
        Submodule.finrank_le _
      have h3 : Module.finrank ℝ E = d + 1 := finrank_euclideanSpace_fin
      omega
    let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let wt : Fin N → ℝ := fun k => if hk : k.1 < Fintype.card ι then w_wt (eqv ⟨k.1, hk⟩) else 0
    let pts : Fin N → E := fun k => if hk : k.1 < Fintype.card ι then z (eqv ⟨k.1, hk⟩) else u₀
    have hsum_wt : ∑ k : Fin N, wt k = 1 := by
      have h1 : ∑ k : Fin N, wt k = ∑ j : Fin (Fintype.card ι), w_wt (eqv j) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k : Fin N => k.1 < Fintype.card ι))]
        · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun k₁ _ k₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun k hk => by
              have hlt : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
              simp [wt, hlt])
        · intro k _ hk_not
          have hnot : ¬ k.1 < Fintype.card ι := fun h =>
            hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [wt, hnot]
      rw [h1, Equiv.sum_comp eqv w_wt, hsum1]
    have hsum_pts : ∑ k : Fin N, wt k • pts k = x := by
      have h1 : ∑ k : Fin N, wt k • pts k = ∑ j : Fin (Fintype.card ι), w_wt (eqv j) • z (eqv j) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k : Fin N => k.1 < Fintype.card ι))]
        · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun k₁ _ k₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun k hk => by
              have hlt : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
              simp [wt, pts, hlt])
        · intro k _ hk_not
          have hnot : ¬ k.1 < Fintype.card ι := fun h =>
            hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [wt, hnot]
      rw [h1, Equiv.sum_comp eqv (fun i => w_wt i • z i), hcomb]
    refine ⟨(wt, pts), ⟨⟨?_, hsum_wt⟩, ?_⟩, hsum_pts⟩
    · intro k
      have hnn : 0 ≤ wt k := by
        dsimp only [wt]; split_ifs with hk
        · exact (hwpos _).le
        · exact le_rfl
      have hle1 : wt k ≤ 1 := by
        rw [← hsum_wt]
        refine Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ k)
        dsimp only [wt]; split_ifs with hj
        · exact (hwpos _).le
        · exact le_rfl
      exact ⟨hnn, hle1⟩
    · intro k _
      dsimp only [pts]; split_ifs with hk
      · exact hzU ⟨eqv ⟨k.1, hk⟩, rfl⟩
      · exact hu₀
  have hx₀_img : x₀ ∈ Φ '' K₀ :=
    closure_minimal hconv_sub (hK₀_compact.image hΦ_cont).isClosed hx₀
  rcases hx₀_img with ⟨⟨wt, pts⟩, ⟨⟨hwt_icc, hsum1⟩, hptsU⟩, hcomb0⟩
  exact ⟨wt, pts, hwt_icc, hsum1, fun k => hptsU k (mem_univ _), hcomb0⟩

private lemma filter_pos_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} {wt : Fin N → ℝ} {pts : Fin N → E}
    (hwt_nn : ∀ k, 0 ≤ wt k) (hsum1 : ∑ k, wt k = 1) (hcomb0 : ∑ k, wt k • pts k = 0) :
    ∃ (s : ℕ) (u : Fin s → E) (lam : Fin s → ℝ),
      (∀ j, ∃ k, u j = pts k) ∧
      (∀ j, 0 < lam j) ∧
      (∑ j, lam j = 1) ∧
      (∑ j, lam j • u j = 0) := by
  classical
  let tpos : Finset (Fin N) := Finset.univ.filter fun k => 0 < wt k
  let s : ℕ := tpos.card
  let e : Fin s ≃ tpos := (Fintype.equivFinOfCardEq (Fintype.card_coe tpos)).symm
  refine ⟨s, fun j => pts (e j).1, fun j => wt (e j).1, fun j => ⟨(e j).1, rfl⟩,
    fun j => (Finset.mem_filter.mp (e j).2).2, ?_, ?_⟩
  · rw [← hsum1]
    have hsub : ∑ j : Fin s, wt (e j).1 = ∑ k ∈ tpos, wt k := by
      rw [← Finset.sum_coe_sort tpos wt]
      exact Equiv.sum_comp e (fun x : tpos => wt x.1)
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ tpos) ?_
    intro k _ hk_not
    have hle : ¬ 0 < wt k := fun hp => hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
    linarith [hwt_nn k]
  · rw [← hcomb0]
    have hsub : ∑ j : Fin s, wt (e j).1 • pts (e j).1 = ∑ k ∈ tpos, wt k • pts k := by
      rw [← Finset.sum_coe_sort tpos (fun k => wt k • pts k)]
      exact Equiv.sum_comp e (fun x : tpos => wt x.1 • pts x.1)
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ tpos) ?_
    intro k _ hk_not
    have hle : ¬ 0 < wt k := fun hp => hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
    have h0 : wt k = 0 := by linarith [hwt_nn k]
    simp [h0]

end BipolarFiniteDim

/-- Lemma 4.1 (Balanced supporting contact family). -/
theorem lemma_4_1_balanced_contact_proved
    {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K)
    (hKsub : K ⊆ sphericalCap o a)
    {q : EuclideanSpace ℝ (Fin (d + 1))} (hq : q ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.pi / 2)
    (hrmax : r = sphericalInradius K)
    (hball : sphericalCap q r ⊆ K) :
    ∃ (s : ℕ) (u : Fin s → EuclideanSpace ℝ (Fin (d + 1))) (lam : Fin s → ℝ),
      (∀ j, u j ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ∧ ⟪u j, q⟫_ℝ = 0) ∧
      (∀ j, 0 < lam j) ∧
      (∑ j, lam j = 1) ∧
      (∑ j, lam j • u j = 0) ∧
      (∀ X ∈ K, ∀ j, ⟪X, u j⟫_ℝ ≤ Real.tan r * ⟪X, q⟫_ℝ) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hKne : K.Nonempty := ⟨q, hball (mem_sphericalCap_self hq)⟩
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith, hr⟩
  have hsin_lt_one : Real.sin r < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hr
  let W : Set E := {w ∈ unitSphere E | ∀ X ∈ K, (0 : ℝ) ≤ ⟪X, w⟫_ℝ}
  have hoW : o ∈ W := by
    refine ⟨ho, fun X hX => ?_⟩
    have hcos_a : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩
    exact le_trans hcos_a (hKsub hX).2
  have hW_ne : W.Nonempty := ⟨o, hoW⟩
  have hW_closed : IsClosed W := by
    have h1 : W = unitSphere E ∩ ⋂ X ∈ K, {w : E | (0 : ℝ) ≤ ⟪X, w⟫_ℝ} := by
      ext w; simp [W]
    rw [h1]
    refine Metric.isClosed_sphere.inter (isClosed_biInter fun X _ => ?_)
    exact isClosed_le continuous_const (continuous_const.inner (𝕜 := ℝ) continuous_id)
  have hW_compact : IsCompact W :=
    (isCompact_sphere (0 : E) 1).of_isClosed_subset hW_closed fun _ hw => hw.1
  have hW_ge_sin : ∀ w ∈ W, Real.sin r ≤ ⟪q, w⟫_ℝ := fun w hw =>
    sin_le_inner_of_sphericalCap_subset_closedHemisphere hq hw.1 hr0.le hr.le
      (hball.trans fun X hX => ⟨isClosedSphericallyConvex_subset_unitSphere hK hX, hw.2 X hX⟩)
  -- Helper: if min_{w ∈ W} ⟪p, w⟫ > sin r for some p ∈ S^d, contradict hrmax
  have h_no_strict_clear : ∀ p ∈ unitSphere E, ¬ (∀ w ∈ W, Real.sin r < ⟪p, w⟫_ℝ) := by
    intro p hp hall
    obtain ⟨wmin, hwmin, hmin⟩ := hW_compact.exists_isMinOn hW_ne
      (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
    have hlt : Real.sin r < ⟪p, wmin⟫_ℝ := hall wmin hwmin
    have hle1 : ⟪p, wmin⟫_ℝ ≤ 1 := inner_le_one_of_unitSphere hp hwmin.1
    let m := min (Real.sin r + (⟪p, wmin⟫_ℝ - Real.sin r) / 2) 1
    have hsin_lt_m : Real.sin r < m := lt_min (by linarith) hsin_lt_one
    have hm_le_wmin : m ≤ ⟪p, wmin⟫_ℝ := le_trans (min_le_left _ _) (by linarith)
    have hm_le_one : m ≤ 1 := min_le_right _ _
    let r' := Real.arcsin m
    have hr'_gt : r < r' := by
      have h1 : r = Real.arcsin (Real.sin r) :=
        (Real.arcsin_sin (by linarith) hr.le).symm
      rw [h1]
      exact Real.arcsin_lt_arcsin (by linarith) hsin_lt_m hm_le_one
    have hr'_le : r' ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two m
    have hsin_r' : Real.sin r' = m := Real.sin_arcsin (by linarith) hm_le_one
    have hball' : sphericalCap p r' ⊆ K := by
      intro x hx
      refine mem_of_forall_hemisphere hK hKne hx.1 ?_
      intro w hw hKw
      have hpw : Real.sin r' ≤ ⟪p, w⟫_ℝ := by
        rw [hsin_r']
        exact le_trans hm_le_wmin (hmin ⟨hw, hKw⟩)
      exact (sphericalCap_subset_closedHemisphere_of_sin_le hp hw (by linarith) hr'_le hpw hx).2
    have hle_inrad : r' ≤ sphericalInradius K :=
      le_sphericalInradius (by linarith) (by linarith [Real.pi_pos]) hp hball'
    linarith
  let W₀ : Set E := {w ∈ W | ⟪q, w⟫_ℝ = Real.sin r}
  have hW₀_ne : W₀.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply h_no_strict_clear q hq
    intro w hw
    have hge := hW_ge_sin w hw
    refine lt_of_le_of_ne hge ?_
    intro heq
    have : w ∈ W₀ := ⟨hw, heq.symm⟩
    rw [hemp] at this
    exact this
  have hW₀_closed : IsClosed W₀ :=
    hW_closed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hW₀_compact : IsCompact W₀ := hW_compact.of_isClosed_subset hW₀_closed fun _ hw => hw.1
  let uOf : E → E := fun w => (Real.cos r)⁻¹ • (Real.sin r • q - w)
  have huOf_cont : Continuous uOf := by
    dsimp only [uOf]
    fun_prop
  have huOf_props : ∀ w ∈ W₀,
      uOf w ∈ unitSphere E ∧ ⟪uOf w, q⟫_ℝ = 0 ∧
      w = Real.sin r • q - Real.cos r • uOf w ∧
      (∀ X ∈ K, ⟪X, uOf w⟫_ℝ ≤ Real.tan r * ⟪X, q⟫_ℝ) := by
    intro w hw
    have hw_unit : w ∈ unitSphere E := hw.1.1
    have hqw : ⟪q, w⟫_ℝ = Real.sin r := hw.2
    have huq : ⟪uOf w, q⟫_ℝ = 0 := by
      simp only [uOf, inner_smul_left, inner_sub_left, conj_trivial,
        real_inner_self_of_unitSphere hq, real_inner_comm q w, hqw]
      ring
    have hu_unit : uOf w ∈ unitSphere E := by
      rw [mem_unitSphere_iff]
      have hsq : ‖uOf w‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [uOf, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
          conj_trivial, real_inner_self_of_unitSphere hq, real_inner_self_of_unitSphere hw_unit,
          hqw, real_inner_comm q w]
        have htrig := Real.sin_sq_add_cos_sq r
        have hcos_ne : Real.cos r ≠ 0 := ne_of_gt hcos_pos
        field_simp [hcos_ne]
        nlinarith
      nlinarith [norm_nonneg (uOf w)]
    have hw_eq : w = Real.sin r • q - Real.cos r • uOf w := by
      simp only [uOf, smul_smul, mul_inv_cancel₀ (ne_of_gt hcos_pos), one_smul]
      abel
    have hsup : ∀ X ∈ K, ⟪X, uOf w⟫_ℝ ≤ Real.tan r * ⟪X, q⟫_ℝ := by
      intro X hX
      have hXw : 0 ≤ ⟪X, w⟫_ℝ := hw.1.2 X hX
      rw [hw_eq, inner_sub_right, inner_smul_right, inner_smul_right] at hXw
      rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ hcos_pos]
      linarith
    exact ⟨hu_unit, huq, hw_eq, hsup⟩
  let U : Set E := uOf '' W₀
  have hU_compact : IsCompact U := hW₀_compact.image huOf_cont
  have hU_ne : U.Nonempty := hW₀_ne.image uOf
  -- Show 0 ∈ closure (convexHull ℝ U) by Hahn-Banach separation
  have h0_mem_cl : (0 : E) ∈ closure (convexHull ℝ U) := by
    by_contra h0not
    obtain ⟨f, c, hf0, hfc⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ U).closure isClosed_closure h0not
    have hc_pos : 0 < c := by simpa using hf0
    let v₀ : E := (InnerProductSpace.toDual ℝ E).symm f
    have hv₀_inner : ∀ u : E, ⟪u, v₀⟫_ℝ = f u := by
      intro u
      rw [real_inner_comm]
      simp [v₀, InnerProductSpace.toDual_symm_apply]
    let v₁ : E := v₀ - ⟪v₀, q⟫_ℝ • q
    have hv₁_q : ⟪v₁, q⟫_ℝ = 0 := by
      simp [v₁, inner_sub_left, inner_smul_left, mem_unitSphere_iff.mp hq]
    have hv₁_gt : ∀ w ∈ W₀, c < ⟪uOf w, v₁⟫_ℝ := by
      intro w hw
      have huq : ⟪uOf w, q⟫_ℝ = 0 := (huOf_props w hw).2.1
      have h1 : ⟪uOf w, v₁⟫_ℝ = ⟪uOf w, v₀⟫_ℝ := by
        simp [v₁, inner_sub_right, inner_smul_right, huq]
      rw [h1, hv₀_inner]
      exact hfc (uOf w) (subset_closure (subset_convexHull ℝ U ⟨w, hw, rfl⟩))
    obtain ⟨w₀, hw₀⟩ := hW₀_ne
    have hv₁_ne : v₁ ≠ 0 := by
      intro h
      have := hv₁_gt w₀ hw₀
      rw [h, inner_zero_right] at this
      linarith
    have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
    let v : E := ‖v₁‖⁻¹ • v₁
    let η : ℝ := c / ‖v₁‖
    have hη_pos : 0 < η := div_pos hc_pos hv₁_pos
    have hv_unit : v ∈ unitSphere E := by
      rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hv₁_pos.le), inv_mul_cancel₀ (ne_of_gt hv₁_pos)]
    have hvq : ⟪v, q⟫_ℝ = 0 := by
      simp [v, inner_smul_left, hv₁_q]
    have hvw_neg : ∀ w ∈ W₀, ⟪v, w⟫_ℝ < -(η * Real.cos r) := by
      intro w hw
      have ⟨_, _, hw_eq, _⟩ := huOf_props w hw
      have hgt : η < ⟪uOf w, v⟫_ℝ := by
        dsimp [η, v]
        rw [inner_smul_right, div_eq_inv_mul]
        exact mul_lt_mul_of_pos_left (hv₁_gt w hw) (inv_pos.mpr hv₁_pos)
      have hvw_eq : ⟪v, w⟫_ℝ = -Real.cos r * ⟪uOf w, v⟫_ℝ := by
        conv_lhs => rw [hw_eq]
        rw [inner_sub_right, inner_smul_right, inner_smul_right, hvq, real_inner_comm v (uOf w)]
        ring
      rw [hvw_eq]
      nlinarith
    -- Split W into W₁ = {w ∈ W | -(η * cos r / 2) ≤ ⟪v, w⟫} and W \ W₁
    let W₁ : Set E := {w ∈ W | -(η * Real.cos r / 2) ≤ ⟪v, w⟫_ℝ}
    have hW₁_closed : IsClosed W₁ :=
      hW_closed.inter (isClosed_le continuous_const (continuous_const.inner (𝕜 := ℝ) continuous_id))
    have hW₁_compact : IsCompact W₁ := hW_compact.of_isClosed_subset hW₁_closed fun _ hw => hw.1
    have hW₁_gt : ∀ w ∈ W₁, Real.sin r < ⟪q, w⟫_ℝ := by
      intro w hw
      refine lt_of_le_of_ne (hW_ge_sin w hw.1) ?_
      intro heq
      have hw0 : w ∈ W₀ := ⟨hw.1, heq.symm⟩
      have hlt := hvw_neg w hw0
      have hge := hw.2
      nlinarith
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ W₁, Real.sin r + δ ≤ ⟪q, w⟫_ℝ := by
      by_cases hW₁_ne : W₁.Nonempty
      · have hcont_q : Continuous (fun w : E => ⟪q, w⟫_ℝ) :=
          continuous_const.inner (𝕜 := ℝ) continuous_id
        obtain ⟨w1, hw1, hmin1⟩ := hW₁_compact.exists_isMinOn hW₁_ne hcont_q.continuousOn
        refine ⟨⟪q, w1⟫_ℝ - Real.sin r, sub_pos.mpr (hW₁_gt w1 hw1), fun w hw => ?_⟩
        have hle : ⟪q, w1⟫_ℝ ≤ ⟪q, w⟫_ℝ := hmin1 hw
        linarith
      · exact ⟨1, one_pos, fun w hw => False.elim (hW₁_ne ⟨w, hw⟩)⟩
    rcases hex_δ with ⟨δ, hδ_pos, hW₁_gap⟩
    -- Pick small τ > 0
    let τ : ℝ := min (Real.pi / 4) (min (η * Real.cos r / 4) (δ / 4))
    have hτ_pos : 0 < τ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hτ_le_pi4 : τ ≤ Real.pi / 4 := min_le_left _ _
    have hτ_le_η : τ ≤ η * Real.cos r / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hτ_le_δ : τ ≤ δ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsinτ_pos : 0 < Real.sin τ :=
      Real.sin_pos_of_pos_of_lt_pi hτ_pos (by linarith [Real.pi_pos])
    have hsinτ_le_τ : Real.sin τ ≤ τ := Real.sin_le hτ_pos.le
    have hcosτ_nonneg : 0 ≤ Real.cos τ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hone_sub_cos : 1 - Real.cos τ ≤ Real.sin τ ^ 2 := by
      have hsq : (1 - Real.cos τ) * (1 + Real.cos τ) = Real.sin τ ^ 2 := by
        have := Real.sin_sq_add_cos_sq τ; nlinarith
      nlinarith
    let qτ : E := Real.cos τ • q - Real.sin τ • v
    have hqτ_unit : qτ ∈ unitSphere E := cos_smul_sub_sin_smul_mem_unitSphere hq hv_unit hvq τ
    apply h_no_strict_clear qτ hqτ_unit
    intro w hw
    have hqτw : ⟪qτ, w⟫_ℝ = Real.cos τ * ⟪q, w⟫_ℝ - Real.sin τ * ⟪v, w⟫_ℝ := by
      simp [qτ, inner_sub_left, inner_smul_left]
    rw [hqτw]
    by_cases hw1 : w ∈ W₁
    · have hgap := hW₁_gap w hw1
      have hvw_le1 : ⟪v, w⟫_ℝ ≤ 1 := inner_le_one_of_unitSphere hv_unit hw.1
      have hsinτ_le1 : Real.sin τ ≤ 1 := Real.sin_le_one τ
      have hqw_le1 : ⟪q, w⟫_ℝ ≤ 1 := inner_le_one_of_unitSphere hq hw.1
      have hcos_lb : Real.cos τ * ⟪q, w⟫_ℝ ≥ (Real.sin r + δ) - Real.sin τ ^ 2 := by
        have h1 : Real.cos τ * ⟪q, w⟫_ℝ ≥ Real.cos τ * (Real.sin r + δ) :=
          mul_le_mul_of_nonneg_left hgap hcosτ_nonneg
        have h2 : Real.sin r + δ ≤ 1 := by linarith
        have h3 : (1 - Real.cos τ) * (Real.sin r + δ) ≤ Real.sin τ ^ 2 := by
          nlinarith [hone_sub_cos]
        linarith
      have hsin_sq_le : Real.sin τ ^ 2 ≤ Real.sin τ := by nlinarith
      have hsinτ_le_δ : Real.sin τ ≤ δ / 4 := le_trans hsinτ_le_τ hτ_le_δ
      have hsin_vw : Real.sin τ * ⟪v, w⟫_ℝ ≤ Real.sin τ :=
        mul_le_of_le_one_right hsinτ_pos.le hvw_le1
      linarith
    · have hvw_lt : ⟪v, w⟫_ℝ < -(η * Real.cos r / 2) := by
        by_contra hge
        push Not at hge
        exact hw1 ⟨hw, hge⟩
      have hqw_ge : Real.sin r ≤ ⟪q, w⟫_ℝ := hW_ge_sin w hw
      have h1 : Real.cos τ * Real.sin r ≤ Real.cos τ * ⟪q, w⟫_ℝ :=
        mul_le_mul_of_nonneg_left hqw_ge hcosτ_nonneg
      have h2 : -(Real.sin τ * ⟪v, w⟫_ℝ) > Real.sin τ * (η * Real.cos r / 2) := by
        have := mul_lt_mul_of_pos_left hvw_lt hsinτ_pos
        linarith
      have h3 : (1 - Real.cos τ) * Real.sin r ≤ Real.sin τ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsin_lt_one.le (sub_nonneg.mpr (Real.cos_le_one τ))
        linarith [hone_sub_cos]
      have h4 : Real.sin τ ^ 2 < Real.sin τ * (η * Real.cos r / 2) := by
        have hlt : Real.sin τ < η * Real.cos r / 2 := by linarith
        have := mul_lt_mul_of_pos_left hlt hsinτ_pos
        linarith [sq (Real.sin τ)]
      linarith
  -- Extract finite positive convex combination from 0 ∈ closure (convexHull ℝ U)
  obtain ⟨wt, pts, hwt_icc, hsum1, hptsU, hcomb0⟩ :=
    exists_convex_comb_of_mem_closure_convexHull hU_compact hU_ne h0_mem_cl
  obtain ⟨s, u, lam, hu_mem, hlam_pos, hlam_sum, hbal⟩ :=
    filter_pos_convex_comb (fun k => (hwt_icc k).1) hsum1 hcomb0
  refine ⟨s, u, lam, ?_, hlam_pos, hlam_sum, hbal, ?_⟩
  · intro j
    obtain ⟨k, hjk⟩ := hu_mem j
    obtain ⟨w, hw₀, hwz⟩ := hptsU k
    rw [hjk, ← hwz]
    exact ⟨(huOf_props w hw₀).1, (huOf_props w hw₀).2.1⟩
  · intro X hX j
    obtain ⟨k, hjk⟩ := hu_mem j
    obtain ⟨w, hw₀, hwz⟩ := hptsU k
    rw [hjk, ← hwz]
    exact (huOf_props w hw₀).2.2.2 X hX

end BezdekCap
