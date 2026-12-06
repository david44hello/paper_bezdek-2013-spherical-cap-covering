/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Hypotheses
public import BezdekCap.Proofs.BasicGeo
public import BezdekCap.Proofs.BezdekSchneiderCap
public import BezdekCap.Proofs.FiniteDimFree
public import BezdekCap.Proofs.KKT
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory BigOperators Filter
open scoped InnerProductSpace Topology ENNReal

universe u

section HilbertBipolar

/-- Section 4.2 (Hilbert-space bipolar inradius identity: `dist(0, cl conv N) = sin r(K)`). -/
theorem hilbert_inradius_eq_dist_normal_hull_proved
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℝ H)
    {C : Set H} {w : H}
    (hC : IsClosedConvexCone C)
    (hw : w ∈ unitSphere H)
    (hCw : ∀ x ∈ C, (0 : ℝ) ≤ ⟪x, w⟫_ℝ)
    (hne : (C ∩ unitSphere H).Nonempty) :
    let N : Set H := {u ∈ unitSphere H | ∀ x ∈ C, (0 : ℝ) ≤ ⟪x, u⟫_ℝ}
    let D : Set H := closure (convexHull ℝ N)
    Metric.infDist (0 : H) D = Real.sin (sphericalInradius (C ∩ unitSphere H)) := by
  intro N D
  let K : Set H := C ∩ unitSphere H
  have hK : IsClosedSphericallyConvex K := ⟨C, w, hC, hw, hCw, rfl⟩
  have hwN : w ∈ N := ⟨hw, hCw⟩
  have hDne : D.Nonempty := ⟨w, subset_closure (subset_convexHull ℝ N hwN)⟩
  have hDconv : Convex ℝ D := (convex_convexHull ℝ N).closure
  have hDcomp : IsComplete D := isClosed_closure.isComplete
  obtain ⟨p, hpD, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex hDne hDcomp hDconv 0
  have hp_le : ∀ y ∈ D, ‖p‖ ≤ ‖y‖ := by
    intro y hy
    have h1 : ‖(0 : H) - p‖ = ⨅ z : D, ‖(0 : H) - (z : H)‖ := hpmin
    have hbdd : BddBelow (Set.range fun z : D => ‖(0 : H) - (z : H)‖) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
    have h2 : ⨅ z : D, ‖(0 : H) - (z : H)‖ ≤ ‖(0 : H) - y‖ :=
      ciInf_le hbdd (⟨y, hy⟩ : D)
    simpa [norm_neg] using h1.trans_le h2
  have hinfDist : Metric.infDist (0 : H) D = ‖p‖ := by
    refine le_antisymm ?_ ?_
    · simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : H)) hpD
    · rw [Metric.le_infDist hDne]
      intro y hy
      simpa [dist_zero_left] using hp_le y hy
  rw [hinfDist]
  have hp_le1 : ‖p‖ ≤ 1 := by
    have := hp_le w (subset_closure (subset_convexHull ℝ N hwN))
    rwa [mem_unitSphere_iff.mp hw] at this
  have hr_nn : 0 ≤ sphericalInradius K := sphericalInradius_nonneg K
  have hr_half : sphericalInradius K ≤ Real.pi / 2 :=
    sphericalInradius_le_pi_div_two_of_convex hdim hK
  refine le_antisymm ?_ ?_
  · -- ‖p‖ ≤ sin(r(K))
    by_cases hp0 : p = 0
    · rw [hp0, norm_zero]
      exact Real.sin_nonneg_of_mem_Icc ⟨hr_nn, by linarith [Real.pi_pos]⟩
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have hproj : ∀ y ∈ D, ‖p‖ ^ 2 ≤ ⟪p, y⟫_ℝ := by
        intro y hy
        have hle := (norm_eq_iInf_iff_real_inner_le_zero hDconv hpD).mp hpmin y hy
        rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hle
        linarith
      let q : H := ‖p‖⁻¹ • p
      have hq : q ∈ unitSphere H := by
        rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ (ne_of_gt hp_pos)]
      let b : ℝ := Real.arcsin ‖p‖
      have hb0 : 0 ≤ b := Real.arcsin_nonneg.mpr hp_pos.le
      have hb_half : b ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two ‖p‖
      have hsin_b : Real.sin b = ‖p‖ := Real.sin_arcsin (by linarith) hp_le1
      have hball : sphericalCap q b ⊆ K := by
        intro x hx
        refine mem_of_forall_hemisphere hK hne hx.1 ?_
        intro u hu hKu
        have huN : u ∈ N := by
          refine ⟨hu, fun z hzC => ?_⟩
          by_cases hz0 : z = 0
          · rw [hz0, inner_zero_left]
          · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
            have hz_unit : ‖z‖⁻¹ • z ∈ unitSphere H := by
              rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ (ne_of_gt hz_pos)]
            have hz_K : ‖z‖⁻¹ • z ∈ K := ⟨hC.2.2 z hzC ‖z‖⁻¹ (inv_nonneg.mpr hz_pos.le), hz_unit⟩
            have h1 := hKu (‖z‖⁻¹ • z) hz_K
            rw [inner_smul_left] at h1
            simp only [conj_trivial] at h1
            exact nonneg_of_mul_nonneg_right h1 (inv_pos.mpr hz_pos)
        have hqu : Real.sin b ≤ ⟪q, u⟫_ℝ := by
          rw [hsin_b]
          dsimp [q]
          rw [inner_smul_left]
          simp only [conj_trivial]
          have h1 := hproj u (subset_closure (subset_convexHull ℝ N huN))
          rw [inv_mul_eq_div, le_div_iff₀ hp_pos]
          nlinarith
        exact (sphericalCap_subset_closedHemisphere_of_sin_le hq hu hb0 hb_half hqu hx).2
      have hb_le_r : b ≤ sphericalInradius K :=
        le_sphericalInradius hb0 (by linarith [Real.pi_pos]) hq hball
      rw [← hsin_b]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], hb_half⟩ ⟨by linarith [Real.pi_pos], hr_half⟩ hb_le_r
  · -- sin(r(K)) ≤ ‖p‖
    have hr_le : sphericalInradius K ≤ Real.arcsin ‖p‖ := by
      by_cases hset : {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧ ∃ q ∈ unitSphere H, sphericalCap q r ⊆ K}.Nonempty
      · refine csSup_le hset ?_
        rintro b ⟨hb0, hbpi, q, hq, hqsub⟩
        have hb_half : b ≤ Real.pi / 2 :=
          le_trans (le_sphericalInradius hb0 hbpi hq hqsub) hr_half
        have hNsub : N ⊆ {y : H | Real.sin b ≤ ⟪q, y⟫_ℝ} := by
          intro u hu
          exact sin_le_inner_of_sphericalCap_subset_closedHemisphere hq hu.1 hb0 hb_half
            (hqsub.trans fun x hx => ⟨hx.2, hu.2 x hx.1⟩)
        have hhalf_conv : Convex ℝ {y : H | Real.sin b ≤ ⟪q, y⟫_ℝ} := by
          intro x hx y hy c d hc hd hcd
          simp only [mem_ofPred_eq] at hx hy ⊢
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc Real.sin b = (c + d) * Real.sin b := by rw [hcd, one_mul]
            _ = c * Real.sin b + d * Real.sin b := add_mul c d _
            _ ≤ c * ⟪q, x⟫_ℝ + d * ⟪q, y⟫_ℝ :=
                add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
        have hhalf_closed : IsClosed {y : H | Real.sin b ≤ ⟪q, y⟫_ℝ} :=
          isClosed_le continuous_const (continuous_const.inner (𝕜 := ℝ) continuous_id)
        have hDsub : D ⊆ {y : H | Real.sin b ≤ ⟪q, y⟫_ℝ} :=
          closure_minimal (convexHull_min hNsub hhalf_conv) hhalf_closed
        have hsin_le : Real.sin b ≤ ‖p‖ := by
          calc Real.sin b ≤ ⟪q, p⟫_ℝ := hDsub hpD
            _ ≤ ‖q‖ * ‖p‖ := real_inner_le_norm q p
            _ = ‖p‖ := by rw [mem_unitSphere_iff.mp hq, one_mul]
        have hb_eq : b = Real.arcsin (Real.sin b) :=
          (Real.arcsin_sin (by linarith [Real.pi_pos]) hb_half).symm
        rw [hb_eq]
        exact Real.arcsin_le_arcsin hsin_le
      · rw [sphericalInradius, Set.not_nonempty_iff_eq_empty.mp hset, Real.sSup_empty]
        exact Real.arcsin_nonneg.mpr (norm_nonneg p)
    have := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hr_half⟩
      ⟨by linarith [Real.pi_pos], Real.arcsin_le_pi_div_two ‖p‖⟩ hr_le
    rwa [Real.sin_arcsin (by linarith [norm_nonneg p]) hp_le1] at this

end HilbertBipolar

section FiniteSectionTransfer

/-- Enlarge a finite-dimensional submodule `F` inside `H` so that `k ≤ finrank ℝ F`,
    assuming `k ≤ Module.rank ℝ H`. -/
lemma exists_finDim_sup_ge {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : ℕ) (hdim : (k : Cardinal) ≤ Module.rank ℝ H)
    (F₀ : Submodule ℝ H) [FiniteDimensional ℝ F₀] :
    ∃ (F : Submodule ℝ H), FiniteDimensional ℝ F ∧ F₀ ≤ F ∧ k ≤ Module.finrank ℝ F := by
  induction k with
  | zero => exact ⟨F₀, inferInstance, le_rfl, Nat.zero_le _⟩
  | succ n ih =>
    have hdim_n : (n : Cardinal) ≤ Module.rank ℝ H :=
      le_trans (by exact_mod_cast Nat.le_succ n) hdim
    obtain ⟨F, hFfin, hF₀le, hFn⟩ := ih hdim_n
    haveI : FiniteDimensional ℝ F := hFfin
    by_cases hge : n + 1 ≤ Module.finrank ℝ F
    · exact ⟨F, hFfin, hF₀le, hge⟩
    · have hlt : Module.finrank ℝ F < n + 1 := not_le.mp hge
      have hne_top : F ≠ ⊤ := by
        intro htop
        have hrank : Module.rank ℝ H = (Module.finrank ℝ F : Cardinal) := by
          rw [← (LinearEquiv.ofTop F htop).rank_eq, Module.finrank_eq_rank ℝ F]
        rw [hrank] at hdim
        have : n + 1 ≤ Module.finrank ℝ F := by exact_mod_cast hdim
        omega
      obtain ⟨v, hv⟩ : ∃ v : H, v ∉ F := by
        by_contra hall; push Not at hall; apply hne_top; ext x; simp [hall x]
      let F' : Submodule ℝ H := F ⊔ Submodule.span ℝ ({v} : Set H)
      have : FiniteDimensional ℝ F' := Submodule.finiteDimensional_sup F (Submodule.span ℝ {v})
      have hstrict : F < F' := lt_of_le_of_ne le_sup_left fun heq =>
        hv (heq ▸ (le_sup_right : Submodule.span ℝ ({v} : Set H) ≤ F') (Submodule.subset_span rfl))
      have hfin_lt : Module.finrank ℝ F < Module.finrank ℝ F' :=
        Submodule.finrank_lt_finrank_of_lt hstrict
      exact ⟨F', inferInstance, hF₀le.trans le_sup_left, by omega⟩

/-- Finite-section transfer for a finite cover `K_1, ..., K_m` of `B(o, a)` in a real Hilbert
    space `H` with `k ≤ Module.rank ℝ H` (`k ≥ 2`): for every `ε > 0`, there exists a finite
    intrinsic dimension `d ≥ k - 1`, `o_F ∈ S^d`, and closed spherically convex sets
    `K_F : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1)))` covering `B_{S^d}(o_F, a)` with
    `sin(r(K_F i)) ≤ min 1 (sin(r(K i)) + ε)` (and `K_F i ⊆ B_{S^d}(o_F, a)` if `K i ⊆ B(o, a)`). -/
lemma hilbert_finite_section_cover
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {k : ℕ} (hk : 2 ≤ k) (hdim : (k : Cardinal) ≤ Module.rank ℝ H)
    {a : ℝ} {o : H} (ho : o ∈ unitSphere H)
    {m : ℕ} (K : Fin m → Set H)
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (_ : k - 1 ≤ d)
      (oF : EuclideanSpace ℝ (Fin (d + 1))) (_ : oF ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
      (KF : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1)))),
      (∀ i, IsClosedSphericallyConvex (KF i)) ∧
      (sphericalCap oF a ⊆ ⋃ i, KF i) ∧
      (∀ i, K i ⊆ sphericalCap o a → KF i ⊆ sphericalCap oF a) ∧
      (∀ i, Real.sin (sphericalInradius (KF i)) ≤ min 1 (Real.sin (sphericalInradius (K i)) + ε)) := by
  have hdim2 : (2 : Cardinal) ≤ Module.rank ℝ H :=
    le_trans (by exact_mod_cast hk) hdim
  choose C w hCcone hw hCw hKeq using hK
  -- For each i, pick a finite set of inward normals whose convex combination has norm ≤ sin r_i + ε
  have hex_fin : ∀ i : Fin m, ∃ (S : Finset H),
      (∀ u ∈ S, u ∈ unitSphere H ∧ ∀ x ∈ C i, (0 : ℝ) ≤ ⟪x, u⟫_ℝ) ∧
      ((K i).Nonempty → ∃ y ∈ convexHull ℝ (S : Set H), ‖y‖ ≤ Real.sin (sphericalInradius (K i)) + ε) := by
    intro i
    by_cases hne : (K i).Nonempty
    · have hne' : (C i ∩ unitSphere H).Nonempty := by rwa [← hKeq i]
      have hdist := hilbert_inradius_eq_dist_normal_hull_proved hdim2 (hCcone i) (hw i) (hCw i) hne'
      rw [← hKeq i] at hdist
      let N : Set H := {u ∈ unitSphere H | ∀ x ∈ C i, (0 : ℝ) ≤ ⟪x, u⟫_ℝ}
      have hNne : (convexHull ℝ N).Nonempty := ⟨w i, subset_convexHull ℝ N ⟨hw i, hCw i⟩⟩
      have hlt : Metric.infDist (0 : H) (closure (convexHull ℝ N)) <
          Real.sin (sphericalInradius (K i)) + ε := by linarith
      obtain ⟨y', hy'cl, hy'dist⟩ := (Metric.infDist_lt_iff (hNne.closure)).mp hlt
      rw [dist_zero_left] at hy'dist
      have hδ : 0 < Real.sin (sphericalInradius (K i)) + ε - ‖y'‖ := sub_pos.mpr hy'dist
      obtain ⟨y, hyconv, hyclose⟩ := Metric.mem_closure_iff.mp hy'cl _ hδ
      have hynorm : ‖y‖ ≤ Real.sin (sphericalInradius (K i)) + ε := by
        rw [dist_eq_norm] at hyclose
        have := norm_sub_norm_le y y'
        rw [norm_sub_rev] at this
        linarith
      rw [convexHull_eq] at hyconv
      rcases hyconv with ⟨ι, t, wt, z, hwt_nn, hwt_sum, hzN, hy_eq⟩
      classical
      let S : Finset H := t.image z
      refine ⟨S, ?_, fun _ => ⟨y, ?_, hynorm⟩⟩
      · intro u hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        exact hzN j hj
      · rw [← hy_eq]
        exact Finset.centerMass_mem_convexHull t hwt_nn (by linarith) fun j hj =>
          Finset.mem_coe.mpr (Finset.mem_image_of_mem z hj)
    · exact ⟨∅, by simp, fun h => False.elim (hne h)⟩
  choose S hS_prop hS_approx using hex_fin
  -- Form finite-dimensional subspace F₀ spanned by {o} ∪ {w i} ∪ ⋃ i, S i
  classical
  let G : Finset H := insert o (Finset.univ.image w ∪ Finset.univ.biUnion S)
  let F₀ : Submodule ℝ H := Submodule.span ℝ (G : Set H)
  haveI : FiniteDimensional ℝ F₀ := FiniteDimensional.span_of_finite ℝ G.finite_toSet
  obtain ⟨F, hFfin, hF₀le, hFdim⟩ := exists_finDim_sup_ge k hdim F₀
  haveI : FiniteDimensional ℝ F := hFfin
  have hoF_mem : o ∈ F := hF₀le (Submodule.subset_span (Finset.mem_insert_self o _))
  have hwF_mem : ∀ i, w i ∈ F := fun i =>
    hF₀le (Submodule.subset_span (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ i)))))
  have hSF_mem : ∀ i, ∀ u ∈ S i, u ∈ F := fun i u hu =>
    hF₀le (Submodule.subset_span (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩))))
  let n := Module.finrank ℝ F
  have hn : k ≤ n := hFdim
  let d := n - 1
  have hd_ge : k - 1 ≤ d := by omega
  have hdn : d + 1 = n := by omega
  -- Linear isometry equivalence F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))
  let b := stdOrthonormalBasis ℝ F
  let castE : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun z => WithLp.toLp 2 (z.ofLp ∘ finCongr hdn)
      invFun := fun z => WithLp.toLp 2 (z.ofLp ∘ (finCongr hdn).symm)
      left_inv := fun z => by ext i; simp
      right_inv := fun z => by ext i; simp
      map_add' := fun z₁ z₂ => by ext i; simp
      map_smul' := fun c z => by ext i; simp
      norm_map' := fun z => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Equiv.sum_comp (finCongr hdn) (fun i => ‖z i‖ ^ 2) }
  let eF : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := b.repr.trans castE
  let oF : EuclideanSpace ℝ (Fin (d + 1)) := eF ⟨o, hoF_mem⟩
  have hoF : oF ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [mem_unitSphere_iff, eF.norm_map]; exact mem_unitSphere_iff.mp ho
  let KF : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))) := fun i =>
    {z | (eF.symm z : H) ∈ K i}
  refine ⟨d, hd_ge, oF, hoF, KF, ?_, ?_, ?_, ?_⟩
  · -- Each KF i is IsClosedSphericallyConvex
    intro i
    let CF : Set (EuclideanSpace ℝ (Fin (d + 1))) := {z | (eF.symm z : H) ∈ C i}
    let wF : EuclideanSpace ℝ (Fin (d + 1)) := eF ⟨w i, hwF_mem i⟩
    have hwF : wF ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [mem_unitSphere_iff, eF.norm_map]; exact mem_unitSphere_iff.mp (hw i)
    refine ⟨CF, wF, ⟨?_, ?_, ?_⟩, hwF, ?_, ?_⟩
    · exact (hCcone i).1.preimage (continuous_subtype_val.comp eF.symm.continuous)
    · intro x hx y hy c d hc hd hcd
      show (eF.symm (c • x + d • y) : H) ∈ C i
      rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
      exact (hCcone i).2.1 hx hy hc hd hcd
    · intro x hx t ht
      show (eF.symm (t • x) : H) ∈ C i
      rw [map_smul, Submodule.coe_smul]
      exact (hCcone i).2.2 _ hx t ht
    · intro z hz
      have hinner : ⟪z, wF⟫_ℝ = ⟪(eF.symm z : H), w i⟫_ℝ := by
        calc ⟪z, wF⟫_ℝ = ⟪eF (eF.symm z), eF ⟨w i, hwF_mem i⟩⟫_ℝ := by rw [eF.apply_symm_apply]
          _ = ⟪eF.symm z, ⟨w i, hwF_mem i⟩⟫_ℝ := eF.inner_map_map _ _
          _ = ⟪(eF.symm z : H), w i⟫_ℝ := rfl
      rw [hinner]
      exact hCw i _ hz
    · ext z
      simp only [KF, CF, hKeq i, mem_ofPred_eq, mem_inter_iff, mem_unitSphere_iff]
      have hnorm : ‖(eF.symm z : H)‖ = ‖z‖ := eF.symm.norm_map z
      rw [hnorm]
  · -- Coverage of B(oF, a)
    intro z hz
    have hx_cap : (eF.symm z : H) ∈ sphericalCap o a := by
      refine ⟨?_, ?_⟩
      · rw [mem_unitSphere_iff]
        have h1 : ‖(eF.symm z : H)‖ = ‖z‖ := eF.symm.norm_map z
        rw [h1]; exact mem_unitSphere_iff.mp hz.1
      · have hinner : ⟪(eF.symm z : H), o⟫_ℝ = ⟪z, oF⟫_ℝ := by
          calc ⟪(eF.symm z : H), o⟫_ℝ = ⟪eF.symm z, ⟨o, hoF_mem⟩⟫_ℝ := rfl
            _ = ⟪eF (eF.symm z), eF ⟨o, hoF_mem⟩⟫_ℝ := (eF.inner_map_map _ _).symm
            _ = ⟪z, oF⟫_ℝ := by rw [eF.apply_symm_apply]
        rw [hinner]; exact hz.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx_cap)
    exact mem_iUnion.mpr ⟨i, hi⟩
  · -- Clipping preservation
    intro i hsub z hz
    have hx_cap := hsub hz
    refine ⟨?_, ?_⟩
    · rw [mem_unitSphere_iff]
      have h1 : ‖(eF.symm z : H)‖ = ‖z‖ := eF.symm.norm_map z
      rw [← h1]; exact mem_unitSphere_iff.mp hx_cap.1
    · have hinner : ⟪z, oF⟫_ℝ = ⟪(eF.symm z : H), o⟫_ℝ := by
        calc ⟪z, oF⟫_ℝ = ⟪eF (eF.symm z), eF ⟨o, hoF_mem⟩⟫_ℝ := by rw [eF.apply_symm_apply]
          _ = ⟪eF.symm z, ⟨o, hoF_mem⟩⟫_ℝ := eF.inner_map_map _ _
          _ = ⟪(eF.symm z : H), o⟫_ℝ := rfl
      rw [hinner]; exact hx_cap.2
  · -- Inradius bound: sin(r(KF i)) ≤ min 1 (sin(r(K i)) + ε)
    intro i
    refine le_min (Real.sin_le_one _) ?_
    by_cases hne : (K i).Nonempty
    · obtain ⟨y, hyconv, hynorm⟩ := hS_approx i hne
      have hdim_d : (2 : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
        rank_euclideanSpace_ge_two (by omega)
      have hKF_conv : IsClosedSphericallyConvex (KF i) := by
        let CF : Set (EuclideanSpace ℝ (Fin (d + 1))) := {z | (eF.symm z : H) ∈ C i}
        let wF : EuclideanSpace ℝ (Fin (d + 1)) := eF ⟨w i, hwF_mem i⟩
        refine ⟨CF, wF, ⟨(hCcone i).1.preimage (continuous_subtype_val.comp eF.symm.continuous),
          fun x hx y hy c d hc hd hcd => by
            show (eF.symm (c • x + d • y) : H) ∈ C i
            rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
            exact (hCcone i).2.1 hx hy hc hd hcd,
          fun x hx t ht => by
            show (eF.symm (t • x) : H) ∈ C i
            rw [map_smul, Submodule.coe_smul]
            exact (hCcone i).2.2 _ hx t ht⟩,
          by rw [mem_unitSphere_iff, eF.norm_map]; exact mem_unitSphere_iff.mp (hw i),
          fun z hz => by
            have : ⟪z, wF⟫_ℝ = ⟪(eF.symm z : H), w i⟫_ℝ := by
              calc ⟪z, wF⟫_ℝ = ⟪eF (eF.symm z), eF ⟨w i, hwF_mem i⟩⟫_ℝ := by rw [eF.apply_symm_apply]
                _ = ⟪eF.symm z, ⟨w i, hwF_mem i⟩⟫_ℝ := eF.inner_map_map _ _
                _ = ⟪(eF.symm z : H), w i⟫_ℝ := rfl
            rw [this]; exact hCw i _ hz,
          by
            ext z; simp only [KF, CF, hKeq i, mem_ofPred_eq, mem_inter_iff, mem_unitSphere_iff]
            have hnorm : ‖(eF.symm z : H)‖ = ‖z‖ := eF.symm.norm_map z
            rw [hnorm]⟩
      have hrF_nn : 0 ≤ sphericalInradius (KF i) := sphericalInradius_nonneg (KF i)
      have hrF_half : sphericalInradius (KF i) ≤ Real.pi / 2 :=
        sphericalInradius_le_pi_div_two_of_convex hdim_d hKF_conv
      -- For every b with B(qF, b) ⊆ KF i, show sin b ≤ ‖y‖
      have hrF_le_arcsin : sphericalInradius (KF i) ≤ Real.arcsin (min 1 ‖y‖) := by
        by_cases hset : {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧
            ∃ q ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), sphericalCap q r ⊆ KF i}.Nonempty
        · refine csSup_le hset ?_
          rintro b ⟨hb0, hbpi, qF, hqF, hball⟩
          have hb_half : b ≤ Real.pi / 2 :=
            le_trans (le_sphericalInradius hb0 hbpi hqF hball) hrF_half
          let qH : H := (eF.symm qF : H)
          have hqH_unit : qH ∈ unitSphere H := by
            rw [mem_unitSphere_iff]
            have h1 : ‖qH‖ = ‖qF‖ := eF.symm.norm_map qF
            rw [h1]; exact mem_unitSphere_iff.mp hqF
          have hS_ge : ∀ u ∈ S i, Real.sin b ≤ ⟪qH, u⟫_ℝ := by
            intro u hu
            let uF : EuclideanSpace ℝ (Fin (d + 1)) := eF ⟨u, hSF_mem i u hu⟩
            have huF : uF ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
              rw [mem_unitSphere_iff, eF.norm_map]; exact mem_unitSphere_iff.mp (hS_prop i u hu).1
            have hsub_hemi : sphericalCap qF b ⊆ closedHemisphere uF := by
              intro z hz
              refine ⟨hz.1, ?_⟩
              have hzK : (eF.symm z : H) ∈ K i := hball hz
              rw [hKeq i] at hzK
              have hinner : ⟪z, uF⟫_ℝ = ⟪(eF.symm z : H), u⟫_ℝ := by
                calc ⟪z, uF⟫_ℝ = ⟪eF (eF.symm z), eF ⟨u, hSF_mem i u hu⟩⟫_ℝ := by rw [eF.apply_symm_apply]
                  _ = ⟪eF.symm z, ⟨u, hSF_mem i u hu⟩⟫_ℝ := eF.inner_map_map _ _
                  _ = ⟪(eF.symm z : H), u⟫_ℝ := rfl
              rw [hinner]
              exact (hS_prop i u hu).2 _ hzK.1
            have h1 := sin_le_inner_of_sphericalCap_subset_closedHemisphere hqF huF hb0 hb_half hsub_hemi
            have hinner : ⟪qF, uF⟫_ℝ = ⟪qH, u⟫_ℝ := by
              calc ⟪qF, uF⟫_ℝ = ⟪eF (eF.symm qF), eF ⟨u, hSF_mem i u hu⟩⟫_ℝ := by rw [eF.apply_symm_apply]
                _ = ⟪eF.symm qF, ⟨u, hSF_mem i u hu⟩⟫_ℝ := eF.inner_map_map _ _
                _ = ⟪qH, u⟫_ℝ := rfl
            rwa [hinner] at h1
          have hconv_ge : Real.sin b ≤ ⟪qH, y⟫_ℝ := by
            have hconv : Convex ℝ {v : H | Real.sin b ≤ ⟪qH, v⟫_ℝ} := by
              intro x hx v hv c d hc hd hcd
              simp only [mem_ofPred_eq] at hx hv ⊢
              rw [inner_add_right, inner_smul_right, inner_smul_right]
              calc Real.sin b = (c + d) * Real.sin b := by rw [hcd, one_mul]
                _ = c * Real.sin b + d * Real.sin b := add_mul c d _
                _ ≤ c * ⟪qH, x⟫_ℝ + d * ⟪qH, v⟫_ℝ :=
                    add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hv hd)
            exact convexHull_min (fun u hu => hS_ge u (Finset.mem_coe.mp hu)) hconv hyconv
          have hsin_le_y : Real.sin b ≤ min 1 ‖y‖ := by
            refine le_min (Real.sin_le_one b) ?_
            calc Real.sin b ≤ ⟪qH, y⟫_ℝ := hconv_ge
              _ ≤ ‖qH‖ * ‖y‖ := real_inner_le_norm qH y
              _ = ‖y‖ := by rw [mem_unitSphere_iff.mp hqH_unit, one_mul]
          have hb_eq : b = Real.arcsin (Real.sin b) :=
            (Real.arcsin_sin (by linarith [Real.pi_pos]) hb_half).symm
          rw [hb_eq]
          exact Real.arcsin_le_arcsin hsin_le_y
        · rw [sphericalInradius, Set.not_nonempty_iff_eq_empty.mp hset, Real.sSup_empty]
          exact Real.arcsin_nonneg.mpr (le_min zero_le_one (norm_nonneg y))
      have hsin_le := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], hrF_half⟩
        ⟨by linarith [Real.pi_pos], Real.arcsin_le_pi_div_two (min 1 ‖y‖)⟩ hrF_le_arcsin
      have hmin_nn : 0 ≤ min 1 ‖y‖ := le_min zero_le_one (norm_nonneg y)
      rw [Real.sin_arcsin (by linarith) (min_le_left _ _)] at hsin_le
      exact le_trans hsin_le (le_trans (min_le_right _ _) hynorm)
    · -- K i = ∅ => KF i = ∅ => r(KF i) = 0
      have hKF_empty : KF i = ∅ := by
        ext z; simp only [KF, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hz; exact hne ⟨(eF.symm z : H), hz⟩
      rw [hKF_empty, sphericalInradius_empty, Real.sin_zero]
      have hnn := sphericalInradius_nonneg (K i)
      have hle := sphericalInradius_le_pi_div_two_of_convex hdim2 ⟨C i, w i, hCcone i, hw i, hCw i, hKeq i⟩
      have hs := Real.sin_nonneg_of_mem_Icc ⟨hnn, by linarith [Real.pi_pos]⟩
      linarith

end FiniteSectionTransfer

section S1LargeCap

/-- On the circle `S^1` (`dim H = 2`), any closed spherically convex set in a closed semicircle
    covers an angular set of Lebesgue measure at most `2 * r(K)`. -/
private lemma circle_arc_measure_le_two_inradius
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hdim : Module.rank ℝ H = 2)
    {o o_orth : H} (ho : o ∈ unitSphere H) (ho' : o_orth ∈ unitSphere H) (horth : ⟪o, o_orth⟫_ℝ = 0)
    {K : Set H} (hK : IsClosedSphericallyConvex K)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi) :
    let γ : ℝ → H := fun θ => Real.cos θ • o + Real.sin θ • o_orth
    (volume : Measure ℝ) {θ ∈ Icc (-a) a | γ θ ∈ K} ≤
      ENNReal.ofReal (2 * sphericalInradius K) := by
  intro γ
  have horth' : ⟪o_orth, o⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hγ_unit : ∀ θ, γ θ ∈ unitSphere H := fun θ =>
    cos_smul_add_sin_smul_mem_unitSphere ho ho' horth' θ
  have hγ_inner : ∀ θ₁ θ₂, ⟪γ θ₁, γ θ₂⟫_ℝ = Real.cos (θ₁ - θ₂) := by
    intro θ₁ θ₂
    dsimp [γ]
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, real_inner_self_of_unitSphere ho, real_inner_self_of_unitSphere ho',
      horth, horth']
    rw [Real.cos_sub]; ring
  have hγ_cont : Continuous γ :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hγ_period : ∀ θ, γ (θ + 2 * Real.pi) = γ θ := by
    intro θ; simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  -- Every unit vector x ∈ S(H) equals γ(φ) for some φ ∈ [-π, π]
  have hγ_surj : ∀ x ∈ unitSphere H, ∃ φ ∈ Icc (-Real.pi) Real.pi, γ φ = x := by
    intro x hx
    -- Since rank H = 2 and {o, o_orth} is orthonormal, x = ⟪x, o⟫ o + ⟪x, o_orth⟫ o_orth
    have hspan : Submodule.span ℝ ({o, o_orth} : Set H) = ⊤ := by
      haveI : FiniteDimensional ℝ H := FiniteDimensional.of_rank_eq_nat (by exact_mod_cast hdim)
      have hfin : Module.finrank ℝ H = 2 := by
        have := Module.finrank_eq_rank ℝ H
        rw [hdim] at this; exact_mod_cast this
      have hli : LinearIndependent ℝ ![o, o_orth] := by
        have hon : Orthonormal ℝ ![o, o_orth] := by
          refine ⟨fun i => ?_, fun i j hij => ?_⟩
          · fin_cases i
            · exact mem_unitSphere_iff.mp ho
            · exact mem_unitSphere_iff.mp ho'
          · fin_cases i <;> fin_cases j
            · exact False.elim (hij rfl)
            · exact horth
            · exact horth'
            · exact False.elim (hij rfl)
        exact hon.linearIndependent
      have hsub_fin : Module.finrank ℝ (Submodule.span ℝ (Set.range ![o, o_orth])) = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hrange : Set.range ![o, o_orth] = ({o, o_orth} : Set H) := by
        ext v
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [hrange] at hsub_fin
      exact Submodule.eq_top_of_finrank_eq (by rw [hsub_fin, hfin])
    have hx_decomp : x = ⟪x, o⟫_ℝ • o + ⟪x, o_orth⟫_ℝ • o_orth := by
      have hmem : x ∈ Submodule.span ℝ ({o, o_orth} : Set H) := hspan ▸ Submodule.mem_top
      rw [Submodule.mem_span_pair] at hmem
      rcases hmem with ⟨c₁, c₂, rfl⟩
      have h1 : ⟪c₁ • o + c₂ • o_orth, o⟫_ℝ = c₁ := by
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp [mem_unitSphere_iff.mp ho, horth']
      have h2 : ⟪c₁ • o + c₂ • o_orth, o_orth⟫_ℝ = c₂ := by
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp [mem_unitSphere_iff.mp ho', horth]
      rw [h1, h2]
    have hsq : ⟪x, o⟫_ℝ ^ 2 + ⟪x, o_orth⟫_ℝ ^ 2 = 1 := by
      have h1 : ‖x‖ ^ 2 = 1 := by rw [mem_unitSphere_iff.mp hx, one_pow]
      rw [← real_inner_self_eq_norm_sq] at h1
      conv_lhs at h1 => rw [hx_decomp]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right] at h1
      simp only [conj_trivial, real_inner_self_of_unitSphere ho, real_inner_self_of_unitSphere ho',
        horth, horth'] at h1
      linarith
    let α := Real.arccos ⟪x, o⟫_ℝ
    have hcosα : Real.cos α = ⟪x, o⟫_ℝ :=
      Real.cos_arccos (neg_one_le_inner_of_unitSphere hx ho) (inner_le_one_of_unitSphere hx ho)
    have hsinα : Real.sin α = |⟪x, o_orth⟫_ℝ| := by
      rw [Real.sin_arccos, ← Real.sqrt_sq_eq_abs]
      congr 1; linarith
    by_cases hpos : 0 ≤ ⟪x, o_orth⟫_ℝ
    · refine ⟨α, ⟨by linarith [Real.arccos_nonneg ⟪x, o⟫_ℝ, Real.pi_pos], Real.arccos_le_pi _⟩, ?_⟩
      dsimp [γ]; rw [hcosα, hsinα, abs_of_nonneg hpos, ← hx_decomp]
    · push Not at hpos
      refine ⟨-α, ⟨by linarith [Real.arccos_le_pi ⟪x, o⟫_ℝ], by linarith [Real.arccos_nonneg ⟪x, o⟫_ℝ, Real.pi_pos]⟩, ?_⟩
      dsimp [γ]; rw [Real.cos_neg, Real.sin_neg, hcosα, hsinα, abs_of_neg hpos, neg_neg, ← hx_decomp]
  -- Decompose K = C ∩ S(H) ⊆ closedHemisphere w, write w = γ(φ) with φ ∈ [-π, π]
  rcases hK with ⟨C, w, hCcone, hw, hCw, rfl⟩
  obtain ⟨φ, ⟨hφ_lo, hφ_hi⟩, hγφ⟩ := hγ_surj w hw
  -- Define J := {θ ∈ Ioo (φ - π/2) (φ + π/2) | γ θ ∈ C ∩ unitSphere H}
  let J : Set ℝ := {θ ∈ Ioo (φ - Real.pi / 2) (φ + Real.pi / 2) | γ θ ∈ C ∩ unitSphere H}
  have hJ_vol : volume J ≤ ENNReal.ofReal (2 * sphericalInradius (C ∩ unitSphere H)) := by
    by_cases hJne : J.Nonempty
    · have hJ_bdd_above : BddAbove J := ⟨φ + Real.pi / 2, fun _ h => h.1.2.le⟩
      have hJ_bdd_below : BddBelow J := ⟨φ - Real.pi / 2, fun _ h => h.1.1.le⟩
      let α := sInf J
      let β := sSup J
      have hJsub : J ⊆ Icc α β := fun t ht => ⟨csInf_le hJ_bdd_below ht, le_csSup hJ_bdd_above ht⟩
      have hspan_le : β - α ≤ 2 * sphericalInradius (C ∩ unitSphere H) := by
        -- Show ∀ t₁ ∈ J, ∀ t₂ ∈ J, t₂ - t₁ ≤ 2 * r(K)
        have hpair : ∀ t₁ ∈ J, ∀ t₂ ∈ J, t₂ - t₁ ≤ 2 * sphericalInradius (C ∩ unitSphere H) := by
          intro t₁ ht₁ t₂ ht₂
          by_cases hle : t₁ ≤ t₂
          · let mid := (t₁ + t₂) / 2
            let rad := (t₂ - t₁) / 2
            have hrad0 : 0 ≤ rad := by dsimp [rad]; linarith
            have hrad_lt : rad < Real.pi / 2 := by
              have := ht₁.1.1; have := ht₂.1.2; dsimp [rad]; linarith
            have hball : sphericalCap (γ mid) rad ⊆ C ∩ unitSphere H := by
              intro x hx
              obtain ⟨ψ₀, _, rfl⟩ := hγ_surj x hx.1
              -- Shift ψ₀ by multiple of 2π into [mid - π, mid + π]
              have hex_ψ : ∃ ψ : ℝ, γ ψ = γ ψ₀ ∧ |ψ - mid| ≤ Real.pi := by
                let k : ℤ := ⌊(mid + Real.pi - ψ₀) / (2 * Real.pi)⌋
                refine ⟨ψ₀ + k * (2 * Real.pi), ?_, ?_⟩
                · dsimp [γ]
                  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
                · have hfl := Int.floor_le ((mid + Real.pi - ψ₀) / (2 * Real.pi))
                  have hlt := Int.lt_floor_add_one ((mid + Real.pi - ψ₀) / (2 * Real.pi))
                  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
                  rw [le_div_iff₀ h2pi] at hfl
                  rw [div_lt_iff₀ h2pi] at hlt
                  rw [abs_le]
                  constructor <;> linarith
              rcases hex_ψ with ⟨ψ, hγeq, hψ_dist⟩
              rw [← hγeq] at hx ⊢
              have hcos_ge : Real.cos rad ≤ Real.cos (ψ - mid) := by
                have := hx.2; rwa [hγ_inner] at this
              have hψ_abs_le : |ψ - mid| ≤ rad := by
                by_contra hgt; push Not at hgt
                have hcos_abs : Real.cos (ψ - mid) = Real.cos |ψ - mid| := by
                  rcases le_total 0 (ψ - mid) with h | h
                  · rw [abs_of_nonneg h]
                  · rw [abs_of_nonpos h, Real.cos_neg]
                rw [hcos_abs] at hcos_ge
                have := Real.strictAntiOn_cos ⟨hrad0, by linarith [Real.pi_pos]⟩
                  ⟨abs_nonneg _, hψ_dist⟩ hgt
                linarith
              have hψ_lo : t₁ ≤ ψ := by
                have := (abs_le.mp hψ_abs_le).1; dsimp [mid, rad] at this; linarith
              have hψ_hi : ψ ≤ t₂ := by
                have := (abs_le.mp hψ_abs_le).2; dsimp [mid, rad] at this; linarith
              by_cases heq12 : t₁ = t₂
              · have hψ_eq : ψ = t₁ := by linarith
                rw [hψ_eq]; exact ht₁.2
              · have hlt12 : t₁ < t₂ := lt_of_le_of_ne hle heq12
                have hsin_pos : 0 < Real.sin (t₂ - t₁) :=
                  Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt12) (by dsimp [rad] at hrad_lt; linarith)
                have hc1 : 0 ≤ Real.sin (t₂ - ψ) :=
                  Real.sin_nonneg_of_mem_Icc ⟨by linarith, by dsimp [rad] at hrad_lt; linarith⟩
                have hc2 : 0 ≤ Real.sin (ψ - t₁) :=
                  Real.sin_nonneg_of_mem_Icc ⟨by linarith, by dsimp [rad] at hrad_lt; linarith⟩
                have hcomb : Real.sin (t₂ - ψ) • γ t₁ + Real.sin (ψ - t₁) • γ t₂ =
                    Real.sin (t₂ - t₁) • γ ψ := by
                  dsimp [γ]
                  rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
                    smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
                  congr 1
                  · congr 1
                    have h1 : t₂ - ψ = (t₂ - t₁) - (ψ - t₁) := by ring
                    have h2 : t₂ = (t₂ - t₁) + t₁ := by ring
                    have h3 : ψ = t₁ + (ψ - t₁) := by ring
                    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
                    ring
                  · congr 1
                    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
                    ring
                have hsum_in : Real.sin (t₂ - ψ) • γ t₁ + Real.sin (ψ - t₁) • γ t₂ ∈ C := by
                  by_cases hsum0 : Real.sin (t₂ - ψ) + Real.sin (ψ - t₁) = 0
                  · have hs1 : Real.sin (t₂ - ψ) = 0 := by linarith
                    have hs2 : Real.sin (ψ - t₁) = 0 := by linarith
                    rw [hs1, hs2, zero_smul, zero_smul, add_zero]
                    simpa using hCcone.2.2 _ ht₁.2.1 0 le_rfl
                  · have hs_pos : 0 < Real.sin (t₂ - ψ) + Real.sin (ψ - t₁) :=
                      lt_of_le_of_ne (add_nonneg hc1 hc2) (Ne.symm hsum0)
                    let S := Real.sin (t₂ - ψ) + Real.sin (ψ - t₁)
                    have hmem_conv : (Real.sin (t₂ - ψ) / S) • γ t₁ + (Real.sin (ψ - t₁) / S) • γ t₂ ∈ C :=
                      hCcone.2.1 ht₁.2.1 ht₂.2.1 (div_nonneg hc1 hs_pos.le)
                        (div_nonneg hc2 hs_pos.le) (by dsimp [S]; field_simp [ne_of_gt hs_pos])
                    have hsm := hCcone.2.2 _ hmem_conv S hs_pos.le
                    rw [smul_add, smul_smul, smul_smul,
                      mul_div_cancel₀ _ (ne_of_gt hs_pos), mul_div_cancel₀ _ (ne_of_gt hs_pos)] at hsm
                    exact hsm
                rw [hcomb] at hsum_in
                have hγC : γ ψ ∈ C := by
                  have := hCcone.2.2 _ hsum_in (Real.sin (t₂ - t₁))⁻¹ (inv_nonneg.mpr hsin_pos.le)
                  rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hsin_pos), one_smul] at this
                exact ⟨hγC, hγ_unit ψ⟩
            have hle_inrad := le_sphericalInradius hrad0 (by linarith [Real.pi_pos]) (hγ_unit mid) hball
            dsimp [rad] at hle_inrad; linarith
          · linarith [sphericalInradius_nonneg (C ∩ unitSphere H)]
        have h1 : ∀ t₁ ∈ J, β - t₁ ≤ 2 * sphericalInradius (C ∩ unitSphere H) := by
          intro t₁ ht₁
          have : β ≤ t₁ + 2 * sphericalInradius (C ∩ unitSphere H) :=
            csSup_le hJne fun t₂ ht₂ => by linarith [hpair t₁ ht₁ t₂ ht₂]
          linarith
        have h2 : β - 2 * sphericalInradius (C ∩ unitSphere H) ≤ α :=
          le_csInf hJne fun t₁ ht₁ => by linarith [h1 t₁ ht₁]
        linarith
      calc volume J ≤ volume (Icc α β) := measure_mono hJsub
        _ = ENNReal.ofReal (β - α) := Real.volume_Icc
        _ ≤ ENNReal.ofReal (2 * sphericalInradius (C ∩ unitSphere H)) :=
            ENNReal.ofReal_le_ofReal hspan_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hJne, measure_empty]
      exact bot_le
  -- Relate {θ ∈ Icc (-a) a | γ θ ∈ K} to J via a disjoint 2-piece shift into Ioc (φ - π) (φ + π)
  let S : Set ℝ := {θ ∈ Icc (-a) a | γ θ ∈ C ∩ unitSphere H}
  have hS_sub_pi : S ⊆ Icc (-Real.pi) Real.pi := fun θ hθ => ⟨by linarith [hθ.1.1], by linarith [hθ.1.2]⟩
  -- Every θ ∈ S has 0 ≤ cos(θ - φ)
  have hS_cos : ∀ θ ∈ S, 0 ≤ Real.cos (θ - φ) := by
    intro θ hθ
    have h1 := hCw (γ θ) hθ.2.1
    rwa [← hγφ, hγ_inner] at h1
  -- For any t ∈ Ioc (φ - π) (φ + π) with γ t ∈ C ∩ unitSphere H, t ∈ J ∪ {φ - π/2, φ + π/2}
  have hmem_J : ∀ t ∈ Ioc (φ - Real.pi) (φ + Real.pi), γ t ∈ C ∩ unitSphere H →
      t ∈ J ∪ ({φ - Real.pi / 2, φ + Real.pi / 2} : Set ℝ) := by
    intro t ht htK
    have hcos_nn : 0 ≤ Real.cos (t - φ) := by
      have h1 := hCw (γ t) htK.1
      rwa [← hγφ, hγ_inner] at h1
    have hlo : φ - Real.pi / 2 ≤ t := by
      by_contra hlt; push Not at hlt
      have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (x := φ - t) (by linarith) (by linarith [ht.1, Real.pi_pos])
      rw [show φ - t = -(t - φ) by ring, Real.cos_neg] at hneg
      linarith
    have hhi : t ≤ φ + Real.pi / 2 := by
      by_contra hgt; push Not at hgt
      have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (x := t - φ) (by linarith) (by linarith [ht.2, Real.pi_pos])
      linarith
    by_cases h1 : t = φ - Real.pi / 2
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : t = φ + Real.pi / 2
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨⟨lt_of_le_of_ne hlo (Ne.symm h1), lt_of_le_of_ne hhi h2⟩, htK⟩
  -- Measurable shift splitting Ioc (-π) π into two disjoint pieces mapped into Ioc (φ - π) (φ + π)
  have hJ_aug : volume (J ∪ ({φ - Real.pi / 2, φ + Real.pi / 2} : Set ℝ)) = volume J := by
    have hnull : volume ({φ - Real.pi / 2, φ + Real.pi / 2} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero volume
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
      (measure_mono subset_union_left)
  have hS_ioc : volume S = volume (S ∩ Ioc (-Real.pi) Real.pi) := by
    have hdiff : S \ (S ∩ Ioc (-Real.pi) Real.pi) ⊆ ({-Real.pi} : Set ℝ) := by
      intro θ ⟨hθS, hnot⟩
      have h1 := hS_sub_pi hθS
      simp only [mem_inter_iff, mem_Ioc, not_and, not_lt] at hnot
      have hle : θ ≤ -Real.pi := by
        by_contra hgt; push Not at hgt
        exact (not_le_of_gt hgt) (hnot hθS hgt |> fun h => by linarith [h1.2])
      exact le_antisymm hle h1.1
    have hnull : volume (S \ (S ∩ Ioc (-Real.pi) Real.pi)) = 0 :=
      measure_mono_null hdiff (measure_singleton _)
    exact (measure_eq_measure_of_null_diff inter_subset_left hnull).symm
  rw [hS_ioc]
  let S' := S ∩ Ioc (-Real.pi) Real.pi
  let Jaug := J ∪ ({φ - Real.pi / 2, φ + Real.pi / 2} : Set ℝ)
  have hJaug_meas : MeasurableSet Jaug :=
    (measurableSet_Ioo.inter ((hCcone.1.inter Metric.isClosed_sphere).preimage hγ_cont).measurableSet).union
      (Set.toFinite _).measurableSet
  have hS'_le_Jaug : volume S' ≤ volume Jaug := by
    by_cases hφ0 : 0 ≤ φ
    · let S₁ := S' ∩ Ioc (-Real.pi) (φ - Real.pi)
      let S₂ := S' ∩ Ioc (φ - Real.pi) Real.pi
      have hS'_eq : S' = S₁ ∪ S₂ := by
        ext θ
        simp only [S₁, S₂, mem_union, mem_inter_iff, mem_Ioc]
        constructor
        · intro h
          rcases le_or_gt θ (φ - Real.pi) with hle | hgt
          · exact Or.inl ⟨h, h.2.1, hle⟩
          · exact Or.inr ⟨h, hgt, h.2.2⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hshift1 : (fun t => t + 2 * Real.pi) '' S₁ ⊆ Jaug ∩ Ioc Real.pi (φ + Real.pi) := by
        rintro _ ⟨θ, ⟨⟨hθS, _⟩, hθlo, hθhi⟩, rfl⟩
        have hmem : θ + 2 * Real.pi ∈ Ioc (φ - Real.pi) (φ + Real.pi) := ⟨by linarith, by linarith⟩
        have hKmem : γ (θ + 2 * Real.pi) ∈ C ∩ unitSphere H := by rw [hγ_period]; exact hθS.2
        exact ⟨hmem_J _ hmem hKmem, by linarith, by linarith⟩
      have hshift2 : S₂ ⊆ Jaug ∩ Ioc (φ - Real.pi) Real.pi := by
        rintro θ ⟨⟨hθS, _⟩, hθlo, hθhi⟩
        have hmem : θ ∈ Ioc (φ - Real.pi) (φ + Real.pi) := ⟨hθlo, by linarith⟩
        exact ⟨hmem_J _ hmem hθS.2, hθlo, hθhi⟩
      have hvol1 : volume S₁ ≤ volume (Jaug ∩ Ioc Real.pi (φ + Real.pi)) := by
        have hadd : volume ((fun t => t + 2 * Real.pi) '' S₁) = volume S₁ := by
          have : (fun t => t + 2 * Real.pi) '' S₁ = (fun t => t + -(2 * Real.pi)) ⁻¹' S₁ := by
            ext x; simp only [mem_image, mem_preimage]
            exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← hyx, add_neg_cancel_right],
              fun hx => ⟨x + -(2 * Real.pi), hx, by ring⟩⟩
          rw [this, MeasureTheory.measure_preimage_add_right]
        rw [← hadd]
        exact measure_mono hshift1
      have hvol2 : volume S₂ ≤ volume (Jaug ∩ Ioc (φ - Real.pi) Real.pi) := measure_mono hshift2
      have hdisj : Disjoint (Jaug ∩ Ioc Real.pi (φ + Real.pi)) (Jaug ∩ Ioc (φ - Real.pi) Real.pi) := by
        rw [Set.disjoint_left]
        rintro t ⟨_, h1, _⟩ ⟨_, _, h2⟩; linarith
      have hunion_sub : (Jaug ∩ Ioc Real.pi (φ + Real.pi)) ∪ (Jaug ∩ Ioc (φ - Real.pi) Real.pi) ⊆ Jaug :=
        union_subset inter_subset_left inter_subset_left
      calc volume S' = volume (S₁ ∪ S₂) := by rw [hS'_eq]
        _ ≤ volume S₁ + volume S₂ := measure_union_le S₁ S₂
        _ ≤ volume (Jaug ∩ Ioc Real.pi (φ + Real.pi)) + volume (Jaug ∩ Ioc (φ - Real.pi) Real.pi) :=
            add_le_add hvol1 hvol2
        _ = volume ((Jaug ∩ Ioc Real.pi (φ + Real.pi)) ∪ (Jaug ∩ Ioc (φ - Real.pi) Real.pi)) :=
            (measure_union hdisj (hJaug_meas.inter measurableSet_Ioc)).symm
        _ ≤ volume Jaug := measure_mono hunion_sub
    · push Not at hφ0
      let S₁ := S' ∩ Ioc (-Real.pi) (φ + Real.pi)
      let S₂ := S' ∩ Ioc (φ + Real.pi) Real.pi
      have hS'_eq : S' = S₁ ∪ S₂ := by
        ext θ
        simp only [S₁, S₂, mem_union, mem_inter_iff, mem_Ioc]
        constructor
        · intro h
          rcases le_or_gt θ (φ + Real.pi) with hle | hgt
          · exact Or.inl ⟨h, h.2.1, hle⟩
          · exact Or.inr ⟨h, hgt, h.2.2⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hshift1 : S₁ ⊆ Jaug ∩ Ioc (-Real.pi) (φ + Real.pi) := by
        rintro θ ⟨⟨hθS, _⟩, hθlo, hθhi⟩
        have hmem : θ ∈ Ioc (φ - Real.pi) (φ + Real.pi) := ⟨by linarith, hθhi⟩
        exact ⟨hmem_J _ hmem hθS.2, hθlo, hθhi⟩
      have hshift2 : (fun t => t + -(2 * Real.pi)) '' S₂ ⊆ Jaug ∩ Ioc (φ - Real.pi) (-Real.pi) := by
        rintro _ ⟨θ, ⟨⟨hθS, _⟩, hθlo, hθhi⟩, rfl⟩
        have hmem : θ + -(2 * Real.pi) ∈ Ioc (φ - Real.pi) (φ + Real.pi) := ⟨by linarith, by linarith⟩
        have hKmem : γ (θ + -(2 * Real.pi)) ∈ C ∩ unitSphere H := by
          have : γ (θ + -(2 * Real.pi) + 2 * Real.pi) = γ (θ + -(2 * Real.pi)) := hγ_period _
          rw [← this, neg_add_cancel_right]
          exact hθS.2
        exact ⟨hmem_J _ hmem hKmem, by linarith, by linarith⟩
      have hvol1 : volume S₁ ≤ volume (Jaug ∩ Ioc (-Real.pi) (φ + Real.pi)) := measure_mono hshift1
      have hvol2 : volume S₂ ≤ volume (Jaug ∩ Ioc (φ - Real.pi) (-Real.pi)) := by
        have hadd : volume ((fun t => t + -(2 * Real.pi)) '' S₂) = volume S₂ := by
          have : (fun t => t + -(2 * Real.pi)) '' S₂ = (fun t => t + 2 * Real.pi) ⁻¹' S₂ := by
            ext x; simp only [mem_image, mem_preimage]
            exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← hyx, neg_add_cancel_right],
              fun hx => ⟨x + 2 * Real.pi, hx, by ring⟩⟩
          rw [this, MeasureTheory.measure_preimage_add_right]
        rw [← hadd]
        exact measure_mono hshift2
      have hdisj : Disjoint (Jaug ∩ Ioc (-Real.pi) (φ + Real.pi)) (Jaug ∩ Ioc (φ - Real.pi) (-Real.pi)) := by
        rw [Set.disjoint_left]
        rintro t ⟨_, h1, _⟩ ⟨_, _, h2⟩; linarith
      have hunion_sub : (Jaug ∩ Ioc (-Real.pi) (φ + Real.pi)) ∪ (Jaug ∩ Ioc (φ - Real.pi) (-Real.pi)) ⊆ Jaug :=
        union_subset inter_subset_left inter_subset_left
      calc volume S' = volume (S₁ ∪ S₂) := by rw [hS'_eq]
        _ ≤ volume S₁ + volume S₂ := measure_union_le S₁ S₂
        _ ≤ volume (Jaug ∩ Ioc (-Real.pi) (φ + Real.pi)) + volume (Jaug ∩ Ioc (φ - Real.pi) (-Real.pi)) :=
            add_le_add hvol1 hvol2
        _ = volume ((Jaug ∩ Ioc (-Real.pi) (φ + Real.pi)) ∪ (Jaug ∩ Ioc (φ - Real.pi) (-Real.pi))) :=
            (measure_union hdisj (hJaug_meas.inter measurableSet_Ioc)).symm
        _ ≤ volume Jaug := measure_mono hunion_sub
  calc volume S' ≤ volume Jaug := hS'_le_Jaug
    _ = volume J := hJ_aug
    _ ≤ ENNReal.ofReal (2 * sphericalInradius (C ∩ unitSphere H)) := hJ_vol

/-- On `S^1` (`dim H = 2`), any finite cover of `B(o, a)` (`0 < a ≤ π`) by closed spherically
    convex sets satisfies `a ≤ ∑ i, r(K_i)`. -/
private lemma circle_large_cap_bound
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hdim : Module.rank ℝ H = 2)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi)
    {o : H} (ho : o ∈ unitSphere H)
    {m : ℕ} (K : Fin m → Set H)
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    a ≤ ∑ i, sphericalInradius (K i) := by
  obtain ⟨o', ho', horth'⟩ := exists_unit_orth_of_rank_ge_two (by rw [hdim]) ho
  have horth : ⟪o, o'⟫_ℝ = 0 := by rwa [real_inner_comm]
  let γ : ℝ → H := fun θ => Real.cos θ • o + Real.sin θ • o'
  have hγ_cap : ∀ θ ∈ Icc (-a) a, γ θ ∈ sphericalCap o a := by
    intro θ hθ
    refine ⟨cos_smul_add_sin_smul_mem_unitSphere ho ho' horth' θ, ?_⟩
    have hinner : ⟪γ θ, o⟫_ℝ = Real.cos θ := by
      simp [γ, inner_add_left, inner_smul_left, mem_unitSphere_iff.mp ho, horth']
    rw [hinner]
    have habs : |θ| ≤ a := abs_le.mpr hθ
    have hcos_abs : Real.cos θ = Real.cos |θ| := by
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.cos_neg]
    rw [hcos_abs]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, habs.trans ha⟩ ⟨ha0.le, ha⟩ habs
  have hsub : Icc (-a) a ⊆ ⋃ i, {θ ∈ Icc (-a) a | γ θ ∈ K i} := by
    intro θ hθ
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hγ_cap θ hθ))
    exact mem_iUnion.mpr ⟨i, hθ, hi⟩
  have hvol : ENNReal.ofReal (2 * a) ≤ ∑ i, ENNReal.ofReal (2 * sphericalInradius (K i)) := by
    calc ENNReal.ofReal (2 * a) = volume (Icc (-a) a) := by
          rw [Real.volume_Icc]; congr 1; ring
      _ ≤ volume (⋃ i, {θ ∈ Icc (-a) a | γ θ ∈ K i}) := measure_mono hsub
      _ ≤ ∑ i, volume {θ ∈ Icc (-a) a | γ θ ∈ K i} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i, ENNReal.ofReal (2 * sphericalInradius (K i)) :=
          Finset.sum_le_sum fun i _ => circle_arc_measure_le_two_inradius hdim ho ho' horth (hK i) ha0 ha
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by norm_num) (sphericalInradius_nonneg (K i))),
    ← Finset.mul_sum] at hvol
  have hle := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sphericalInradius_nonneg (K i)))).mp hvol
  linarith

end S1LargeCap

section MainHilbertTheorems

/-- Theorem 1.3(a) (Dimension-free lower bound on any real Hilbert sphere, `0 < a ≤ π/2`).
    Completely self-contained: zero external hypotheses. -/
theorem theorem_1_3a_hilbert_dim_free_proved
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℝ H)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : H} (ho : o ∈ unitSphere H)
    {m : ℕ} (K : Fin m → Set H)
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    dimFreeBound a ≤ ∑ i, contactWeight (sphericalInradius (K i ∩ sphericalCap o a)) ∧
    ∑ i, contactWeight (sphericalInradius (K i ∩ sphericalCap o a)) ≤
      ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  let K' : Fin m → Set H := fun i => K i ∩ sphericalCap o a
  have hK'conv : ∀ i, IsClosedSphericallyConvex (K' i) :=
    fun i => isClosedSphericallyConvex_clip ho ha0 ha (hK i)
  have hcov' : sphericalCap o a ⊆ ⋃ i, K' i :=
    (clipped_unclipped_equiv_proved ho ha0 ha K hK hcov).2.1
  have hr_nn : ∀ i, 0 ≤ sphericalInradius (K' i) := fun i => sphericalInradius_nonneg (K' i)
  have hr_half : ∀ i, sphericalInradius (K' i) ≤ Real.pi / 2 :=
    fun i => sphericalInradius_le_pi_div_two_of_convex hdim (hK'conv i)
  refine ⟨?_, Finset.sum_le_sum fun i _ => contactWeight_le_self (hr_nn i) (hr_half i)⟩
  -- For every ε > 0, apply finite-section transfer (k = 2) + Proposition 4.2, then let ε → 0⁺
  let g : ℝ → ℝ := fun ε => ∑ i, contactWeight (Real.arcsin (min 1 (Real.sin (sphericalInradius (K' i)) + ε)))
  have hg_ge : ∀ ε : ℝ, 0 < ε → dimFreeBound a ≤ g ε := by
    intro ε hε
    obtain ⟨d, hd, oF, hoF, KF, hKF_conv, hKF_cov, hKF_sub, hKF_rad⟩ :=
      hilbert_finite_section_cover (k := 2) le_rfl hdim ho K' hK'conv hcov' hε
    have hprop := proposition_4_2_finite_dim_free_proved (by omega) ha0 ha hoF KF hKF_conv hKF_cov
    refine le_trans hprop.1 (Finset.sum_le_sum fun i _ => ?_)
    have hclip_eq : KF i ∩ sphericalCap oF a = KF i :=
      inter_eq_left.mpr (hKF_sub i inter_subset_right)
    rw [hclip_eq]
    have hdim_d : (2 : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
      rank_euclideanSpace_ge_two (by omega)
    have hrF_nn : 0 ≤ sphericalInradius (KF i) := sphericalInradius_nonneg (KF i)
    have hrF_half : sphericalInradius (KF i) ≤ Real.pi / 2 :=
      sphericalInradius_le_pi_div_two_of_convex hdim_d (hKF_conv i)
    have hle_arcsin : sphericalInradius (KF i) ≤
        Real.arcsin (min 1 (Real.sin (sphericalInradius (K' i)) + ε)) := by
      have heq : sphericalInradius (KF i) = Real.arcsin (Real.sin (sphericalInradius (KF i))) :=
        (Real.arcsin_sin (by linarith [Real.pi_pos]) hrF_half).symm
      rw [heq]
      exact Real.arcsin_le_arcsin (hKF_rad i)
    have hmin_nn : 0 ≤ min 1 (Real.sin (sphericalInradius (K' i)) + ε) := by
      refine le_min zero_le_one ?_
      have := Real.sin_nonneg_of_mem_Icc ⟨hr_nn i, by linarith [hr_half i, Real.pi_pos]⟩
      linarith
    exact contactWeight_monoOn ⟨hrF_nn, hrF_half⟩
      ⟨Real.arcsin_nonneg.mpr hmin_nn, Real.arcsin_le_pi_div_two _⟩ hle_arcsin
  -- Continuity of g at 0⁺
  have hg_tendsto : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, contactWeight (sphericalInradius (K' i)))) := by
    refine tendsto_finset_sum Finset.univ fun i _ => ?_
    have hval0 : Real.arcsin (min 1 (Real.sin (sphericalInradius (K' i)) + 0)) = sphericalInradius (K' i) := by
      rw [add_zero, min_eq_right (Real.sin_le_one _)]
      exact Real.arcsin_sin (by linarith [hr_nn i, Real.pi_pos]) (hr_half i)
    have hinner_cont : Continuous (fun ε : ℝ =>
        Real.arcsin (min 1 (Real.sin (sphericalInradius (K' i)) + ε))) :=
      Real.continuous_arcsin.comp (continuous_const.min (continuous_const.add continuous_id))
    have hinner_tend : Tendsto (fun ε : ℝ =>
        Real.arcsin (min 1 (Real.sin (sphericalInradius (K' i)) + ε)))
        (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 (Real.pi / 2)] (sphericalInradius (K' i))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have ht : Tendsto (fun ε : ℝ =>
            Real.arcsin (min 1 (Real.sin (sphericalInradius (K' i)) + ε)))
            (𝓝[>] (0 : ℝ)) (𝓝 (Real.arcsin (min 1 (Real.sin (sphericalInradius (K' i)) + 0)))) :=
          (hinner_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        rwa [hval0] at ht
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hεpos : 0 < ε := hε
        have hsin_nn : 0 ≤ Real.sin (sphericalInradius (K' i)) :=
          Real.sin_nonneg_of_mem_Icc ⟨hr_nn i, by linarith [hr_half i, Real.pi_pos]⟩
        exact ⟨Real.arcsin_nonneg.mpr (le_min zero_le_one (by linarith)),
          Real.arcsin_le_pi_div_two _⟩
    exact (contactWeight_continuousOn (sphericalInradius (K' i)) ⟨hr_nn i, hr_half i⟩).tendsto.comp hinner_tend
  exact ge_of_tendsto hg_tendsto (eventually_nhdsWithin_of_forall fun ε hε => hg_ge ε hε)

/-- Theorem 1.3(b) (Hilbert-sphere extension of Bezdek--Schneider, `π/2 ≤ a ≤ π`). -/
theorem theorem_1_3b_hilbert_large_cap_proved
    (hBS : BezdekSchneiderVolumeInradius)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℝ H)
    {a : ℝ} (ha0 : Real.pi / 2 ≤ a) (ha : a ≤ Real.pi)
    {o : H} (ho : o ∈ unitSphere H)
    {m : ℕ} (K : Fin m → Set H)
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    a ≤ ∑ i, sphericalInradius (K i) ∧
    (a = Real.pi / 2 →
      Real.pi / 2 ≤ ∑ i, sphericalInradius (K i ∩ sphericalCap o (Real.pi / 2))) := by
  have hmain : ∀ (K₀ : Fin m → Set H), (∀ i, IsClosedSphericallyConvex (K₀ i)) →
      sphericalCap o a ⊆ ⋃ i, K₀ i → a ≤ ∑ i, sphericalInradius (K₀ i) := by
    intro K₀ hK₀ hcov₀
    by_cases hrank2 : Module.rank ℝ H = 2
    · exact circle_large_cap_bound hrank2 (by linarith [Real.pi_pos]) ha ho K₀ hK₀ hcov₀
    · have hdim3 : (3 : Cardinal) ≤ Module.rank ℝ H := by
        have h23 : (2 : Cardinal) + 1 = (3 : Cardinal) := by norm_num
        rw [← h23]
        exact Cardinal.add_one_le_of_lt (lt_of_le_of_ne hdim (Ne.symm hrank2))
      have hr_nn : ∀ i, 0 ≤ sphericalInradius (K₀ i) := fun i => sphericalInradius_nonneg (K₀ i)
      have hr_half : ∀ i, sphericalInradius (K₀ i) ≤ Real.pi / 2 :=
        fun i => sphericalInradius_le_pi_div_two_of_convex hdim (hK₀ i)
      let g : ℝ → ℝ := fun ε => ∑ i, Real.arcsin (min 1 (Real.sin (sphericalInradius (K₀ i)) + ε))
      have hg_ge : ∀ ε : ℝ, 0 < ε → a ≤ g ε := by
        intro ε hε
        obtain ⟨d, hd, oF, hoF, KF, hKF_conv, hKF_cov, _, hKF_rad⟩ :=
          hilbert_finite_section_cover (k := 3) (by omega) hdim3 ho K₀ hK₀ hcov₀ hε
        have hbs := bezdek_schneider_large_cap_of_vol_inradius_proved hBS (by omega) ha0 ha hoF KF
          hKF_conv hKF_cov
        refine le_trans hbs (Finset.sum_le_sum fun i _ => ?_)
        have hdim_d : (2 : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
          rank_euclideanSpace_ge_two (by omega)
        have hrF_half : sphericalInradius (KF i) ≤ Real.pi / 2 :=
          sphericalInradius_le_pi_div_two_of_convex hdim_d (hKF_conv i)
        have heq : sphericalInradius (KF i) = Real.arcsin (Real.sin (sphericalInradius (KF i))) :=
          (Real.arcsin_sin (by linarith [sphericalInradius_nonneg (KF i), Real.pi_pos]) hrF_half).symm
        rw [heq]
        exact Real.arcsin_le_arcsin (hKF_rad i)
      have hg_tendsto : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, sphericalInradius (K₀ i))) := by
        refine tendsto_finset_sum Finset.univ fun i _ => ?_
        have hval0 : Real.arcsin (min 1 (Real.sin (sphericalInradius (K₀ i)) + 0)) = sphericalInradius (K₀ i) := by
          rw [add_zero, min_eq_right (Real.sin_le_one _)]
          exact Real.arcsin_sin (by linarith [hr_nn i, Real.pi_pos]) (hr_half i)
        have hcont : Continuous (fun ε : ℝ =>
            Real.arcsin (min 1 (Real.sin (sphericalInradius (K₀ i)) + ε))) :=
          Real.continuous_arcsin.comp (continuous_const.min (continuous_const.add continuous_id))
        have ht : Tendsto (fun ε : ℝ =>
            Real.arcsin (min 1 (Real.sin (sphericalInradius (K₀ i)) + ε)))
            (𝓝[>] (0 : ℝ)) (𝓝 (Real.arcsin (min 1 (Real.sin (sphericalInradius (K₀ i)) + 0)))) :=
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        rwa [hval0] at ht
      exact ge_of_tendsto hg_tendsto (eventually_nhdsWithin_of_forall fun ε hε => hg_ge ε hε)
  refine ⟨hmain K hK hcov, fun ha_eq => ?_⟩
  subst ha_eq
  have hclip := clipped_unclipped_equiv_proved ho (by positivity) le_rfl K hK hcov
  exact hmain (fun i => K i ∩ sphericalCap o (Real.pi / 2)) hclip.1 hclip.2.1

end MainHilbertTheorems

end BezdekCap

