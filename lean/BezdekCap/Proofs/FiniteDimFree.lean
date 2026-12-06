/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.KKT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

namespace BezdekCap

open Set BigOperators Filter
open scoped InnerProductSpace Topology

section FiniteDimHelpers

/-- Open spherical cap `{x ∈ S^d | cos a < ⟪x, o⟫}`. -/
def openSphericalCap {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) | Real.cos a < ⟪x, o⟫_ℝ}

/-- For `0 < a ≤ π/2`, every point of `B(o, a)` lies in the closure of the open cap. -/
lemma sphericalCap_subset_closure_openSphericalCap {d : ℕ}
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2) :
    sphericalCap o a ⊆ closure (openSphericalCap o a) := by
  intro x hx
  have hcos_lt_one : Real.cos a < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha0.le, by linarith [Real.pi_pos]⟩ ha0
  have hcos_nonneg : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩
  by_cases hxo : x = o
  · apply subset_closure
    refine ⟨hx.1, ?_⟩
    rw [hxo, real_inner_self_of_unitSphere ho]
    exact hcos_lt_one
  · have hxo_lt : ⟪x, o⟫_ℝ < 1 := by
      have hle := inner_le_one_of_unitSphere hx.1 ho
      refine lt_of_le_of_ne hle ?_
      intro heq
      apply hxo
      have hsq : ‖x - o‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_of_unitSphere hx.1, real_inner_self_of_unitSphere ho,
          real_inner_comm x o, heq]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - o)]))
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / 5)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y : EuclideanSpace ℝ (Fin (d + 1)) := (1 - t) • x + t • o
    have hy_sq : ‖y‖ ^ 2 = 1 - 2 * t * (1 - t) * (1 - ⟪x, o⟫_ℝ) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [y, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_of_unitSphere hx.1, real_inner_self_of_unitSphere ho,
        real_inner_comm x o]
      ring
    have hy_sq_pos : 0 < ‖y‖ ^ 2 := by
      have h1 : 0 ≤ ⟪x, o⟫_ℝ := le_trans hcos_nonneg hx.2
      have h2 : ‖y‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * ⟪x, o⟫_ℝ := by linarith
      nlinarith [sq_pos_of_pos ht_pos]
    have hy_pos : 0 < ‖y‖ := by nlinarith [norm_nonneg y]
    have hy_lt1 : ‖y‖ < 1 := by
      have hprod : 0 < 2 * t * (1 - t) * (1 - ⟪x, o⟫_ℝ) :=
        mul_pos (mul_pos (mul_pos two_pos ht_pos) (sub_pos.mpr ht_lt1)) (sub_pos.mpr hxo_lt)
      have hlt : ‖y‖ ^ 2 < 1 := by linarith [hy_sq]
      nlinarith [norm_nonneg y]
    let z : EuclideanSpace ℝ (Fin (d + 1)) := ‖y‖⁻¹ • y
    refine ⟨z, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ (ne_of_gt hy_pos)]
      · rw [inner_smul_left]
        simp only [conj_trivial]
        have hyo : ⟪y, o⟫_ℝ = (1 - t) * ⟪x, o⟫_ℝ + t := by
          simp [y, inner_add_left, inner_smul_left, mem_unitSphere_iff.mp ho]
        rw [hyo]
        have hnum : Real.cos a < (1 - t) * ⟪x, o⟫_ℝ + t := by nlinarith [hx.2]
        have h1 : Real.cos a * ‖y‖ ≤ Real.cos a := by nlinarith
        rw [inv_mul_eq_div, lt_div_iff₀ hy_pos]
        linarith
    · rw [dist_eq_norm]
      have hxy : ‖x - y‖ ≤ 2 * t := by
        have hsub : x - y = t • (x - o) := by dsimp [y]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have hxo_norm : ‖x - o‖ ≤ 2 := by
          calc ‖x - o‖ ≤ ‖x‖ + ‖o‖ := norm_sub_le x o
            _ = 2 := by rw [mem_unitSphere_iff.mp hx.1, mem_unitSphere_iff.mp ho]; norm_num
        nlinarith
      have hyz : ‖y - z‖ = 1 - ‖y‖ := by
        have hsub : y - z = (1 - ‖y‖⁻¹) • y := by dsimp [z]; module
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have h1 : 1 - ‖y‖⁻¹ ≤ 0 := by
          have : 1 ≤ ‖y‖⁻¹ := (one_le_inv₀ hy_pos).mpr hy_lt1.le
          linarith
        rw [abs_of_nonpos h1]
        have : -(1 - ‖y‖⁻¹) * ‖y‖ = 1 - ‖y‖ := by field_simp [ne_of_gt hy_pos]; ring
        exact this
      have h1my : 1 - ‖y‖ ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        rw [mem_unitSphere_iff.mp hx.1] at this
        exact this
      calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by abel_nf
        _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
        _ ≤ 2 * t + 2 * t := by linarith
        _ = 4 * t := by ring
        _ < ε := by have : t ≤ ε / 5 := min_le_right _ _; linarith

/-- Every nonempty closed set `K ⊆ S^d` with `r(K) > 0` attains its maximal inball. -/
lemma exists_maximal_inball {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hKclosed : IsClosed K) (hrpos : 0 < sphericalInradius K)
    (hrle : sphericalInradius K ≤ Real.pi / 2) :
    ∃ q ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      sphericalCap q (sphericalInradius K) ⊆ K := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let r := sphericalInradius K
  have hstep : ∀ n : ℕ, ∃ q ∈ unitSphere E,
      sphericalCap q (r - r / ((n : ℝ) + 2)) ⊆ K := by
    intro n
    have hlt : r - r / ((n : ℝ) + 2) < r := by
      have : 0 < r / ((n : ℝ) + 2) := div_pos hrpos (by positivity)
      linarith
    have hne : {s : ℝ | 0 ≤ s ∧ s ≤ Real.pi ∧ ∃ q ∈ unitSphere E, sphericalCap q s ⊆ K}.Nonempty := by
      by_contra hemp
      rw [sphericalInradius, Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hrpos
      exact lt_irrefl 0 hrpos
    obtain ⟨s, ⟨hs0, hspi, q, hq, hqsub⟩, hsgt⟩ := exists_lt_of_lt_csSup hne hlt
    have hrn_nonneg : 0 ≤ r - r / ((n : ℝ) + 2) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have h2 : r / ((n : ℝ) + 2) ≤ r := div_le_self hrpos.le h1
      linarith
    exact ⟨q, hq, (sphericalCap_mono hrn_nonneg hsgt.le hspi).trans hqsub⟩
  choose qn hqn hqnsub using hstep
  obtain ⟨q, hq, φ, hφmono, hφtend⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hqn
  refine ⟨q, hq, ?_⟩
  have hopen_sub : openSphericalCap q r ⊆ K := by
    intro x hx
    have hlim_inner : Tendsto (fun n => ⟪x, qn (φ n)⟫_ℝ) atTop (𝓝 ⟪x, q⟫_ℝ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hφtend
    have hlim_rad : Tendsto (fun n => Real.cos (r - r / ((φ n : ℝ) + 2))) atTop (𝓝 (Real.cos r)) := by
      have hdiv : Tendsto (fun n : ℕ => r / ((φ n : ℝ) + 2)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun n : ℕ => ((φ n : ℝ) + 2)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hφmono.tendsto_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hnat
      have hsub : Tendsto (fun n : ℕ => r - r / ((φ n : ℝ) + 2)) atTop (𝓝 (r - 0)) :=
        tendsto_const_nhds.sub hdiv
      rw [sub_zero] at hsub
      exact Real.continuous_cos.continuousAt.tendsto.comp hsub
    have hlt_ev : ∀ᶠ n in atTop, Real.cos (r - r / ((φ n : ℝ) + 2)) < ⟪x, qn (φ n)⟫_ℝ :=
      (Tendsto.eventually_lt hlim_rad hlim_inner hx.2)
    obtain ⟨n, hn⟩ := hlt_ev.exists
    exact hqnsub (φ n) ⟨hx.1, hn.le⟩
  exact (sphericalCap_subset_closure_openSphericalCap hq hrpos hrle).trans
    (closure_minimal hopen_sub hKclosed)

/-- A closed set `K ⊆ S^d` with `sphericalInradius K = 0` contains no nonempty open subset
    of `S^d` (in the ambient topology restricted to `unitSphere`). -/
lemma not_open_cap_subset_of_inradius_zero {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hr0 : sphericalInradius K = 0)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {ε : ℝ} (hε : 0 < ε) :
    ¬ (∀ y ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))), ‖y - x‖ < ε → y ∈ K) := by
  intro hall
  let r : ℝ := min (Real.pi / 4) (ε / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by linarith)
  have hsub : sphericalCap x r ⊆ K := by
    intro y hy
    apply hall y hy.1
    have hcos_ge : 1 - r ^ 2 / 2 ≤ Real.cos r := by
      have h1 : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
        have hcos2 := Real.cos_two_mul' (r / 2)
        have h2 : 2 * (r / 2) = r := by ring
        rw [h2] at hcos2
        have htrig := Real.sin_sq_add_cos_sq (r / 2)
        linarith
      have hsin : Real.sin (r / 2) ≤ r / 2 := Real.sin_le (by linarith)
      have hsin0 : 0 ≤ Real.sin (r / 2) :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith, by have : r ≤ Real.pi / 4 := min_le_left _ _; linarith⟩
      nlinarith
    have hsq : ‖y - x‖ ^ 2 ≤ r ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_of_unitSphere hy.1, real_inner_self_of_unitSphere hx, real_inner_comm y x]
      have := hy.2
      nlinarith
    have hnorm_le : ‖y - x‖ ≤ r := by nlinarith [norm_nonneg (y - x)]
    have hr_lt : r < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact lt_of_le_of_lt hnorm_le hr_lt
  have hle := le_sphericalInradius hr_pos.le (by have : r ≤ Real.pi / 4 := min_le_left _ _; linarith) hx hsub
  linarith

/-- Discarding zero-inradius closed pieces from a finite cover of `B(o, a)` preserves coverage. -/
lemma cover_positive_inradius_pieces {d : ℕ}
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hKclosed : ∀ i, IsClosed (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    sphericalCap o a ⊆ ⋃ i ∈ Finset.univ.filter (fun i => 0 < sphericalInradius (K i)), K i := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let Spos : Finset (Fin m) := Finset.univ.filter fun i => 0 < sphericalInradius (K i)
  let Szero : Finset (Fin m) := Finset.univ.filter fun i => ¬ 0 < sphericalInradius (K i)
  have hopen_sub : openSphericalCap o a ⊆ ⋃ i ∈ Spos, K i := by
    by_contra hnot
    obtain ⟨x₀, hx₀_open, hx₀_not⟩ := Set.not_subset.mp hnot
    -- Construct a nonempty open ball in S^d disjoint from ⋃_{i ∈ Spos} K i and inside openCap
    have hclosed_pos : IsClosed (⋃ i ∈ Spos, K i) :=
      isClosed_biUnion_finset fun i _ => hKclosed i
    have hU_open : IsOpen ({x : E | Real.cos a < ⟪x, o⟫_ℝ} ∩ (⋃ i ∈ Spos, K i)ᶜ) :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter hclosed_pos.isOpen_compl
    have hx₀_U : x₀ ∈ {x : E | Real.cos a < ⟪x, o⟫_ℝ} ∩ (⋃ i ∈ Spos, K i)ᶜ :=
      ⟨hx₀_open.2, hx₀_not⟩
    -- Inductively shrink open neighborhood U ∩ S^d avoiding each i ∈ Szero
    have hstep : ∀ T : Finset (Fin m), (∀ i ∈ T, sphericalInradius (K i) = 0) →
        ∀ U : Set E, IsOpen U → (U ∩ unitSphere E).Nonempty →
          ∃ x ∈ U ∩ unitSphere E, x ∉ ⋃ i ∈ T, K i := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ U _ ⟨x, hx⟩
        exact ⟨x, hx, by simp⟩
      | @insert j T' hj ih =>
        intro hT U hUo hUne
        have hTj : sphericalInradius (K j) = 0 := hT j (Finset.mem_insert_self j T')
        have hT' : ∀ i ∈ T', sphericalInradius (K i) = 0 := fun i hi =>
          hT i (Finset.mem_insert_of_mem hi)
        obtain ⟨x, hxU, hxS⟩ := hUne
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
        have hnot_sub := not_open_cap_subset_of_inradius_zero hTj hxS hε
        push Not at hnot_sub
        obtain ⟨y, hyS, hy_dist, hy_notKj⟩ := hnot_sub
        have hyU : y ∈ U := hball (by rwa [Metric.mem_ball, dist_eq_norm])
        have hU'o : IsOpen (U ∩ (K j)ᶜ) := hUo.inter (hKclosed j).isOpen_compl
        obtain ⟨z, ⟨⟨hzU, hz_notKj⟩, hzS⟩, hz_notT'⟩ :=
          ih hT' (U ∩ (K j)ᶜ) hU'o ⟨y, ⟨hyU, hy_notKj⟩, hyS⟩
        refine ⟨z, ⟨hzU, hzS⟩, ?_⟩
        simp only [mem_iUnion, not_exists] at hz_notT' ⊢
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hz_notKj
        · exact hz_notT' i hi'
    have hSzero_eq : ∀ i ∈ Szero, sphericalInradius (K i) = 0 := by
      intro i hi
      have hnotpos := (Finset.mem_filter.mp hi).2
      have hnn := sphericalInradius_nonneg (K i)
      linarith
    obtain ⟨z, ⟨⟨hz_cap, hz_notpos⟩, hzS⟩, hz_notzero⟩ :=
      hstep Szero hSzero_eq _ hU_open ⟨x₀, hx₀_U, hx₀_open.1⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨hzS, hz_cap.le⟩)
    by_cases hpos : 0 < sphericalInradius (K i)
    · exact hz_notpos (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩) hi)
    · exact hz_notzero (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩) hi)
  have hclosed_pos : IsClosed (⋃ i ∈ Spos, K i) :=
    isClosed_biUnion_finset fun i _ => hKclosed i
  exact (sphericalCap_subset_closure_openSphericalCap ho ha0 ha).trans
    (closure_minimal hopen_sub hclosed_pos)

/-- Equation (4.2) of the paper: cap-margin inequality for any unit tangent `u ⊥ q`
    at `q ∈ B(o, a)`. -/
lemma prop_4_2_cap_margin {d : ℕ}
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o q u : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (hq : q ∈ sphericalCap o a)
    (hu : u ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (huq : ⟪u, q⟫_ℝ = 0) :
    Real.cot a * ‖u - ⟪u, o⟫_ℝ • o‖ - ⟪o, u⟫_ℝ ≤
      Real.cos (a - Real.arccos ⟪q, o⟫_ℝ) / Real.sin a := by
  let θ := Real.arccos ⟪q, o⟫_ℝ
  have hqo_le : ⟪q, o⟫_ℝ ≤ 1 := inner_le_one_of_unitSphere hq.1 ho
  have hqo_ge : -1 ≤ ⟪q, o⟫_ℝ := neg_one_le_inner_of_unitSphere hq.1 ho
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hcosθ : Real.cos θ = ⟪q, o⟫_ℝ := Real.cos_arccos hqo_ge hqo_le
  have hsinθ : Real.sin θ = Real.sqrt (1 - ⟪q, o⟫_ℝ ^ 2) := Real.sin_arccos _
  have hθ_le_a : θ ≤ a := by
    by_contra hgt
    push Not at hgt
    have := Real.strictAntiOn_cos ⟨ha0.le, by linarith [Real.pi_pos]⟩
      ⟨hθ0, Real.arccos_le_pi _⟩ hgt
    linarith [hq.2]
  -- |⟪u, o⟫| ≤ sin θ by Cauchy-Schwarz on o - ⟪q, o⟫ • q
  have huo_abs : |⟪u, o⟫_ℝ| ≤ Real.sin θ := by
    have heq : ⟪u, o⟫_ℝ = ⟪u, o - ⟪o, q⟫_ℝ • q⟫_ℝ := by
      simp [inner_sub_right, inner_smul_right, huq]
    rw [heq]
    have hcs := abs_real_inner_le_norm u (o - ⟪o, q⟫_ℝ • q)
    rw [mem_unitSphere_iff.mp hu, one_mul] at hcs
    have hnorm : ‖o - ⟪o, q⟫_ℝ • q‖ = Real.sin θ := by
      rw [hsinθ, ← Real.sqrt_sq (norm_nonneg _), norm_sub_proj_sq ho hq.1, real_inner_comm o q]
    rwa [hnorm] at hcs
  let φ := Real.arccos ⟪u, o⟫_ℝ
  have huo_le1 : ⟪u, o⟫_ℝ ≤ 1 := inner_le_one_of_unitSphere hu ho
  have huo_ge1 : -1 ≤ ⟪u, o⟫_ℝ := neg_one_le_inner_of_unitSphere hu ho
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
  have hφpi : φ ≤ Real.pi := Real.arccos_le_pi _
  have hcosφ : Real.cos φ = ⟪u, o⟫_ℝ := Real.cos_arccos huo_ge1 huo_le1
  have hsinφ : Real.sin φ = ‖u - ⟪u, o⟫_ℝ • o‖ := by
    rw [Real.sin_arccos, ← Real.sqrt_sq (norm_nonneg _), norm_sub_proj_sq hu ho]
  -- Show φ ≤ π/2 + θ and π/2 - θ ≤ φ
  have hφ_le : φ ≤ Real.pi / 2 + θ := by
    by_contra hgt
    push Not at hgt
    have h1 := Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩ ⟨hφ0, hφpi⟩ hgt
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub, hcosφ] at h1
    have := (abs_le.mp huo_abs).1
    linarith
  have hφ_ge : Real.pi / 2 - θ ≤ φ := by
    by_contra hlt
    push Not at hlt
    have h1 := Real.strictAntiOn_cos ⟨hφ0, hφpi⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ hlt
    rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add, hcosφ] at h1
    have := (abs_le.mp huo_abs).2
    linarith
  have hsin_a_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  rw [Real.cot_eq_cos_div_sin, ← hsinφ, real_inner_comm u o, ← hcosφ]
  have hlhs : Real.cos a / Real.sin a * Real.sin φ - Real.cos φ =
      Real.sin (φ - a) / Real.sin a := by
    rw [Real.sin_sub]
    field_simp [ne_of_gt hsin_a_pos]
  rw [hlhs]
  refine div_le_div_of_nonneg_right ?_ hsin_a_pos.le
  have hcos_eq : Real.cos (a - θ) = Real.sin (Real.pi / 2 + θ - a) := by
    have : Real.pi / 2 + θ - a = Real.pi / 2 - (a - θ) := by ring
    rw [this, Real.sin_pi_div_two_sub]
  rw [hcos_eq]
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- The `2 × 2` linear system `(I - P) v = b` for Proposition 4.2, solved explicitly via
    Cramer's rule when `((2 + cot(a/2))/2) * ∑ h_i < 1`. -/
lemma solve_two_by_two_system
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {n : ℕ} (hn : 1 ≤ n)
    (h A B : Fin n → ℝ)
    (hh_pos : ∀ i, 0 < h i)
    (hA_nn : ∀ i, 0 ≤ A i) (hB_nn : ∀ i, 0 ≤ B i)
    (hAB_sq : ∀ i, A i ^ 2 + B i ^ 2 ≤ 1 + Real.cos a)
    (hsum_lt : ∑ i, h i < dimFreeBound a) :
    ∃ (T c₀ : ℝ) (t : Fin n → ℝ),
      0 < T ∧ 0 ≤ c₀ ∧
      (∀ i, 0 < t i) ∧
      (∑ i, t i = T) ∧
      (∑ i, t i * B i = Real.sin a * c₀) ∧
      (∀ i, t i = 1 + h i * (T + c₀ * A i)) := by
  have hσ_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  let σ := Real.sin a
  let sσ := Real.sqrt σ
  have hsσ_pos : 0 < sσ := Real.sqrt_pos.mpr hσ_pos
  have hsσ_sq : sσ ^ 2 = σ := Real.sq_sqrt hσ_pos.le
  -- Check (1 + cos a) / (2 * sin a) = cot(a/2) / 2
  have hhalf_trig : (1 + Real.cos a) / (2 * σ) = Real.cot (a / 2) / 2 := by
    have hsin_half_pos : 0 < Real.sin (a / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hcos_half_pos : 0 < Real.cos (a / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h1 : Real.cos a = 2 * Real.cos (a / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (a / 2)
      have h2 : 2 * (a / 2) = a := by ring
      rwa [h2] at this
    have h2 : σ = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
      dsimp [σ]
      have := Real.sin_two_mul (a / 2)
      have h3 : 2 * (a / 2) = a := by ring
      rwa [h3] at this
    rw [h1, h2, Real.cot_eq_cos_div_sin]
    field_simp [ne_of_gt hsin_half_pos, ne_of_gt hcos_half_pos]
    ring
  have hcot_pos : 0 < Real.cot (a / 2) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  let κ : ℝ := (2 + Real.cot (a / 2)) / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hρ_lt1 : κ * ∑ i, h i < 1 := by
    have hden_pos : 0 < 2 + Real.cot (a / 2) := by linarith
    have hlt := hsum_lt
    rw [dimFreeBound, lt_div_iff₀ hden_pos] at hlt
    dsimp [κ]; linarith
  -- Entries of P
  let p11 : ℝ := ∑ i, h i
  let p12 : ℝ := ∑ i, h i * (A i / sσ)
  let p21 : ℝ := ∑ i, h i * (B i / sσ)
  let p22 : ℝ := ∑ i, h i * (A i * B i / σ)
  have hp11_nn : 0 ≤ p11 := Finset.sum_nonneg fun i _ => (hh_pos i).le
  have hp12_nn : 0 ≤ p12 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hh_pos i).le (div_nonneg (hA_nn i) hsσ_pos.le)
  have hp21_nn : 0 ≤ p21 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hh_pos i).le (div_nonneg (hB_nn i) hsσ_pos.le)
  have hp22_nn : 0 ≤ p22 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hh_pos i).le (div_nonneg (mul_nonneg (hA_nn i) (hB_nn i)) hσ_pos.le)
  -- Operator norm bound: for all (x, y), (p11 x + p12 y)^2 + (p21 x + p22 y)^2 ≤ (κ ∑ h)^2 (x^2 + y^2)
  have hrank1 : ∀ i, Real.sqrt ((1 + B i ^ 2 / σ) * (1 + A i ^ 2 / σ)) ≤ κ := by
    intro i
    have h1 : 0 ≤ 1 + B i ^ 2 / σ := by positivity
    have h2 : 0 ≤ 1 + A i ^ 2 / σ := by positivity
    have hamgm : Real.sqrt ((1 + B i ^ 2 / σ) * (1 + A i ^ 2 / σ)) ≤
        ((1 + B i ^ 2 / σ) + (1 + A i ^ 2 / σ)) / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg ((1 + B i ^ 2 / σ) - (1 + A i ^ 2 / σ))]
    have hbound : ((1 + B i ^ 2 / σ) + (1 + A i ^ 2 / σ)) / 2 ≤ κ := by
      have hdiv : (A i ^ 2 + B i ^ 2) / (2 * σ) ≤ (1 + Real.cos a) / (2 * σ) :=
        div_le_div_of_nonneg_right (hAB_sq i) (by linarith)
      have heq : ((1 + B i ^ 2 / σ) + (1 + A i ^ 2 / σ)) / 2 =
          1 + (A i ^ 2 + B i ^ 2) / (2 * σ) := by field_simp [ne_of_gt hσ_pos]; ring
      rw [heq]
      dsimp [κ]
      linarith [hhalf_trig]
    exact le_trans hamgm hbound
  have hop : ∀ x y : ℝ,
      Real.sqrt ((p11 * x + p12 * y) ^ 2 + (p21 * x + p22 * y) ^ 2) ≤
        (κ * ∑ i, h i) * Real.sqrt (x ^ 2 + y ^ 2) := by
    intro x y
    -- P(x, y) = ∑_i h_i * (x + A_i/sσ * y) * (1, B_i/sσ)
    let c : Fin n → ℝ := fun i => h i * (x + (A i / sσ) * y)
    have hpx : p11 * x + p12 * y = ∑ i, c i := by
      dsimp [p11, p12, c]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    have hpy : p21 * x + p22 * y = ∑ i, c i * (B i / sσ) := by
      dsimp [p21, p22, c]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiv : A i * B i / σ = (A i / sσ) * (B i / sσ) := by
        rw [div_mul_div_comm, ← sq, hsσ_sq]
      rw [hdiv]; ring
    -- Triangle inequality in ℝ² via EuclideanSpace ℝ (Fin 2)
    let vec : Fin n → EuclideanSpace ℝ (Fin 2) := fun i =>
      WithLp.toLp 2 ![c i, c i * (B i / sσ)]
    have hsum_norm : ‖∑ i, vec i‖ =
        Real.sqrt ((p11 * x + p12 * y) ^ 2 + (p21 * x + p22 * y) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      rw [Fin.sum_univ_two]
      have h0 : (∑ i, vec i) 0 = ∑ i, c i := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
      have h1 : (∑ i, vec i) 1 = ∑ i, c i * (B i / sσ) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
      rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hpx, hpy]
    rw [← hsum_norm]
    calc ‖∑ i, vec i‖ ≤ ∑ i, ‖vec i‖ := norm_sum_le _ _
      _ ≤ ∑ i, (κ * h i) * Real.sqrt (x ^ 2 + y ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hvi : ‖vec i‖ = |c i| * Real.sqrt (1 + B i ^ 2 / σ) := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              Real.norm_eq_abs, sq_abs]
            have h1 : c i ^ 2 + (c i * (B i / sσ)) ^ 2 = c i ^ 2 * (1 + B i ^ 2 / σ) := by
              have h2 : (c i * (B i / sσ)) ^ 2 = c i ^ 2 * (B i ^ 2 / σ) := by
                rw [mul_pow, div_pow, hsσ_sq]
              rw [h2]; ring
            rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
          rw [hvi]
          have hci : |c i| ≤ h i * Real.sqrt (1 + A i ^ 2 / σ) * Real.sqrt (x ^ 2 + y ^ 2) := by
            dsimp [c]
            rw [abs_mul, abs_of_pos (hh_pos i), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (hh_pos i).le
            rw [← Real.sqrt_mul (by positivity)]
            have hsq : (x + A i / sσ * y) ^ 2 ≤ (1 + A i ^ 2 / σ) * (x ^ 2 + y ^ 2) := by
              have hdiff : (1 + A i ^ 2 / σ) * (x ^ 2 + y ^ 2) - (x + A i / sσ * y) ^ 2 =
                  (A i / sσ * x - y) ^ 2 := by
                have hdiv : (A i / sσ) ^ 2 = A i ^ 2 / σ := by rw [div_pow, hsσ_sq]
                nlinarith
              nlinarith [sq_nonneg (A i / sσ * x - y)]
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt hsq
          have hprod : Real.sqrt (1 + A i ^ 2 / σ) * Real.sqrt (1 + B i ^ 2 / σ) ≤ κ := by
            rw [← Real.sqrt_mul (by positivity), mul_comm]
            exact hrank1 i
          calc |c i| * Real.sqrt (1 + B i ^ 2 / σ)
              ≤ (h i * Real.sqrt (1 + A i ^ 2 / σ) * Real.sqrt (x ^ 2 + y ^ 2)) *
                  Real.sqrt (1 + B i ^ 2 / σ) :=
                mul_le_mul_of_nonneg_right hci (Real.sqrt_nonneg _)
            _ = h i * (Real.sqrt (1 + A i ^ 2 / σ) * Real.sqrt (1 + B i ^ 2 / σ)) *
                  Real.sqrt (x ^ 2 + y ^ 2) := by ring
            _ ≤ h i * κ * Real.sqrt (x ^ 2 + y ^ 2) := by
                have := mul_le_mul_of_nonneg_left hprod (hh_pos i).le
                exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
            _ = (κ * h i) * Real.sqrt (x ^ 2 + y ^ 2) := by ring
      _ = (κ * ∑ i, h i) * Real.sqrt (x ^ 2 + y ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  -- Deduce p11 < 1, p22 < 1, and det(I - P) > 0
  have hp11_lt1 : p11 < 1 := by
    have h1 := hop 1 0
    have hsq1 : Real.sqrt ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsq1, mul_one, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero] at h1
    have h2 : p11 ≤ Real.sqrt (p11 ^ 2 + p21 ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hp11_nn]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := p11 ^ 2) (sq_nonneg p21))
    linarith
  have hp22_lt1 : p22 < 1 := by
    have h1 := hop 0 1
    have hsq1 : Real.sqrt ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsq1, mul_one, mul_zero, mul_one, zero_add, mul_zero, mul_one, zero_add] at h1
    have h2 : p22 ≤ Real.sqrt (p12 ^ 2 + p22 ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hp22_nn]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (a := p22 ^ 2) (sq_nonneg p12))
    linarith
  let det : ℝ := (1 - p11) * (1 - p22) - p12 * p21
  have hdet_pos : 0 < det := by
    by_contra hle
    push Not at hle
    let x := 1 - p22
    let y := p21
    have hx_pos : 0 < x := by dsimp [x]; linarith
    have hy_nn : 0 ≤ y := hp21_nn
    have hnorm_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith)
    have h1 : x ≤ p11 * x + p12 * y := by dsimp [x, y, det] at hle ⊢; linarith
    have h2 : y = p21 * x + p22 * y := by dsimp [x, y]; ring
    have hge : Real.sqrt (x ^ 2 + y ^ 2) ≤
        Real.sqrt ((p11 * x + p12 * y) ^ 2 + (p21 * x + p22 * y) ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [← h2]
      nlinarith
    have hlt := hop x y
    nlinarith
  -- Explicit Cramer solution v = (v1, v2) to (I - P) v = (b1, b2) (abstracted from let-bindings)
  have hex_v : ∃ v1 v2 : ℝ, 0 < v1 ∧ 0 ≤ v2 ∧
      (n : ℝ) + p11 * v1 + p12 * v2 = v1 ∧
      (∑ i, B i / sσ) + p21 * v1 + p22 * v2 = v2 := by
    have hb1_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hb2_nn : 0 ≤ ∑ i, B i / sσ :=
      Finset.sum_nonneg fun i _ => div_nonneg (hB_nn i) hsσ_pos.le
    set b1 : ℝ := (n : ℝ)
    set b2 : ℝ := ∑ i, B i / sσ
    set v1 : ℝ := ((1 - p22) * b1 + p12 * b2) / det
    set v2 : ℝ := (p21 * b1 + (1 - p11) * b2) / det
    refine ⟨v1, v2, div_pos (by nlinarith) hdet_pos, div_nonneg (by nlinarith) hdet_pos.le, ?_, ?_⟩
    · dsimp only [v1, v2]
      field_simp [ne_of_gt hdet_pos]
      dsimp only [det]; ring
    · dsimp only [v1, v2]
      field_simp [ne_of_gt hdet_pos]
      dsimp only [det]; ring
  rcases hex_v with ⟨v1, v2, hv1_pos, hv2_nn, heq1, heq2⟩
  refine ⟨v1, v2 / sσ, fun i => 1 + h i * (v1 + (v2 / sσ) * A i),
    hv1_pos, div_nonneg hv2_nn hsσ_pos.le, ?_, ?_, ?_, fun _ => rfl⟩
  · intro i
    have : 0 ≤ h i * (v1 + (v2 / sσ) * A i) :=
      mul_nonneg (hh_pos i).le (add_nonneg hv1_pos.le (mul_nonneg (div_nonneg hv2_nn hsσ_pos.le) (hA_nn i)))
    linarith
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hsum_eq : ∑ i : Fin n, h i * (v1 + (v2 / sσ) * A i) = p11 * v1 + p12 * v2 := by
      dsimp only [p11, p12]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith [heq1, hsum_eq]
  · have hsum_B : ∑ i : Fin n, (1 + h i * (v1 + (v2 / sσ) * A i)) * (B i / sσ) = v2 := by
      have h1 : ∀ i, (1 + h i * (v1 + (v2 / sσ) * A i)) * (B i / sσ) =
          B i / sσ + h i * (B i / sσ) * v1 + h i * (A i * B i / σ) * v2 := by
        intro i
        have hdiv : A i * B i / σ = (A i / sσ) * (B i / sσ) := by
          rw [div_mul_div_comm, ← sq, hsσ_sq]
        rw [hdiv]; ring
      calc ∑ i : Fin n, (1 + h i * (v1 + (v2 / sσ) * A i)) * (B i / sσ)
          = ∑ i : Fin n, (B i / sσ + h i * (B i / sσ) * v1 + h i * (A i * B i / σ) * v2) :=
            Finset.sum_congr rfl fun i _ => h1 i
        _ = (∑ i : Fin n, B i / sσ) + (∑ i : Fin n, h i * (B i / sσ)) * v1 +
              (∑ i : Fin n, h i * (A i * B i / σ)) * v2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
        _ = v2 := heq2
    have hmul : ∑ i : Fin n, (1 + h i * (v1 + (v2 / sσ) * A i)) * B i =
        sσ * ∑ i : Fin n, (1 + h i * (v1 + (v2 / sσ) * A i)) * (B i / sσ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have haux : ∀ u w : ℝ, u * w = sσ * (u * (w / sσ)) := by
        intro u w
        rw [← mul_assoc, mul_comm sσ u, mul_assoc, mul_div_cancel₀ w (ne_of_gt hsσ_pos)]
      exact haux _ (B i)
    rw [hmul, hsum_B]
    have hsq : sσ * sσ = Real.sin a := by rw [← sq, hsσ_sq]
    rw [← hsq, mul_assoc, mul_div_cancel₀ v2 (ne_of_gt hsσ_pos)]

end FiniteDimHelpers

/-- Proposition 4.2 (Finite-dimensional centered contact bound). -/
theorem proposition_4_2_finite_dim_free_proved
    {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    dimFreeBound a ≤ ∑ i, contactWeight (sphericalInradius (K i ∩ sphericalCap o a)) ∧
    ∑ i, contactWeight (sphericalInradius (K i ∩ sphericalCap o a)) ≤
      ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hdim : (2 : Cardinal) ≤ Module.rank ℝ E := rank_euclideanSpace_ge_two hd
  let K' : Fin m → Set E := fun i => K i ∩ sphericalCap o a
  have hK'conv : ∀ i, IsClosedSphericallyConvex (K' i) :=
    fun i => isClosedSphericallyConvex_clip ho ha0 ha (hK i)
  have hK'closed : ∀ i, IsClosed (K' i) :=
    fun i => isClosedSphericallyConvex_isClosed (hK'conv i)
  have hr_nn : ∀ i, 0 ≤ sphericalInradius (K' i) := fun i => sphericalInradius_nonneg (K' i)
  have hr_half : ∀ i, sphericalInradius (K' i) ≤ Real.pi / 2 :=
    fun i => sphericalInradius_le_pi_div_two_of_convex hdim (hK'conv i)
  -- Second inequality: h(r_i) ≤ r_i
  have h_le_self : ∑ i, contactWeight (sphericalInradius (K' i)) ≤
      ∑ i, sphericalInradius (K' i) :=
    Finset.sum_le_sum fun i _ => contactWeight_le_self (hr_nn i) (hr_half i)
  refine ⟨?_, h_le_self⟩
  -- Handle trivial case where some piece has inradius π/2
  by_cases hex_half : ∃ i, sphericalInradius (K' i) = Real.pi / 2
  · rcases hex_half with ⟨i₀, hi₀⟩
    have hcot_pos : 0 < Real.cot (a / 2) := by
      rw [Real.cot_eq_cos_div_sin]
      exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
    have hB_le1 : dimFreeBound a ≤ 1 := by
      rw [dimFreeBound, div_le_one (by linarith)]
      linarith
    have hsingle : (1 : ℝ) ≤ ∑ i, contactWeight (sphericalInradius (K' i)) := by
      have hterm : contactWeight (sphericalInradius (K' i₀)) = 1 := by
        rw [hi₀]; exact contactWeight_pi_div_two_proved
      rw [← hterm]
      exact Finset.single_le_sum (fun i _ => contactWeight_nonneg (hr_nn i) (hr_half i))
        (Finset.mem_univ i₀)
    exact le_trans hB_le1 hsingle
  push Not at hex_half
  -- Discard zero-inradius pieces
  have hcov' : sphericalCap o a ⊆ ⋃ i, K' i := (clipped_unclipped_equiv_proved ho ha0 ha K hK hcov).2.1
  let Spos : Finset (Fin m) := Finset.univ.filter fun i => 0 < sphericalInradius (K' i)
  have hcov_pos : sphericalCap o a ⊆ ⋃ i ∈ Spos, K' i :=
    cover_positive_inradius_pieces ha0 ha ho K' hK'closed hcov'
  have hSpos_ne : Spos.Nonempty := by
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hcov_pos (mem_sphericalCap_self ho))
    exact ⟨i, hi⟩
  -- Reindex Spos as Fin n
  let n : ℕ := Spos.card
  have hn : 1 ≤ n := Finset.card_pos.mpr hSpos_ne
  let e : Fin n ≃ Spos := (Fintype.equivFinOfCardEq (Fintype.card_coe Spos)).symm
  let L : Fin n → Set E := fun i => K' (e i).1
  let r : Fin n → ℝ := fun i => sphericalInradius (L i)
  have hr_pos : ∀ i, 0 < r i := fun i => (Finset.mem_filter.mp (e i).2).2
  have hr_lt : ∀ i, r i < Real.pi / 2 := fun i =>
    lt_of_le_of_ne (hr_half (e i).1) (hex_half (e i).1)
  have hsum_eq : ∑ i : Fin n, contactWeight (r i) =
      ∑ j : Fin m, contactWeight (sphericalInradius (K' j)) := by
    have h1 : ∑ i : Fin n, contactWeight (r i) =
        ∑ j ∈ Spos, contactWeight (sphericalInradius (K' j)) := by
      rw [← Finset.sum_coe_sort Spos (fun j => contactWeight (sphericalInradius (K' j)))]
      exact Equiv.sum_comp e (fun x : Spos => contactWeight (sphericalInradius (K' x.1)))
    rw [h1]
    refine Finset.sum_subset (Finset.subset_univ Spos) ?_
    intro j _ hj_not
    have hnotpos : ¬ 0 < sphericalInradius (K' j) := fun hp =>
      hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
    have h0 : sphericalInradius (K' j) = 0 := by linarith [hr_nn j]
    rw [h0, contactWeight_zero]
  rw [← hsum_eq]
  -- Proof by contradiction
  by_contra hlt_B
  push Not at hlt_B
  -- Obtain maximal inball and KKT balanced contact family for each i : Fin n
  have hex_kkt : ∀ i : Fin n,
      ∃ (q : E) (s : ℕ) (u : Fin s → E) (lam : Fin s → ℝ),
        q ∈ sphericalCap o a ∧
        (∀ j, u j ∈ unitSphere E ∧ ⟪u j, q⟫_ℝ = 0) ∧
        (∀ j, 0 < lam j) ∧
        (∑ j, lam j = 1) ∧
        (∑ j, lam j • u j = 0) ∧
        (∀ X ∈ L i, ∀ j, ⟪X, u j⟫_ℝ ≤ Real.tan (r i) * ⟪X, q⟫_ℝ) := by
    intro i
    obtain ⟨q, hq, hball⟩ := exists_maximal_inball (hK'closed (e i).1) (hr_pos i) (hr_lt i).le
    have hq_cap : q ∈ sphericalCap o a := (hball (mem_sphericalCap_self hq)).2
    obtain ⟨s, u, lam, hu, hlam_pos, hlam_sum, hbal, hsup⟩ :=
      lemma_4_1_balanced_contact_proved hd ha0 ha ho (hK'conv (e i).1) inter_subset_right
        hq (hr_pos i) (hr_lt i) rfl hball
    exact ⟨q, s, u, lam, hq_cap, hu, hlam_pos, hlam_sum, hbal, hsup⟩
  choose q s u lam hq_cap hu hlam_pos hlam_sum hbal hsup using hex_kkt
  have hs_pos : ∀ i, 0 < s i := by
    intro i
    by_contra h0
    have hse : s i = 0 := by omega
    have hemp : IsEmpty (Fin (s i)) := ⟨fun j => by have := j.2; omega⟩
    have := hlam_sum i
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    norm_num at this
  let k : Fin n → ℝ := fun i => Real.tan (r i)
  let h : Fin n → ℝ := fun i => contactWeight (r i)
  let θ : Fin n → ℝ := fun i => Real.arccos ⟪q i, o⟫_ℝ
  let A : Fin n → ℝ := fun i => Real.cos (θ i)
  let B : Fin n → ℝ := fun i => Real.cos (a - θ i)
  have hh_pos : ∀ i, 0 < h i := by
    intro i
    have hsin : 0 < Real.sin (r i) :=
      Real.sin_pos_of_pos_of_lt_pi (hr_pos i) (by linarith [hr_lt i, Real.pi_pos])
    have hcos : 0 < Real.cos (r i) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hr_pos i], hr_lt i⟩
    exact div_pos hsin (by linarith)
  have hθ_range : ∀ i, 0 ≤ θ i ∧ θ i ≤ a := by
    intro i
    refine ⟨Real.arccos_nonneg _, ?_⟩
    by_contra hgt
    push Not at hgt
    have h1 := Real.strictAntiOn_cos ⟨ha0.le, by linarith [Real.pi_pos]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hgt
    have h2 : Real.cos (θ i) = ⟪q i, o⟫_ℝ :=
      Real.cos_arccos (neg_one_le_inner_of_unitSphere (hq_cap i).1 ho)
        (inner_le_one_of_unitSphere (hq_cap i).1 ho)
    linarith [(hq_cap i).2]
  have hA_eq : ∀ i, A i = ⟪q i, o⟫_ℝ := fun i =>
    Real.cos_arccos (neg_one_le_inner_of_unitSphere (hq_cap i).1 ho)
      (inner_le_one_of_unitSphere (hq_cap i).1 ho)
  have hA_nn : ∀ i, 0 ≤ A i := fun i =>
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ_range i).1], by linarith [(hθ_range i).2]⟩
  have hB_nn : ∀ i, 0 ≤ B i := fun i =>
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ_range i).2], by linarith [(hθ_range i).1]⟩
  have hAB_sq : ∀ i, A i ^ 2 + B i ^ 2 ≤ 1 + Real.cos a := by
    intro i
    have hid : Real.cos (θ i) ^ 2 + Real.cos (a - θ i) ^ 2 =
        1 + Real.cos a * Real.cos (2 * θ i - a) := by
      have h1 : Real.cos (2 * θ i) = 2 * Real.cos (θ i) ^ 2 - 1 := Real.cos_two_mul (θ i)
      have h2 : Real.cos (2 * (a - θ i)) = 2 * Real.cos (a - θ i) ^ 2 - 1 :=
        Real.cos_two_mul (a - θ i)
      have h3 : Real.cos (2 * θ i) + Real.cos (2 * (a - θ i)) =
          2 * Real.cos a * Real.cos (2 * θ i - a) := by
        have h4 : Real.cos (2 * θ i) = Real.cos (a + (2 * θ i - a)) := by congr 1; ring
        have h5 : Real.cos (2 * (a - θ i)) = Real.cos (a - (2 * θ i - a)) := by congr 1; ring
        rw [h4, h5, Real.cos_add a (2 * θ i - a), Real.cos_sub a (2 * θ i - a)]; ring
      linarith
    have hcos_a_nn : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩
    have hcos_le1 : Real.cos (2 * θ i - a) ≤ 1 := Real.cos_le_one _
    dsimp [A, B]
    nlinarith
  -- Solve 2x2 system
  obtain ⟨T, c₀, t, hT_pos, hc₀_nn, ht_pos, hsum_t, hsum_tB, ht_eq⟩ :=
    solve_two_by_two_system ha0 ha hn h A B hh_pos hA_nn hB_nn hAB_sq hlt_B
  -- Maximize ‖c₀ • o + ∑ i, t i • u i (choice i)‖^2 over all finite choices
  let Choice := ∀ i : Fin n, Fin (s i)
  have hChoice_ne : Nonempty Choice := ⟨fun i => ⟨0, hs_pos i⟩⟩
  let obj : Choice → ℝ := fun ch => ‖c₀ • o + ∑ i, t i • u i (ch i)‖ ^ 2
  obtain ⟨ch, _, hch_max⟩ := Finset.exists_max_image Finset.univ obj Finset.univ_nonempty
  let Y : E := c₀ • o + ∑ i, t i • u i (ch i)
  -- Bullet 1: Single-contact optimality: t_i ≤ ⟪Y, u_i(ch i)⟫ and Y ≠ 0
  have h_single_opt : ∀ i : Fin n, t i ≤ ⟪Y, u i (ch i)⟫_ℝ := by
    intro i
    let Ymi : E := Y - t i • u i (ch i)
    have hY_eq : Y = Ymi + t i • u i (ch i) := by dsimp [Ymi]; abel
    have hstep_j : ∀ j : Fin (s i), ⟪Ymi, u i j⟫_ℝ ≤ ⟪Ymi, u i (ch i)⟫_ℝ := by
      intro j
      let ch' : Choice := Function.update ch i j
      have hle := hch_max ch' (Finset.mem_univ ch')
      have hY'_eq : c₀ • o + ∑ i', t i' • u i' (ch' i') = Ymi + t i • u i j := by
        have hsum_upd : ∑ i', t i' • u i' (ch' i') - ∑ i', t i' • u i' (ch i') =
            t i • u i j - t i • u i (ch i) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · simp [ch']
          · intro b _ hbi; simp [ch', hbi]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        dsimp [Ymi, Y]
        rw [add_sub_assoc]
        have := eq_add_of_sub_eq hsum_upd
        rw [this]
        abel
      have hnorm_Y : obj ch = ‖Ymi‖ ^ 2 + t i ^ 2 + 2 * t i * ⟪Ymi, u i (ch i)⟫_ℝ := by
        dsimp [obj]
        change ‖Y‖ ^ 2 = _
        rw [hY_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [conj_trivial, real_inner_self_eq_norm_sq,
          mem_unitSphere_iff.mp (hu i (ch i)).1, one_pow, real_inner_comm (u i (ch i)) Ymi]
        ring
      have hnorm_Y' : obj ch' = ‖Ymi‖ ^ 2 + t i ^ 2 + 2 * t i * ⟪Ymi, u i j⟫_ℝ := by
        dsimp [obj]
        rw [hY'_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [conj_trivial, real_inner_self_eq_norm_sq,
          mem_unitSphere_iff.mp (hu i j).1, one_pow, real_inner_comm (u i j) Ymi]
        ring
      rw [hnorm_Y, hnorm_Y'] at hle
      nlinarith [ht_pos i]
    have hYmi_nn : 0 ≤ ⟪Ymi, u i (ch i)⟫_ℝ := by
      have havg : 0 = ∑ j, lam i j * ⟪Ymi, u i j⟫_ℝ := by
        have h1 : ∑ j, lam i j * ⟪Ymi, u i j⟫_ℝ = ⟪Ymi, ∑ j, lam i j • u i j⟫_ℝ := by
          rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [inner_smul_right]
        rw [h1, hbal i, inner_zero_right]
      have hle_avg : ∑ j, lam i j * ⟪Ymi, u i j⟫_ℝ ≤ ∑ j, lam i j * ⟪Ymi, u i (ch i)⟫_ℝ :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstep_j j) (hlam_pos i j).le
      rw [← Finset.sum_mul, hlam_sum i, one_mul] at hle_avg
      linarith
    rw [hY_eq, inner_add_left, inner_smul_left]
    simp only [conj_trivial, real_inner_self_of_unitSphere (hu i (ch i)).1, mul_one]
    linarith
  have hY_ne : Y ≠ 0 := by
    let i0 : Fin n := ⟨0, by omega⟩
    intro h0
    have := h_single_opt i0
    rw [h0, inner_zero_left] at this
    linarith [ht_pos i0]
  have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY_ne
  -- Bullet 2: Membership of Y / ‖Y‖ in B(o, a)
  let Yhat : E := ‖Y‖⁻¹ • Y
  have hYhat_cap : Yhat ∈ sphericalCap o a := by
    have hYhat_unit : Yhat ∈ unitSphere E := by
      rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hY_pos.le), inv_mul_cancel₀ (ne_of_gt hY_pos)]
    refine ⟨hYhat_unit, ?_⟩
    have hcot_nn : 0 ≤ Real.cot a := by
      rw [Real.cot_eq_cos_div_sin]
      exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩)
        (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])).le
    -- Decompose Y_⊥ = Y - ⟪Y, o⟫ • o = ∑ i, t i • (u_i - ⟪u_i, o⟫ • o)
    have hY_orth : Y - ⟪Y, o⟫_ℝ • o = ∑ i, t i • (u i (ch i) - ⟪u i (ch i), o⟫_ℝ • o) := by
      have hYo : ⟪Y, o⟫_ℝ = c₀ + ∑ i, t i * ⟪u i (ch i), o⟫_ℝ := by
        dsimp [Y]
        rw [inner_add_left, inner_smul_left, sum_inner]
        simp only [conj_trivial, real_inner_self_of_unitSphere ho, mul_one]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left]; simp
      dsimp [Y]
      rw [hYo, add_smul, Finset.sum_smul]
      simp_rw [smul_sub, smul_smul, Finset.sum_sub_distrib]
      abel
    have hnorm_orth_le : ‖Y - ⟪Y, o⟫_ℝ • o‖ ≤ ∑ i, t i * ‖u i (ch i) - ⟪u i (ch i), o⟫_ℝ • o‖ := by
      rw [hY_orth]
      calc ‖∑ i, t i • (u i (ch i) - ⟪u i (ch i), o⟫_ℝ • o)‖
          ≤ ∑ i, ‖t i • (u i (ch i) - ⟪u i (ch i), o⟫_ℝ • o)‖ := norm_sum_le _ _
        _ = ∑ i, t i * ‖u i (ch i) - ⟪u i (ch i), o⟫_ℝ • o‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos i)]
    have hYo_eq : ⟪Y, o⟫_ℝ = c₀ + ∑ i, t i * ⟪o, u i (ch i)⟫_ℝ := by
      dsimp [Y]
      rw [inner_add_left, inner_smul_left, sum_inner]
      simp only [conj_trivial, real_inner_self_of_unitSphere ho, mul_one]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, real_inner_comm]; simp
    have hmargin : Real.cot a * ‖Y - ⟪Y, o⟫_ℝ • o‖ - ⟪Y, o⟫_ℝ ≤ 0 := by
      have h1 : Real.cot a * ‖Y - ⟪Y, o⟫_ℝ • o‖ - ⟪Y, o⟫_ℝ ≤
          ∑ i, t i * (Real.cot a * ‖u i (ch i) - ⟪u i (ch i), o⟫_ℝ • o‖ - ⟪o, u i (ch i)⟫_ℝ) - c₀ := by
        have hmul := mul_le_mul_of_nonneg_left hnorm_orth_le hcot_nn
        rw [Finset.mul_sum] at hmul
        have hsum_split : ∑ i, t i * (Real.cot a * ‖u i (ch i) - ⟪u i (ch i), o⟫_ℝ • o‖ -
            ⟪o, u i (ch i)⟫_ℝ) =
            ∑ i, Real.cot a * (t i * ‖u i (ch i) - ⟪u i (ch i), o⟫_ℝ • o‖) -
            ∑ i, t i * ⟪o, u i (ch i)⟫_ℝ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
        linarith [hmul, hsum_split, hYo_eq]
      have h2 : ∑ i, t i * (Real.cot a * ‖u i (ch i) - ⟪u i (ch i), o⟫_ℝ • o‖ -
          ⟪o, u i (ch i)⟫_ℝ) ≤ ∑ i, t i * (B i / Real.sin a) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ht_pos i).le
        exact prop_4_2_cap_margin ha0 ha ho (hq_cap i) (hu i (ch i)).1 (hu i (ch i)).2
      have h3 : ∑ i, t i * (B i / Real.sin a) = c₀ := by
        have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
        have : ∑ i, t i * (B i / Real.sin a) = (∑ i, t i * B i) / Real.sin a := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [this, hsum_tB]
        field_simp [ne_of_gt hsin_pos]
      linarith
    have hYo_nn : 0 ≤ ⟪Y, o⟫_ℝ := by
      have : 0 ≤ Real.cot a * ‖Y - ⟪Y, o⟫_ℝ • o‖ := mul_nonneg hcot_nn (norm_nonneg _)
      linarith
    have hsin_a_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
    have hcos_a_nn : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩
    have hsq_pyth : ‖Y - ⟪Y, o⟫_ℝ • o‖ ^ 2 + ⟪Y, o⟫_ℝ ^ 2 = ‖Y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, real_inner_self_eq_norm_sq, real_inner_self_of_unitSphere ho,
        real_inner_comm o Y]
      ring
    have hYo_ge_cos : Real.cos a * ‖Y‖ ≤ ⟪Y, o⟫_ℝ := by
      have h1 : Real.cos a * ‖Y - ⟪Y, o⟫_ℝ • o‖ ≤ Real.sin a * ⟪Y, o⟫_ℝ := by
        rw [Real.cot_eq_cos_div_sin] at hmargin
        have : Real.cos a / Real.sin a * ‖Y - ⟪Y, o⟫_ℝ • o‖ ≤ ⟪Y, o⟫_ℝ := by linarith
        rwa [div_mul_eq_mul_div, div_le_iff₀ hsin_a_pos, mul_comm (⟪Y, o⟫_ℝ)] at this
      have hsq1 : (Real.cos a * ‖Y - ⟪Y, o⟫_ℝ • o‖) ^ 2 ≤ (Real.sin a * ⟪Y, o⟫_ℝ) ^ 2 := by
        nlinarith [mul_nonneg hcos_a_nn (norm_nonneg (Y - ⟪Y, o⟫_ℝ • o)),
          mul_nonneg hsin_a_pos.le hYo_nn]
      have htrig := Real.sin_sq_add_cos_sq a
      have hsq2 : (Real.cos a * ‖Y‖) ^ 2 ≤ ⟪Y, o⟫_ℝ ^ 2 := by nlinarith
      nlinarith [mul_nonneg hcos_a_nn hY_pos.le]
    rw [inner_smul_left]
    simp only [conj_trivial]
    rw [inv_mul_eq_div, le_div_iff₀ hY_pos]
    exact hYo_ge_cos
  -- Bullet 3: Exclusion of Yhat from every piece L i
  have h_excl : ∀ i : Fin n, Yhat ∉ L i := by
    intro i hmem
    have hY_qi_le : ⟪Y, q i⟫_ℝ ≤ c₀ * A i + T - t i := by
      have h1 : ⟪Y, q i⟫_ℝ = c₀ * ⟪o, q i⟫_ℝ + ∑ j, t j * ⟪u j (ch j), q i⟫_ℝ := by
        dsimp [Y]
        rw [inner_add_left, inner_smul_left, sum_inner]
        simp only [conj_trivial]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left]; simp
      have h2 : ∑ j, t j * ⟪u j (ch j), q i⟫_ℝ ≤ T - t i := by
        have hsplit : ∑ j, t j * ⟪u j (ch j), q i⟫_ℝ =
            ∑ j ∈ Finset.univ.erase i, t j * ⟪u j (ch j), q i⟫_ℝ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), (hu i (ch i)).2, mul_zero, zero_add]
        rw [hsplit]
        have hle_sum : ∑ j ∈ Finset.univ.erase i, t j * ⟪u j (ch j), q i⟫_ℝ ≤
            ∑ j ∈ Finset.univ.erase i, t j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hle1 := inner_le_one_of_unitSphere (hu j (ch j)).1 (hq_cap i).1
          nlinarith [ht_pos j]
        have hsum_er : ∑ j ∈ Finset.univ.erase i, t j = T - t i := by
          have := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)
          linarith [hsum_t]
        linarith
      rw [h1, real_inner_comm (q i) o, ← hA_eq i]
      linarith
    have hk_pos : 0 < k i := by
      dsimp [k]; rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi (hr_pos i) (by linarith [hr_lt i, Real.pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hr_pos i], hr_lt i⟩)
    have hh_eq_k : h i = k i / (1 + k i) := contactWeight_eq_tan_proved (hr_pos i).le (hr_lt i)
    have hstrict_Y : k i * ⟪Y, q i⟫_ℝ < ⟪Y, u i (ch i)⟫_ℝ := by
      have hopt := h_single_opt i
      by_cases hYq : ⟪Y, q i⟫_ℝ ≤ 0
      · nlinarith [ht_pos i]
      · push Not at hYq
        have hti_gt : k i * (T + c₀ * A i - t i) < t i := by
          have hti_strict : h i * (T + c₀ * A i) < t i := by linarith [ht_eq i]
          rw [hh_eq_k, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)] at hti_strict
          linarith
        nlinarith
    have hsup_i := hsup i Yhat hmem (ch i)
    simp only [Yhat, inner_smul_left, conj_trivial] at hsup_i
    have hmul_pos := mul_lt_mul_of_pos_left hstrict_Y (inv_pos.mpr hY_pos)
    dsimp [k] at hmul_pos
    linarith
  -- Contradict coverage of B(o, a)
  obtain ⟨j, hjS, hY_in_Kj⟩ := mem_iUnion₂.mp (hcov_pos hYhat_cap)
  exact h_excl (e.symm ⟨j, hjS⟩) (by simpa [L] using hY_in_Kj)

end BezdekCap
