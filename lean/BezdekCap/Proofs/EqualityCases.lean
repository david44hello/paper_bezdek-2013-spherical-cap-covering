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

/-- Theorem 1.1 (Equality case: single-body cover `K₁ = B(o, a)`). -/
theorem theorem_1_1_eq_single_cap_proved
    {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    IsClosedSphericallyConvex (sphericalCap o a) ∧
    sphericalInradius (sphericalCap o a) = a := by
  refine ⟨isClosedSphericallyConvex_sphericalCap ho ha0 ha, le_antisymm ?_ ?_⟩
  · have hdim : (2 : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
      rank_euclideanSpace_ge_two hd
    refine csSup_le ?_ ?_
    · exact ⟨a, le_of_lt ha0, by linarith [Real.pi_pos], o, ho, Subset.rfl⟩
    · rintro r ⟨hr0, hrpi, q, hq, hsub⟩
      exact (cos_sub_le_inner_of_sphericalCap_subset_cap hdim hq ho hr0 hrpi ha0 ha hsub).1
  · exact le_sphericalInradius (le_of_lt ha0) (by linarith [Real.pi_pos]) ho Subset.rfl

/-- Theorem 1.1 (Equality case at `a = π/2`: lunes sharing a common `(d-2)`-sphere
    in `∂B(o, π/2)`). -/
theorem theorem_1_1_eq_lunes_proved
    {d : ℕ} (hd : 2 ≤ d)
    {o e₁ : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (he₁ : e₁ ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (horth : ⟪o, e₁⟫_ℝ = 0)
    {m : ℕ} (hm : 1 ≤ m) (θ : Fin (m + 1) → ℝ)
    (hθ0 : θ ⟨0, Nat.zero_lt_succ m⟩ = 0)
    (hθm : θ ⟨m, Nat.lt_succ_self m⟩ = Real.pi)
    (hθmono : StrictMono θ) :
    let wL : Fin m → EuclideanSpace ℝ (Fin (d + 1)) := fun i =>
      (-Real.sin (θ i.castSucc)) • e₁ + Real.cos (θ i.castSucc) • o
    let wR : Fin m → EuclideanSpace ℝ (Fin (d + 1)) := fun i =>
      Real.sin (θ i.succ) • e₁ + (-Real.cos (θ i.succ)) • o
    let L : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))) := fun i =>
      sphericalLune (wL i) (wR i)
    (∀ i, IsClosedSphericallyConvex (L i)) ∧
    (∀ i, L i ⊆ sphericalCap o (Real.pi / 2)) ∧
    (sphericalCap o (Real.pi / 2) ⊆ ⋃ i, L i) ∧
    (∑ i, sphericalInradius (L i) = Real.pi / 2) := by
  intro wL wR L
  have hdim : (2 : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    rank_euclideanSpace_ge_two (by omega)
  have hθ_ge0 : ∀ k : Fin (m + 1), 0 ≤ θ k := by
    intro k
    rw [← hθ0]
    exact hθmono.monotone (Fin.zero_le k)
  have hθ_le_pi : ∀ k : Fin (m + 1), θ k ≤ Real.pi := by
    intro k
    rw [← hθm]
    exact hθmono.monotone (Fin.le_last k)
  have hθ_lt : ∀ i : Fin m, θ i.castSucc < θ i.succ := fun i =>
    hθmono Fin.castSucc_lt_succ
  have horth' : ⟪e₁, o⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hwL_unit : ∀ i, wL i ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
    intro i
    dsimp only [wL]
    have h1 : (-Real.sin (θ i.castSucc)) • e₁ + Real.cos (θ i.castSucc) • o =
        Real.cos (θ i.castSucc) • o - Real.sin (θ i.castSucc) • e₁ := by
      simp [sub_eq_add_neg]; abel
    rw [h1]
    exact cos_smul_sub_sin_smul_mem_unitSphere ho he₁ horth' (θ i.castSucc)
  have hwR_unit : ∀ i, wR i ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := by
    intro i
    dsimp only [wR]
    have h1 : Real.sin (θ i.succ) • e₁ + (-Real.cos (θ i.succ)) • o =
        -(Real.cos (θ i.succ) • o - Real.sin (θ i.succ) • e₁) := by
      simp [sub_eq_add_neg]
    rw [h1]
    have hmem := cos_smul_sub_sin_smul_mem_unitSphere ho he₁ horth' (θ i.succ)
    rw [mem_unitSphere_iff, norm_neg]
    exact mem_unitSphere_iff.mp hmem
  have hL_conv : ∀ i, IsClosedSphericallyConvex (L i) := fun i =>
    isClosedSphericallyConvex_inter
      (isClosedSphericallyConvex_closedHemisphere (hwL_unit i))
      (isClosedSphericallyConvex_closedHemisphere (hwR_unit i))
  have hL_sub : ∀ i, L i ⊆ sphericalCap o (Real.pi / 2) := by
    intro i X hX
    rw [sphericalCap_eq_closedHemisphere]
    refine ⟨hX.1.1, ?_⟩
    have hXL : 0 ≤ ⟪X, wL i⟫_ℝ := hX.1.2
    have hXR : 0 ≤ ⟪X, wR i⟫_ℝ := hX.2.2
    have hα0 : 0 ≤ θ i.castSucc := hθ_ge0 i.castSucc
    have hαpi : θ i.castSucc ≤ Real.pi := hθ_le_pi i.castSucc
    have hβ0 : 0 ≤ θ i.succ := hθ_ge0 i.succ
    have hβpi : θ i.succ ≤ Real.pi := hθ_le_pi i.succ
    have hδ0 : 0 < θ i.succ - θ i.castSucc := sub_pos.mpr (hθ_lt i)
    have hδpi : θ i.succ - θ i.castSucc ≤ Real.pi := by linarith
    by_cases hδ_eq : θ i.succ - θ i.castSucc = Real.pi
    · have hα_eq : θ i.castSucc = 0 := by linarith
      have hwL_o : wL i = o := by simp [wL, hα_eq]
      rwa [hwL_o] at hXL
    · have hsinδ : 0 < Real.sin (θ i.succ - θ i.castSucc) :=
        Real.sin_pos_of_pos_of_lt_pi hδ0 (lt_of_le_of_ne hδpi hδ_eq)
      have hsinα : 0 ≤ Real.sin (θ i.castSucc) := Real.sin_nonneg_of_mem_Icc ⟨hα0, hαpi⟩
      have hsinβ : 0 ≤ Real.sin (θ i.succ) := Real.sin_nonneg_of_mem_Icc ⟨hβ0, hβpi⟩
      have hcomb : Real.sin (θ i.succ) • wL i + Real.sin (θ i.castSucc) • wR i =
          Real.sin (θ i.succ - θ i.castSucc) • o := by
        rw [Real.sin_sub]
        simp only [wL, wR, smul_add, smul_smul]
        rw [add_add_add_comm, ← add_smul, ← add_smul]
        have h1 : Real.sin (θ i.succ) * -Real.sin (θ i.castSucc) +
            Real.sin (θ i.castSucc) * Real.sin (θ i.succ) = 0 := by ring
        have h2 : Real.sin (θ i.succ) * Real.cos (θ i.castSucc) +
            Real.sin (θ i.castSucc) * -Real.cos (θ i.succ) =
            Real.sin (θ i.succ) * Real.cos (θ i.castSucc) -
            Real.cos (θ i.succ) * Real.sin (θ i.castSucc) := by ring
        rw [h1, h2, zero_smul, zero_add]
      have hinner : 0 ≤ Real.sin (θ i.succ - θ i.castSucc) * ⟪X, o⟫_ℝ := by
        calc 0 ≤ Real.sin (θ i.succ) * ⟪X, wL i⟫_ℝ + Real.sin (θ i.castSucc) * ⟪X, wR i⟫_ℝ :=
              add_nonneg (mul_nonneg hsinβ hXL) (mul_nonneg hsinα hXR)
          _ = ⟪X, Real.sin (θ i.succ) • wL i + Real.sin (θ i.castSucc) • wR i⟫_ℝ := by
              rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right]
          _ = ⟪X, Real.sin (θ i.succ - θ i.castSucc) • o⟫_ℝ := by rw [hcomb]
          _ = Real.sin (θ i.succ - θ i.castSucc) * ⟪X, o⟫_ℝ := by rw [inner_smul_right]
      exact nonneg_of_mul_nonneg_right hinner hsinδ
  have hcov : sphericalCap o (Real.pi / 2) ⊆ ⋃ i, L i := by
    intro X hX
    rw [sphericalCap_eq_closedHemisphere] at hX
    have hXo : 0 ≤ ⟪X, o⟫_ℝ := hX.2
    let x1 : ℝ := ⟪X, e₁⟫_ℝ
    let x2 : ℝ := ⟪X, o⟫_ℝ
    let ρ : ℝ := Real.sqrt (x1 ^ 2 + x2 ^ 2)
    by_cases hρ : ρ = 0
    · have hx12 : x1 ^ 2 + x2 ^ 2 = 0 := by
        have := congrArg (fun t => t ^ 2) hρ
        rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      have hx1 : x1 = 0 := by nlinarith
      have hx2 : x2 = 0 := by nlinarith
      let i0 : Fin m := ⟨0, by omega⟩
      refine mem_iUnion.mpr ⟨i0, ⟨hX.1, ?_⟩, ⟨hX.1, ?_⟩⟩
      · simp [wL, inner_add_right, inner_smul_right, x1, x2, hx1, hx2]
      · simp [wR, inner_add_right, inner_smul_right, x1, x2, hx1, hx2]
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ)
      have hdiv_le : |x1 / ρ| ≤ 1 := by
        rw [abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x2])
      let φ : ℝ := Real.arccos (x1 / ρ)
      have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
      have hφpi : φ ≤ Real.pi := Real.arccos_le_pi _
      have hcosφ : Real.cos φ = x1 / ρ :=
        Real.cos_arccos (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2
      have hsinφ : Real.sin φ = x2 / ρ := by
        rw [Real.sin_arccos]
        have hsq : 1 - (x1 / ρ) ^ 2 = (x2 / ρ) ^ 2 := by
          have hρ2 : ρ ^ 2 = x1 ^ 2 + x2 ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [ne_of_gt hρ_pos]
          linarith
        rw [hsq, Real.sqrt_sq (div_nonneg hXo hρ_pos.le)]
      -- find i : Fin m such that θ i.castSucc ≤ φ ≤ θ i.succ
      have hex_i : ∃ i : Fin m, θ i.castSucc ≤ φ ∧ φ ≤ θ i.succ := by
        have hne_S : (Finset.univ.filter fun k : Fin (m + 1) => θ k ≤ φ).Nonempty :=
          ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hθ0]; exact hφ0⟩⟩
        let k := (Finset.univ.filter fun k : Fin (m + 1) => θ k ≤ φ).max' hne_S
        have hk_le : θ k ≤ φ := (Finset.mem_filter.mp (Finset.max'_mem _ hne_S)).2
        by_cases hklast : k = ⟨m, Nat.lt_succ_self m⟩
        · have hφ_eq : φ = Real.pi := le_antisymm hφpi (by rwa [hklast, hθm] at hk_le)
          refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
          · rw [hφ_eq]; exact hθ_le_pi _
          · have hlast_eq : (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, Nat.lt_succ_self m⟩ := by
              ext; simp; omega
            rw [hlast_eq, hθm, hφ_eq]
        · have hk_lt : k.1 < m := by
            have hk_le_m : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
            have hk_ne : k.1 ≠ m := fun h => hklast (Fin.ext h)
            omega
          let i : Fin m := ⟨k.1, hk_lt⟩
          have hi_cast : i.castSucc = k := Fin.ext rfl
          refine ⟨i, by rwa [hi_cast], ?_⟩
          by_contra hgt
          push Not at hgt
          have hmem : i.succ ∈ Finset.univ.filter (fun k : Fin (m + 1) => θ k ≤ φ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
          have hle_k := Finset.le_max' _ _ hmem
          have : i.succ.1 ≤ k.1 := hle_k
          simp [i] at this
      rcases hex_i with ⟨i, hiL, hiR⟩
      refine mem_iUnion.mpr ⟨i, ⟨hX.1, ?_⟩, ⟨hX.1, ?_⟩⟩
      · have hval : ⟪X, wL i⟫_ℝ = ρ * Real.sin (φ - θ i.castSucc) := by
          rw [Real.sin_sub]
          simp only [wL, inner_add_right, inner_smul_right]
          have hx1_eq : ⟪X, e₁⟫_ℝ = ρ * Real.cos φ := by
            show x1 = ρ * Real.cos φ; rw [hcosφ]; field_simp [ne_of_gt hρ_pos]
          have hx2_eq : ⟪X, o⟫_ℝ = ρ * Real.sin φ := by
            show x2 = ρ * Real.sin φ; rw [hsinφ]; field_simp [ne_of_gt hρ_pos]
          rw [hx1_eq, hx2_eq]; ring
        rw [hval]
        exact mul_nonneg hρ_pos.le
          (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [hθ_ge0 i.castSucc]⟩)
      · have hval : ⟪X, wR i⟫_ℝ = ρ * Real.sin (θ i.succ - φ) := by
          rw [Real.sin_sub]
          simp only [wR, inner_add_right, inner_smul_right]
          have hx1_eq : ⟪X, e₁⟫_ℝ = ρ * Real.cos φ := by
            show x1 = ρ * Real.cos φ; rw [hcosφ]; field_simp [ne_of_gt hρ_pos]
          have hx2_eq : ⟪X, o⟫_ℝ = ρ * Real.sin φ := by
            show x2 = ρ * Real.sin φ; rw [hsinφ]; field_simp [ne_of_gt hρ_pos]
          rw [hx1_eq, hx2_eq]; ring
        rw [hval]
        exact mul_nonneg hρ_pos.le
          (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [hθ_le_pi i.succ]⟩)
  have hrad : ∀ i : Fin m, sphericalInradius (L i) = (θ i.succ - θ i.castSucc) / 2 := by
    intro i
    let α := θ i.castSucc
    let β := θ i.succ
    let δ := (β - α) / 2
    have hδ0 : 0 < δ := by
      have := hθ_lt i; dsimp [δ, α, β]; linarith
    have hδ_le : δ ≤ Real.pi / 2 := by
      have h1 := hθ_ge0 i.castSucc
      have h2 := hθ_le_pi i.succ
      dsimp [δ, α, β]; linarith
    let q : EuclideanSpace ℝ (Fin (d + 1)) :=
      Real.cos ((α + β) / 2) • e₁ + Real.sin ((α + β) / 2) • o
    have hq : q ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) :=
      cos_smul_add_sin_smul_mem_unitSphere he₁ ho horth ((α + β) / 2)
    have hq_wL : ⟪q, wL i⟫_ℝ = Real.sin δ := by
      have hsub : (α + β) / 2 - α = δ := by dsimp [δ]; ring
      rw [← hsub, Real.sin_sub]
      dsimp only [q, wL]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, real_inner_self_of_unitSphere he₁, real_inner_self_of_unitSphere ho,
        horth, horth', α]
      ring
    have hq_wR : ⟪q, wR i⟫_ℝ = Real.sin δ := by
      have hsub : β - (α + β) / 2 = δ := by dsimp [δ]; ring
      rw [← hsub, Real.sin_sub]
      dsimp only [q, wR]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, real_inner_self_of_unitSphere he₁, real_inner_self_of_unitSphere ho,
        horth, horth', β]
      ring
    have hq_sub : sphericalCap q δ ⊆ L i := by
      intro x hx
      refine ⟨?_, ?_⟩
      · exact sphericalCap_subset_closedHemisphere_of_sin_le hq (hwL_unit i) hδ0.le hδ_le hq_wL.ge hx
      · exact sphericalCap_subset_closedHemisphere_of_sin_le hq (hwR_unit i) hδ0.le hδ_le hq_wR.ge hx
    have hδ_le_pi : δ ≤ Real.pi := by linarith [hδ_le, Real.pi_pos]
    refine le_antisymm ?_ (le_sphericalInradius hδ0.le hδ_le_pi hq hq_sub)
    · refine csSup_le ⟨δ, hδ0.le, hδ_le_pi, q, hq, hq_sub⟩ ?_
      rintro r ⟨hr0, hrpi, p, hp, hsub⟩
      have hr_half : r ≤ Real.pi / 2 :=
        le_trans (le_sphericalInradius hr0 hrpi hp hsub)
          (sphericalInradius_le_pi_div_two_of_convex hdim (hL_conv i))
      have hL1 : Real.sin r ≤ ⟪p, wL i⟫_ℝ :=
        sin_le_inner_of_sphericalCap_subset_closedHemisphere hp (hwL_unit i) hr0 hr_half
          (hsub.trans inter_subset_left)
      have hR1 : Real.sin r ≤ ⟪p, wR i⟫_ℝ :=
        sin_le_inner_of_sphericalCap_subset_closedHemisphere hp (hwR_unit i) hr0 hr_half
          (hsub.trans inter_subset_right)
      have hsum_le : 2 * Real.sin r ≤ ‖wL i + wR i‖ := by
        calc 2 * Real.sin r ≤ ⟪p, wL i⟫_ℝ + ⟪p, wR i⟫_ℝ := by linarith
          _ = ⟪p, wL i + wR i⟫_ℝ := (inner_add_right _ _ _).symm
          _ ≤ ‖p‖ * ‖wL i + wR i‖ := real_inner_le_norm _ _
          _ = ‖wL i + wR i‖ := by rw [mem_unitSphere_iff.mp hp, one_mul]
      have hnorm_sum : ‖wL i + wR i‖ = 2 * Real.sin δ := by
        have hsq : ‖wL i + wR i‖ ^ 2 = (2 * Real.sin δ) ^ 2 := by
          rw [norm_add_sq_real, mem_unitSphere_iff.mp (hwL_unit i),
            mem_unitSphere_iff.mp (hwR_unit i)]
          have hLR : ⟪wL i, wR i⟫_ℝ = -Real.cos (2 * δ) := by
            have h2δ : 2 * δ = β - α := by dsimp [δ]; ring
            rw [h2δ, Real.cos_sub]
            dsimp only [wL, wR]
            rw [inner_add_left, inner_add_right, inner_add_right,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
            simp only [conj_trivial, real_inner_self_of_unitSphere he₁,
              real_inner_self_of_unitSphere ho, horth, horth', α, β]
            ring
          rw [hLR, Real.cos_two_mul']
          have := Real.sin_sq_add_cos_sq δ
          linarith
        have hsinδ0 : 0 ≤ Real.sin δ := Real.sin_nonneg_of_mem_Icc ⟨hδ0.le, by linarith⟩
        nlinarith [norm_nonneg (wL i + wR i)]
      have hsin_le : Real.sin r ≤ Real.sin δ := by linarith
      by_contra hgt
      push Not at hgt
      have := Real.strictMonoOn_sin ⟨by linarith, hδ_le⟩ ⟨by linarith, hr_half⟩ hgt
      linarith
  refine ⟨hL_conv, hL_sub, hcov, ?_⟩
  simp_rw [hrad, ← Finset.sum_div]
  have htele : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (f i.succ - f i.castSucc) =
        f ⟨k, Nat.lt_succ_self k⟩ - f ⟨0, Nat.zero_lt_succ k⟩ := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.succ_castSucc]
      rw [ih (fun j => f j.castSucc)]
      have h1 : (Fin.last k).castSucc = ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := rfl
      have h2 : (Fin.last k).succ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
      have h3 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc =
          ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := rfl
      have h4 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc =
          ⟨0, Nat.zero_lt_succ (k + 1)⟩ := rfl
      rw [h1, h2, h3, h4]
      ring
  rw [htele m θ, hθm, hθ0, sub_zero]

end BezdekCap
