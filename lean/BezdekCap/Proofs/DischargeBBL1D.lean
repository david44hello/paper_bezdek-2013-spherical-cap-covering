/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory Filter
open scoped ENNReal Topology Pointwise

/-! ### Part 1: Elementary `p`-power mean and reverse Hölder inequality -/

/-- Weighted `p`-power mean `M_p^λ(a, b) = ((1 - λ) a^p + λ b^p)^(1/p)`. -/
def powerMean (p lam a b : ℝ) : ℝ :=
  ((1 - lam) * a ^ p + lam * b ^ p) ^ (1 / p)

lemma powerMean_pos {p lam a b : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha : 0 < a) (hb : 0 < b) :
    0 < powerMean p lam a b := by
  unfold powerMean
  apply Real.rpow_pos_of_pos
  have h1 : 0 < (1 - lam) * a ^ p := mul_pos (sub_pos.mpr hl1) (Real.rpow_pos_of_pos ha p)
  have h2 : 0 < lam * b ^ p := mul_pos hl0 (Real.rpow_pos_of_pos hb p)
  linarith

lemma powerMean_strictMono {p lam a₁ a₂ b₁ b₂ : ℝ} (hp : p < 0)
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha1 : 0 < a₁) (ha : a₁ < a₂) (hb1 : 0 < b₁) (hb : b₁ < b₂) :
    powerMean p lam a₁ b₁ < powerMean p lam a₂ b₂ := by
  unfold powerMean
  have h1p : 1 / p < 0 := div_neg_of_pos_of_neg one_pos hp
  have ha_pow : a₂ ^ p < a₁ ^ p := Real.rpow_lt_rpow_of_neg ha1 ha hp
  have hb_pow : b₂ ^ p < b₁ ^ p := Real.rpow_lt_rpow_of_neg hb1 hb hp
  have hsum_pos : 0 < (1 - lam) * a₂ ^ p + lam * b₂ ^ p := by
    have h1 := mul_pos (sub_pos.mpr hl1) (Real.rpow_pos_of_pos (lt_trans ha1 ha) p)
    have h2 := mul_pos hl0 (Real.rpow_pos_of_pos (lt_trans hb1 hb) p)
    linarith
  have hsum_lt : (1 - lam) * a₂ ^ p + lam * b₂ ^ p < (1 - lam) * a₁ ^ p + lam * b₁ ^ p := by
    have h1 := mul_lt_mul_of_pos_left ha_pow (sub_pos.mpr hl1)
    have h2 := mul_lt_mul_of_pos_left hb_pow hl0
    linarith
  exact Real.rpow_lt_rpow_of_neg hsum_pos hsum_lt h1p

lemma powerMean_mul_right {p lam a b u : ℝ} (hp : p ≠ 0)
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    powerMean p lam (a * u) (b * u) = powerMean p lam a b * u := by
  unfold powerMean
  rw [Real.mul_rpow ha.le hu.le, Real.mul_rpow hb.le hu.le]
  have hfactor :
      (1 - lam) * (a ^ p * u ^ p) + lam * (b ^ p * u ^ p) =
      ((1 - lam) * a ^ p + lam * b ^ p) * u ^ p := by ring
  rw [hfactor]
  have hsum_pos : 0 < (1 - lam) * a ^ p + lam * b ^ p := by
    have h1 := mul_pos (sub_pos.mpr hl1) (Real.rpow_pos_of_pos ha p)
    have h2 := mul_pos hl0 (Real.rpow_pos_of_pos hb p)
    linarith
  rw [Real.mul_rpow hsum_pos.le (Real.rpow_pos_of_pos hu p).le]
  rw [← Real.rpow_mul hu.le, mul_one_div_cancel hp, Real.rpow_one]

lemma powerMean_neg_one_mul_ge_min {lam A B α β : ℝ}
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) :
    min A B ≤ powerMean (-1) lam α β * ((1 - lam) * (A / α) + lam * (B / β)) := by
  unfold powerMean
  have hdenom : 0 < (1 - lam) * α⁻¹ + lam * β⁻¹ := by
    have h1 := mul_pos (sub_pos.mpr hl1) (inv_pos.mpr hα)
    have h2 := mul_pos hl0 (inv_pos.mpr hβ)
    linarith
  have hpow : ((1 - lam) * α ^ (-1 : ℝ) + lam * β ^ (-1 : ℝ)) ^ (1 / (-1 : ℝ)) =
      ((1 - lam) * α⁻¹ + lam * β⁻¹)⁻¹ := by
    simp [Real.rpow_neg_one]
  rw [hpow]
  have hm1 : min A B ≤ A := min_le_left A B
  have hm2 : min A B ≤ B := min_le_right A B
  have hlin : min A B * ((1 - lam) * α⁻¹ + lam * β⁻¹) ≤
      (1 - lam) * (A / α) + lam * (B / β) := by
    have h1 : (1 - lam) * (min A B * α⁻¹) ≤ (1 - lam) * (A / α) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hl1.le)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hm1 (inv_nonneg.mpr hα.le)
    have h2 : lam * (min A B * β⁻¹) ≤ lam * (B / β) := by
      apply mul_le_mul_of_nonneg_left _ hl0.le
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hm2 (inv_nonneg.mpr hβ.le)
    linarith
  calc min A B
      = ((1 - lam) * α⁻¹ + lam * β⁻¹)⁻¹ * (min A B * ((1 - lam) * α⁻¹ + lam * β⁻¹)) := by
          field_simp [hdenom.ne']
    _ ≤ ((1 - lam) * α⁻¹ + lam * β⁻¹)⁻¹ * ((1 - lam) * (A / α) + lam * (B / β)) :=
          mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hdenom.le)

/-- Reverse Hölder / Minkowski product inequality for `-1 < p < 0` and `q = p / (1 + p)`. -/
lemma powerMean_subcrit_mul_ge {p lam A B α β : ℝ}
    (hp_gt : -1 < p) (hp_lt : p < 0)
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) :
    powerMean (p / (1 + p)) lam A B ≤
      powerMean p lam α β * ((1 - lam) * (A / α) + lam * (B / β)) := by
  set s : ℝ := -p
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have h1ms : 0 < 1 - s := by linarith
  set r : ℝ := s / (1 - s)
  have hr0 : 0 < r := div_pos hs0 h1ms
  have hq : p / (1 + p) = -r := by
    simp only [r, s]
    have : 1 + p ≠ 0 := by linarith
    field_simp [this]
    ring
  set X : ℝ := (1 - lam) * A ^ (-r) + lam * B ^ (-r)
  set Y : ℝ := (1 - lam) * (A / α) + lam * (B / β)
  set Z : ℝ := (1 - lam) * α ^ (-s) + lam * β ^ (-s)
  have hX : 0 < X := by
    have h1 := mul_pos (sub_pos.mpr hl1) (Real.rpow_pos_of_pos hA (-r))
    have h2 := mul_pos hl0 (Real.rpow_pos_of_pos hB (-r))
    linarith
  have hY : 0 < Y := by
    have h1 := mul_pos (sub_pos.mpr hl1) (div_pos hA hα)
    have h2 := mul_pos hl0 (div_pos hB hβ)
    linarith
  have hZ : 0 < Z := by
    have h1 := mul_pos (sub_pos.mpr hl1) (Real.rpow_pos_of_pos hα (-s))
    have h2 := mul_pos hl0 (Real.rpow_pos_of_pos hβ (-s))
    linarith
  have hterm : ∀ u v : ℝ, 0 < u → 0 < v →
      v ^ (-s) / (X ^ (1 - s) * Y ^ s) ≤
        (1 - s) * (u ^ (-r) / X) + s * ((u / v) / Y) := by
    intro u v hu hv
    have h1 : 0 ≤ u ^ (-r) / X := div_nonneg (Real.rpow_pos_of_pos hu (-r)).le hX.le
    have h2 : 0 ≤ (u / v) / Y := div_nonneg (div_pos hu hv).le hY.le
    have hamgm := Real.geom_mean_le_arith_mean2_weighted h1ms.le hs0.le h1 h2 (by ring)
    have heq : (u ^ (-r) / X) ^ (1 - s) * ((u / v) / Y) ^ s =
        v ^ (-s) / (X ^ (1 - s) * Y ^ s) := by
      rw [Real.div_rpow (Real.rpow_pos_of_pos hu (-r)).le hX.le,
          Real.div_rpow (div_pos hu hv).le hY.le,
          Real.div_rpow hu.le hv.le,
          ← Real.rpow_mul hu.le]
      have hmul : -r * (1 - s) = -s := by
        simp only [r]
        field_simp [h1ms.ne']
      rw [hmul]
      have hdiv : u ^ (-s) * (u ^ s / v ^ s) = v ^ (-s) := by
        calc u ^ (-s) * (u ^ s / v ^ s)
            = (u ^ (-s) * u ^ s) / v ^ s := by ring
          _ = 1 / v ^ s := by rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
          _ = v ^ (-s) := by rw [one_div, ← Real.rpow_neg hv.le]
      calc u ^ (-s) / X ^ (1 - s) * (u ^ s / v ^ s / Y ^ s)
          = (u ^ (-s) * (u ^ s / v ^ s)) / (X ^ (1 - s) * Y ^ s) := by ring
        _ = v ^ (-s) / (X ^ (1 - s) * Y ^ s) := by rw [hdiv]
    linarith
  have hsum_le : Z / (X ^ (1 - s) * Y ^ s) ≤ 1 := by
    have hA_term := hterm A α hA hα
    have hB_term := hterm B β hB hβ
    have hcomb :
        (1 - lam) * (α ^ (-s) / (X ^ (1 - s) * Y ^ s)) +
        lam * (β ^ (-s) / (X ^ (1 - s) * Y ^ s)) ≤
        (1 - lam) * ((1 - s) * (A ^ (-r) / X) + s * ((A / α) / Y)) +
        lam * ((1 - s) * (B ^ (-r) / X) + s * ((B / β) / Y)) := by
      have h1 := mul_le_mul_of_nonneg_left hA_term (sub_nonneg.mpr hl1.le)
      have h2 := mul_le_mul_of_nonneg_left hB_term hl0.le
      linarith
    have hlhs :
        (1 - lam) * (α ^ (-s) / (X ^ (1 - s) * Y ^ s)) +
        lam * (β ^ (-s) / (X ^ (1 - s) * Y ^ s)) = Z / (X ^ (1 - s) * Y ^ s) := by
      simp only [Z]; ring
    have hrhs :
        (1 - lam) * ((1 - s) * (A ^ (-r) / X) + s * ((A / α) / Y)) +
        lam * ((1 - s) * (B ^ (-r) / X) + s * ((B / β) / Y)) = 1 := by
      have h1 : (1 - lam) * (A ^ (-r) / X) + lam * (B ^ (-r) / X) = 1 := by
        have : (1 - lam) * (A ^ (-r) / X) + lam * (B ^ (-r) / X) = X / X := by
          simp only [X]; ring
        rw [this, div_self hX.ne']
      have h2 : (1 - lam) * ((A / α) / Y) + lam * ((B / β) / Y) = 1 := by
        have : (1 - lam) * ((A / α) / Y) + lam * ((B / β) / Y) = Y / Y := by
          simp only [Y]; ring
        rw [this, div_self hY.ne']
      calc (1 - lam) * ((1 - s) * (A ^ (-r) / X) + s * ((A / α) / Y)) +
            lam * ((1 - s) * (B ^ (-r) / X) + s * ((B / β) / Y))
          = (1 - s) * ((1 - lam) * (A ^ (-r) / X) + lam * (B ^ (-r) / X)) +
            s * ((1 - lam) * ((A / α) / Y) + lam * ((B / β) / Y)) := by ring
        _ = (1 - s) * 1 + s * 1 := by rw [h1, h2]
        _ = 1 := by ring
    linarith
  have hXY_pos : 0 < X ^ (1 - s) * Y ^ s :=
    mul_pos (Real.rpow_pos_of_pos hX (1 - s)) (Real.rpow_pos_of_pos hY s)
  have hZ_le : Z ≤ X ^ (1 - s) * Y ^ s := (div_le_one hXY_pos).mp hsum_le
  have hZ_rpow : Z ^ (1 / s) ≤ X ^ (1 / r) * Y := by
    have h1 := Real.rpow_le_rpow hZ.le hZ_le (div_nonneg zero_le_one hs0.le)
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hX (1 - s)).le (Real.rpow_pos_of_pos hY s).le,
        ← Real.rpow_mul hX.le, ← Real.rpow_mul hY.le] at h1
    have hexp1 : (1 - s) * (1 / s) = 1 / r := by
      simp only [r]
      field_simp [hs0.ne', h1ms.ne']
    have hexp2 : s * (1 / s) = 1 := mul_one_div_cancel hs0.ne'
    rw [hexp1, hexp2, Real.rpow_one] at h1
    exact h1
  have hLHS : powerMean (p / (1 + p)) lam A B = (X ^ (1 / r))⁻¹ := by
    unfold powerMean
    rw [hq]
    show X ^ (1 / (-r)) = (X ^ (1 / r))⁻¹
    rw [div_neg, Real.rpow_neg hX.le]
  have hRHS : powerMean p lam α β = (Z ^ (1 / s))⁻¹ := by
    unfold powerMean
    have hp_eq : p = -s := by simp [s]
    rw [hp_eq]
    show Z ^ (1 / (-s)) = (Z ^ (1 / s))⁻¹
    rw [div_neg, Real.rpow_neg hZ.le]
  rw [hLHS, hRHS]
  have hXr_pos : 0 < X ^ (1 / r) := Real.rpow_pos_of_pos hX (1 / r)
  have hZs_pos : 0 < Z ^ (1 / s) := Real.rpow_pos_of_pos hZ (1 / s)
  rw [← one_div, inv_mul_eq_div, div_le_div_iff₀ hXr_pos hZs_pos]
  simpa [one_mul, mul_comm] using hZ_rpow

/-! ### Part 2: 1D Brunn--Minkowski inequality -/

private lemma volume_image_add_right (c : ℝ) (s : Set ℝ) :
    volume ((· + c) '' s) = volume s := by
  have heq : (· + c) '' s = (· + (-c)) ⁻¹' s := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨x + (-c), hx, by ring⟩
  rw [heq, measure_preimage_add_right]

private lemma volume_smul_real_pos {r : ℝ} (hr : 0 < r) (s : Set ℝ) :
    volume (r • s) = ENNReal.ofReal r * volume s := by
  simpa [Module.finrank_self] using Measure.addHaar_smul_of_nonneg (volume : Measure ℝ) hr.le s

private lemma brunn_minkowski_1d_compact {K₁ K₂ W : Set ℝ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hne₁ : K₁.Nonempty) (hne₂ : K₂.Nonempty)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hsub : ∀ x ∈ K₁, ∀ y ∈ K₂, (1 - lam) * x + lam * y ∈ W) :
    ENNReal.ofReal (1 - lam) * volume K₁ + ENNReal.ofReal lam * volume K₂ ≤ volume W := by
  set A : Set ℝ := (1 - lam) • K₁
  set B : Set ℝ := lam • K₂
  have hA_comp : IsCompact A := hK₁.smul (1 - lam)
  have hB_comp : IsCompact B := hK₂.smul lam
  have hA_ne : A.Nonempty := hne₁.smul_set
  have hB_ne : B.Nonempty := hne₂.smul_set
  set a : ℝ := sSup A
  set b : ℝ := sInf B
  have ha_mem : a ∈ A := hA_comp.sSup_mem hA_ne
  have hb_mem : b ∈ B := hB_comp.sInf_mem hB_ne
  set A' : Set ℝ := (· + (-a)) '' A
  set B' : Set ℝ := (· + (-b)) '' B
  have hB'_meas : MeasurableSet B' :=
    (hB_comp.image (continuous_id.add continuous_const)).measurableSet
  have hAB_sub : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ W := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hsub x hx y hy
  have hA'_sub : A' ⊆ (· + (-(a + b))) '' W := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x + b, hAB_sub x hx b hb_mem, by ring⟩
  have hB'_sub : B' ⊆ (· + (-(a + b))) '' W := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨a + y, hAB_sub a ha_mem y hy, by ring⟩
  have hinter_sub : A' ∩ B' ⊆ ({0} : Set ℝ) := by
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyz⟩⟩
    have hx_le : x ≤ a := le_csSup hA_comp.bddAbove hx
    have hy_ge : b ≤ y := csInf_le hB_comp.bddBelow hy
    simp only [mem_singleton_iff]
    linarith
  have hinter_zero : volume (A' ∩ B') = 0 :=
    measure_mono_null hinter_sub (measure_singleton (0 : ℝ))
  have hunion_eq : volume (A' ∪ B') = volume A' + volume B' := by
    have h := measure_union_add_inter A' hB'_meas (μ := (volume : Measure ℝ))
    rw [hinter_zero, add_zero] at h
    exact h
  calc ENNReal.ofReal (1 - lam) * volume K₁ + ENNReal.ofReal lam * volume K₂
      = volume A + volume B := by
          rw [volume_smul_real_pos (sub_pos.mpr hl1), volume_smul_real_pos hl0]
    _ = volume A' + volume B' := by
          rw [volume_image_add_right (-a), volume_image_add_right (-b)]
    _ = volume (A' ∪ B') := hunion_eq.symm
    _ ≤ volume ((· + (-(a + b))) '' W) := measure_mono (union_subset hA'_sub hB'_sub)
    _ = volume W := volume_image_add_right (-(a + b)) W

/-- 1D Brunn--Minkowski inequality for arbitrary measurable nonempty sets `U, V ⊆ ℝ`. -/
lemma brunn_minkowski_1d {U V W : Set ℝ}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hneU : U.Nonempty) (hneV : V.Nonempty)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hsub : ∀ x ∈ U, ∀ y ∈ V, (1 - lam) * x + lam * y ∈ W) :
    ENNReal.ofReal (1 - lam) * volume U + ENNReal.ofReal lam * volume V ≤ volume W := by
  obtain ⟨x₀, hx₀⟩ := hneU
  obtain ⟨y₀, hy₀⟩ := hneV
  have hcomp_bound : ∀ K₁ ⊆ U, IsCompact K₁ → ∀ K₂ ⊆ V, IsCompact K₂ →
      ENNReal.ofReal (1 - lam) * volume K₁ + ENNReal.ofReal lam * volume K₂ ≤ volume W := by
    intro K₁ hK₁U hK₁ K₂ hK₂V hK₂
    have h1 := brunn_minkowski_1d_compact
      (hK₁.union isCompact_singleton) (hK₂.union isCompact_singleton)
      ⟨x₀, Or.inr rfl⟩ ⟨y₀, Or.inr rfl⟩ hl0 hl1
      (fun x hx y hy => hsub x (by rcases hx with h | rfl; exact hK₁U h; exact hx₀)
        y (by rcases hy with h | rfl; exact hK₂V h; exact hy₀))
    have hvol1 : volume K₁ ≤ volume (K₁ ∪ {x₀}) := measure_mono subset_union_left
    have hvol2 : volume K₂ ≤ volume (K₂ ∪ {y₀}) := measure_mono subset_union_left
    exact le_trans (add_le_add (mul_le_mul_right hvol1 _) (mul_le_mul_right hvol2 _)) h1
  have hU_eq : volume U = ⨆ (K₁ : {K : Set ℝ // K ⊆ U ∧ IsCompact K}), volume K₁.1 := by
    have hreg : (volume : Measure ℝ).InnerRegularWRT IsCompact MeasurableSet :=
      Measure.InnerRegular.innerRegular
    rw [hreg.measure_eq_iSup hU]
    simp only [iSup_subtype]
    exact iSup_congr fun K => by rw [iSup_and]
  have hV_eq : volume V = ⨆ (K₂ : {K : Set ℝ // K ⊆ V ∧ IsCompact K}), volume K₂.1 := by
    have hreg : (volume : Measure ℝ).InnerRegularWRT IsCompact MeasurableSet :=
      Measure.InnerRegular.innerRegular
    rw [hreg.measure_eq_iSup hV]
    simp only [iSup_subtype]
    exact iSup_congr fun K => by rw [iSup_and]
  have : Nonempty {K : Set ℝ // K ⊆ U ∧ IsCompact K} := ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  have : Nonempty {K : Set ℝ // K ⊆ V ∧ IsCompact K} := ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  rw [hU_eq, hV_eq, ENNReal.mul_iSup, ENNReal.mul_iSup, ENNReal.iSup_add]
  refine iSup_le fun K₁ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun K₂ => ?_
  exact hcomp_bound K₁.1 K₁.2.1 K₁.2.2 K₂.1 K₂.2.1 K₂.2.2

/-! ### Part 3: `ENNReal` layer-cake identity and linear scaling -/

private lemma volume_Ioi_inter_ofReal_lt (y : ℝ≥0∞) :
    volume (Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < y}) = y := by
  by_cases hy : y = ⊤
  · subst hy
    have heq : Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < ⊤} = Ioi (0 : ℝ) := by
      ext t; simp [ENNReal.ofReal_lt_top]
    rw [heq, Real.volume_Ioi]
  · have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy
    have heq : Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < y} = Ioo 0 y.toReal := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo]
      constructor
      · rintro ⟨ht0, hlt⟩
        refine ⟨ht0, ?_⟩
        rw [← hy_eq] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp hlt
      · rintro ⟨ht0, hlt⟩
        refine ⟨ht0, ?_⟩
        rw [← hy_eq]
        exact ENNReal.ofReal_lt_ofReal_iff (lt_trans ht0 hlt) |>.mpr hlt
    rw [heq, Real.volume_Ioo, sub_zero, hy_eq]

/-- Layer-cake identity for any measurable `h : ℝ → ℝ≥0∞`. -/
lemma lintegral_eq_lintegral_meas_lt_ennreal {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ t in Ioi (0 : ℝ), volume {z : ℝ | ENNReal.ofReal t < h z} = ∫⁻ z : ℝ, h z := by
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | ENNReal.ofReal p.1 < h p.2}
  have hS : MeasurableSet S :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hh.comp measurable_snd)
  set F : ℝ × ℝ → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hlhs : ∀ t : ℝ, ∫⁻ z : ℝ, F (t, z) = volume {z : ℝ | ENNReal.ofReal t < h z} := by
    intro t
    have hslice : ∀ z, F (t, z) = ({z : ℝ | ENNReal.ofReal t < h z}).indicator 1 z := fun z => by
      simp [F, S, Set.indicator]
    simp_rw [hslice]
    exact lintegral_indicator_one (measurableSet_lt measurable_const hh)
  have hrhs : ∀ z : ℝ, ∫⁻ t in Ioi (0 : ℝ), F (t, z) = h z := by
    intro z
    have hslice : ∀ t, F (t, z) = ({t : ℝ | ENNReal.ofReal t < h z}).indicator 1 t := fun t => by
      simp [F, S, Set.indicator]
    simp_rw [hslice]
    rw [lintegral_indicator_one (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
    rw [Measure.restrict_apply (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
        inter_comm]
    exact volume_Ioi_inter_ofReal_lt (h z)
  calc ∫⁻ t in Ioi (0 : ℝ), volume {z : ℝ | ENNReal.ofReal t < h z}
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : ℝ, F (t, z) := by simp_rw [hlhs]
    _ = ∫⁻ z : ℝ, ∫⁻ t in Ioi (0 : ℝ), F (t, z) :=
          lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ z : ℝ, h z := by simp_rw [hrhs]

/-- Linear scaling of `lintegral` over `(0, 1)`: `k * ∫_{0}^{1} Φ(k u) du = ∫_{0}^{k} Φ(t) dt`. -/
lemma setLIntegral_comp_mul_left_Ioo {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ)
    {k : ℝ} (hk : 0 < k) :
    ENNReal.ofReal k * ∫⁻ u in Ioo (0 : ℝ) 1, Φ (k * u) = ∫⁻ t in Ioo (0 : ℝ) k, Φ t := by
  have hmap : Measure.map (k * ·) (volume : Measure ℝ) = ENNReal.ofReal k⁻¹ • volume := by
    rw [Real.map_volume_mul_left hk.ne', abs_of_pos (inv_pos.mpr hk)]
  set G : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) k).indicator Φ
  have hG : Measurable G := hΦ.indicator measurableSet_Ioo
  have hlhs := lintegral_map hG (measurable_const_mul k) (μ := (volume : Measure ℝ))
  rw [hmap, lintegral_smul_measure, lintegral_indicator measurableSet_Ioo] at hlhs
  have hcomp : (fun u => G (k * u)) = (Ioo (0 : ℝ) 1).indicator (fun u => Φ (k * u)) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · have hku : k * u ∈ Ioo (0 : ℝ) k :=
        ⟨mul_pos hk hu.1, by nlinarith [hu.2]⟩
      simp [G, hu, hku]
    · have hku : k * u ∉ Ioo (0 : ℝ) k := by
        intro hmem
        apply hu
        exact ⟨pos_of_mul_pos_right hmem.1 hk.le, by nlinarith [hmem.2]⟩
      simp [G, hu, hku]
  rw [hcomp, lintegral_indicator measurableSet_Ioo] at hlhs
  rw [smul_eq_mul] at hlhs
  calc ENNReal.ofReal k * ∫⁻ u in Ioo (0 : ℝ) 1, Φ (k * u)
      = ENNReal.ofReal k * (ENNReal.ofReal k⁻¹ * ∫⁻ t in Ioo (0 : ℝ) k, Φ t) := by rw [← hlhs]
    _ = (ENNReal.ofReal k * ENNReal.ofReal k⁻¹) * ∫⁻ t in Ioo (0 : ℝ) k, Φ t := by rw [mul_assoc]
    _ = 1 * ∫⁻ t in Ioo (0 : ℝ) k, Φ t := by
          rw [← ENNReal.ofReal_mul hk.le, mul_inv_cancel₀ hk.ne', ENNReal.ofReal_one]
    _ = ∫⁻ t in Ioo (0 : ℝ) k, Φ t := one_mul _

/-! ### Part 4: 1D Borell--Brascamp--Lieb inequality (bounded and general) -/

/-- Core bounded 1D BBL inequality: produces the common lower bound
    `M_p^λ(α, β) * ((1 - λ) A / α + λ B / β) ≤ ∫⁻ h` for `p < 0`. -/
private lemma bbl_1d_bounded_core {p lam M : ℝ} (hp : p < 0)
    (hl0 : 0 < lam) (hl1 : lam < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfM : ∀ x, f x ≤ ENNReal.ofReal M) (hgM : ∀ y, g y ≤ ENNReal.ofReal M)
    (hA0 : 0 < ∫⁻ x, f x) (hAtop : ∫⁻ x, f x < ⊤)
    (hB0 : 0 < ∫⁻ y, g y) (hBtop : ∫⁻ y, g y < ⊤)
    (hbbl : ∀ x y, 0 < f x → 0 < g y →
      ENNReal.ofReal (powerMean p lam (f x).toReal (g y).toReal) ≤
        h ((1 - lam) * x + lam * y)) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ENNReal.ofReal (powerMean p lam α β *
        ((1 - lam) * ((∫⁻ x, f x).toReal / α) + lam * ((∫⁻ y, g y).toReal / β))) ≤
        ∫⁻ z, h z := by
  have hf_ne_top : ∀ x, f x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfM x)
  have hg_ne_top : ∀ y, g y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgM y)
  set α : ℝ := sSup (range (fun x => (f x).toReal))
  set β : ℝ := sSup (range (fun y => (g y).toReal))
  have hM0 : 0 ≤ M := by
    by_contra hlt
    push Not at hlt
    have hf0 : ∀ x, f x = 0 := fun x =>
      le_antisymm (le_trans (hfM x) (by simp [ENNReal.ofReal_of_nonpos hlt.le])) zero_le
    simp [hf0] at hA0
  have hbdd_f : BddAbove (range (fun x => (f x).toReal)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (ENNReal.toReal_le_of_le_ofReal hM0 (hfM x))
  have hbdd_g : BddAbove (range (fun y => (g y).toReal)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (ENNReal.toReal_le_of_le_ofReal hM0 (hgM y))
  have hα_pos : 0 < α := by
    have hex : ∃ x, 0 < f x := by
      by_contra hall
      push Not at hall
      have hf0 : ∀ x, f x = 0 := fun x => le_antisymm (hall x) zero_le
      simp [hf0] at hA0
    obtain ⟨x, hx⟩ := hex
    have hx_pos : 0 < (f x).toReal := ENNReal.toReal_pos hx.ne' (hf_ne_top x)
    exact lt_of_lt_of_le hx_pos (le_csSup hbdd_f ⟨x, rfl⟩)
  have hβ_pos : 0 < β := by
    have hex : ∃ y, 0 < g y := by
      by_contra hall
      push Not at hall
      have hg0 : ∀ y, g y = 0 := fun y => le_antisymm (hall y) zero_le
      simp [hg0] at hB0
    obtain ⟨y, hy⟩ := hex
    have hy_pos : 0 < (g y).toReal := ENNReal.toReal_pos hy.ne' (hg_ne_top y)
    exact lt_of_lt_of_le hy_pos (le_csSup hbdd_g ⟨y, rfl⟩)
  refine ⟨α, β, hα_pos, hβ_pos, ?_⟩
  set φ : ℝ → ℝ≥0∞ := fun t => volume {x : ℝ | ENNReal.ofReal t < f x}
  set ψ : ℝ → ℝ≥0∞ := fun s => volume {y : ℝ | ENNReal.ofReal s < g y}
  set η : ℝ → ℝ≥0∞ := fun r => volume {z : ℝ | ENNReal.ofReal r < h z}
  have hφ_anti : Antitone φ := fun t₁ t₂ ht =>
    measure_mono fun x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht) hx
  have hψ_anti : Antitone ψ := fun s₁ s₂ hs =>
    measure_mono fun y hy => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs) hy
  have hη_anti : Antitone η := fun r₁ r₂ hr =>
    measure_mono fun z hz => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr) hz
  have hφ_meas : Measurable φ := hφ_anti.measurable
  have hψ_meas : Measurable ψ := hψ_anti.measurable
  have hη_meas : Measurable η := hη_anti.measurable
  set c : ℝ := powerMean p lam α β
  have hc_pos : 0 < c := powerMean_pos hl0 hl1 hα_pos hβ_pos
  -- Pointwise 1D Brunn--Minkowski for every u ∈ (0, 1).
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - lam) * φ (α * u) + ENNReal.ofReal lam * ψ (β * u) ≤ η (c * u) := by
    intro u hu
    have hαu_lt : α * u < α := by nlinarith [hu.2]
    have hβu_lt : β * u < β := by nlinarith [hu.2]
    have hneU : {x : ℝ | ENNReal.ofReal (α * u) < f x}.Nonempty := by
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (lt_csSup_iff hbdd_f (range_nonempty _)).mp hαu_lt
      refine ⟨x, ?_⟩
      simp only [mem_ofPred_eq]
      rw [← ENNReal.ofReal_toReal (hf_ne_top x)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (mul_pos hα_pos hu.1) hx)).mpr hx
    have hneV : {y : ℝ | ENNReal.ofReal (β * u) < g y}.Nonempty := by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (lt_csSup_iff hbdd_g (range_nonempty _)).mp hβu_lt
      refine ⟨y, ?_⟩
      simp only [mem_ofPred_eq]
      rw [← ENNReal.ofReal_toReal (hg_ne_top y)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (mul_pos hβ_pos hu.1) hy)).mpr hy
    refine brunn_minkowski_1d
      (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hg)
      hneU hneV hl0 hl1 ?_
    intro x hx y hy
    simp only [mem_ofPred_eq] at hx hy ⊢
    have hαu_pos : 0 < α * u := mul_pos hα_pos hu.1
    have hβu_pos : 0 < β * u := mul_pos hβ_pos hu.1
    have hfx_pos : 0 < f x := lt_of_le_of_lt zero_le hx
    have hgy_pos : 0 < g y := lt_of_le_of_lt zero_le hy
    have hfx_gt : α * u < (f x).toReal := by
      rw [← ENNReal.ofReal_toReal (hf_ne_top x)] at hx
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hαu_pos.le).mp hx
    have hgy_gt : β * u < (g y).toReal := by
      rw [← ENNReal.ofReal_toReal (hg_ne_top y)] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hβu_pos.le).mp hy
    have hpm_lt : c * u < powerMean p lam (f x).toReal (g y).toReal := by
      rw [← powerMean_mul_right hp.ne hl0 hl1 hα_pos hβ_pos hu.1]
      exact powerMean_strictMono hp hl0 hl1 hαu_pos hfx_gt hβu_pos hgy_gt
    have hpm_pos : 0 < powerMean p lam (f x).toReal (g y).toReal :=
      lt_trans (mul_pos hc_pos hu.1) hpm_lt
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hpm_pos).mpr hpm_lt)
      (hbbl x y hfx_pos hgy_pos)
  -- Integrate hpt over u ∈ (0, 1).
  have hint_le :
      ENNReal.ofReal (1 - lam) * (∫⁻ u in Ioo (0 : ℝ) 1, φ (α * u)) +
      ENNReal.ofReal lam * (∫⁻ u in Ioo (0 : ℝ) 1, ψ (β * u)) ≤
      ∫⁻ u in Ioo (0 : ℝ) 1, η (c * u) := by
    have hmeas1 : Measurable (fun u => ENNReal.ofReal (1 - lam) * φ (α * u)) :=
      measurable_const.mul (hφ_meas.comp (measurable_const_mul α))
    have hmeas2 : Measurable (fun u => ENNReal.ofReal lam * ψ (β * u)) :=
      measurable_const.mul (hψ_meas.comp (measurable_const_mul β))
    calc ENNReal.ofReal (1 - lam) * (∫⁻ u in Ioo (0 : ℝ) 1, φ (α * u)) +
          ENNReal.ofReal lam * (∫⁻ u in Ioo (0 : ℝ) 1, ψ (β * u))
        = (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - lam) * φ (α * u)) +
          (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal lam * ψ (β * u)) := by
            rw [lintegral_const_mul _ (show Measurable (fun u => φ (α * u)) from
                  hφ_meas.comp (measurable_const_mul α)),
                lintegral_const_mul _ (show Measurable (fun u => ψ (β * u)) from
                  hψ_meas.comp (measurable_const_mul β))]
      _ = ∫⁻ u in Ioo (0 : ℝ) 1,
            (ENNReal.ofReal (1 - lam) * φ (α * u) + ENNReal.ofReal lam * ψ (β * u)) :=
            (lintegral_add_left hmeas1 _).symm
      _ ≤ ∫⁻ u in Ioo (0 : ℝ) 1, η (c * u) := setLIntegral_mono' measurableSet_Ioo hpt
  -- Relate ∫_{0}^{α} φ to A = ∫⁻ f (since φ(t) = 0 for t ≥ α).
  have hφ_Ioo : ∫⁻ t in Ioo (0 : ℝ) α, φ t = ∫⁻ x, f x := by
    rw [← lintegral_eq_lintegral_meas_lt_ennreal hf]
    have hsplit : Ioi (0 : ℝ) = Ioo 0 α ∪ Ici α := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      constructor
      · intro ht; by_cases h : t < α; exact Or.inl ⟨ht, h⟩; exact Or.inr (le_of_not_gt h)
      · rintro (⟨ht, _⟩ | ht); exact ht; exact lt_of_lt_of_le hα_pos ht
    have hdisj : Disjoint (Ioo (0 : ℝ) α) (Ici α) :=
      disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h2 h1.2
    have hzero : ∫⁻ t in Ici α, φ t = 0 := by
      refine (setLIntegral_eq_zero_iff' measurableSet_Ici hφ_meas.aemeasurable).mpr ?_
      filter_upwards with t ht
      have hempty : {x : ℝ | ENNReal.ofReal t < f x} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        rw [← ENNReal.ofReal_toReal (hf_ne_top x)]
        exact ENNReal.ofReal_le_ofReal (le_trans (le_csSup hbdd_f ⟨x, rfl⟩) ht)
      simp [φ, hempty]
    rw [hsplit, lintegral_union measurableSet_Ici hdisj, hzero, add_zero]
  have hψ_Ioo : ∫⁻ s in Ioo (0 : ℝ) β, ψ s = ∫⁻ y, g y := by
    rw [← lintegral_eq_lintegral_meas_lt_ennreal hg]
    have hsplit : Ioi (0 : ℝ) = Ioo 0 β ∪ Ici β := by
      ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      constructor
      · intro hs; by_cases h : s < β; exact Or.inl ⟨hs, h⟩; exact Or.inr (le_of_not_gt h)
      · rintro (⟨hs, _⟩ | hs); exact hs; exact lt_of_lt_of_le hβ_pos hs
    have hdisj : Disjoint (Ioo (0 : ℝ) β) (Ici β) :=
      disjoint_left.mpr fun s h1 h2 => not_lt_of_ge h2 h1.2
    have hzero : ∫⁻ s in Ici β, ψ s = 0 := by
      refine (setLIntegral_eq_zero_iff' measurableSet_Ici hψ_meas.aemeasurable).mpr ?_
      filter_upwards with s hs
      have hempty : {y : ℝ | ENNReal.ofReal s < g y} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        rw [← ENNReal.ofReal_toReal (hg_ne_top y)]
        exact ENNReal.ofReal_le_ofReal (le_trans (le_csSup hbdd_g ⟨y, rfl⟩) hs)
      simp [ψ, hempty]
    rw [hsplit, lintegral_union measurableSet_Ici hdisj, hzero, add_zero]
  have hφ_scaled : ∫⁻ u in Ioo (0 : ℝ) 1, φ (α * u) =
      ENNReal.ofReal ((∫⁻ x, f x).toReal / α) := by
    have h1 := setLIntegral_comp_mul_left_Ioo hφ_meas hα_pos
    rw [hφ_Ioo] at h1
    have hAeq : ∫⁻ x, f x = ENNReal.ofReal (∫⁻ x, f x).toReal :=
      (ENNReal.ofReal_toReal hAtop.ne).symm
    have h2 : ENNReal.ofReal α * ∫⁻ u in Ioo (0 : ℝ) 1, φ (α * u) =
        ENNReal.ofReal α * ENNReal.ofReal ((∫⁻ x, f x).toReal / α) := by
      rw [h1, ← ENNReal.ofReal_mul hα_pos.le, mul_div_cancel₀ _ hα_pos.ne', ← hAeq]
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hα_pos).ne' ENNReal.ofReal_ne_top).mp h2
  have hψ_scaled : ∫⁻ u in Ioo (0 : ℝ) 1, ψ (β * u) =
      ENNReal.ofReal ((∫⁻ y, g y).toReal / β) := by
    have h1 := setLIntegral_comp_mul_left_Ioo hψ_meas hβ_pos
    rw [hψ_Ioo] at h1
    have hBeq : ∫⁻ y, g y = ENNReal.ofReal (∫⁻ y, g y).toReal :=
      (ENNReal.ofReal_toReal hBtop.ne).symm
    have h2 : ENNReal.ofReal β * ∫⁻ u in Ioo (0 : ℝ) 1, ψ (β * u) =
        ENNReal.ofReal β * ENNReal.ofReal ((∫⁻ y, g y).toReal / β) := by
      rw [h1, ← ENNReal.ofReal_mul hβ_pos.le, mul_div_cancel₀ _ hβ_pos.ne', ← hBeq]
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hβ_pos).ne' ENNReal.ofReal_ne_top).mp h2
  have hη_le : ENNReal.ofReal c * ∫⁻ u in Ioo (0 : ℝ) 1, η (c * u) ≤ ∫⁻ z, h z := by
    rw [setLIntegral_comp_mul_left_Ioo hη_meas hc_pos, ← lintegral_eq_lintegral_meas_lt_ennreal hh]
    exact lintegral_mono_set Ioo_subset_Ioi_self
  have hmul := mul_le_mul_right hint_le (ENNReal.ofReal c)
  rw [hφ_scaled, hψ_scaled] at hmul
  have hA_nonneg : 0 ≤ (∫⁻ x, f x).toReal / α := div_nonneg ENNReal.toReal_nonneg hα_pos.le
  have hB_nonneg : 0 ≤ (∫⁻ y, g y).toReal / β := div_nonneg ENNReal.toReal_nonneg hβ_pos.le
  have hlhs_eq :
      ENNReal.ofReal c *
        (ENNReal.ofReal (1 - lam) * ENNReal.ofReal ((∫⁻ x, f x).toReal / α) +
         ENNReal.ofReal lam * ENNReal.ofReal ((∫⁻ y, g y).toReal / β)) =
      ENNReal.ofReal (c * ((1 - lam) * ((∫⁻ x, f x).toReal / α) +
        lam * ((∫⁻ y, g y).toReal / β))) := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hl1.le),
        ← ENNReal.ofReal_mul hl0.le,
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hl1.le) hA_nonneg)
          (mul_nonneg hl0.le hB_nonneg),
        ← ENNReal.ofReal_mul hc_pos.le]
  rw [hlhs_eq] at hmul
  exact le_trans hmul hη_le

/-- Critical 1D Borell--Brascamp--Lieb inequality (`p = -1`). -/
theorem bbl_1d_crit {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf_fin : ∀ x, f x < ⊤) (hg_fin : ∀ y, g y < ⊤)
    (hAtop : ∫⁻ x, f x < ⊤) (hBtop : ∫⁻ y, g y < ⊤)
    (hbbl : ∀ x y, 0 < f x → 0 < g y →
      ENNReal.ofReal (powerMean (-1) lam (f x).toReal (g y).toReal) ≤
        h ((1 - lam) * x + lam * y)) :
    min (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  by_cases hA0 : ∫⁻ x, f x = 0
  · simp [hA0]
  by_cases hB0 : ∫⁻ y, g y = 0
  · simp [hB0]
  -- Truncate f and g to level n : ℕ and pass to the limit via monotone convergence.
  set fn : ℕ → ℝ → ℝ≥0∞ := fun n x =>
    ({x : ℝ | (f x).toReal ≤ (n : ℝ)}).indicator f x
  set gn : ℕ → ℝ → ℝ≥0∞ := fun n y =>
    ({y : ℝ | (g y).toReal ≤ (n : ℝ)}).indicator g y
  have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
    hf.indicator (measurableSet_le hf.ennreal_toReal measurable_const)
  have hgn_meas : ∀ n, Measurable (gn n) := fun n =>
    hg.indicator (measurableSet_le hg.ennreal_toReal measurable_const)
  have hfn_mono : Monotone fn := by
    intro m n hmn x
    simp only [fn, Set.indicator, mem_ofPred_eq]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (le_trans h1 (Nat.cast_le.mpr hmn))
    · exact zero_le
    · exact le_rfl
  have hgn_mono : Monotone gn := by
    intro m n hmn y
    simp only [gn, Set.indicator, mem_ofPred_eq]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (le_trans h1 (Nat.cast_le.mpr hmn))
    · exact zero_le
    · exact le_rfl
  have hfn_sup : (fun x => ⨆ n, fn n x) = f := by
    ext x
    refine le_antisymm (iSup_le fun n => indicator_le_self _ _ x) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (f x).toReal
    exact le_iSup_of_le n (by simp [fn, hn])
  have hgn_sup : (fun y => ⨆ n, gn n y) = g := by
    ext y
    refine le_antisymm (iSup_le fun n => indicator_le_self _ _ y) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (g y).toReal
    exact le_iSup_of_le n (by simp [gn, hn])
  have hAn_sup : (⨆ n, ∫⁻ x, fn n x) = ∫⁻ x, f x := by
    rw [← lintegral_iSup hfn_meas hfn_mono, hfn_sup]
  have hBn_sup : (⨆ n, ∫⁻ y, gn n y) = ∫⁻ y, g y := by
    rw [← lintegral_iSup hgn_meas hgn_mono, hgn_sup]
  have hstep : ∀ n : ℕ, min (∫⁻ x, fn n x) (∫⁻ y, gn n y) ≤ ∫⁻ z, h z := by
    intro n
    by_cases hAn0 : ∫⁻ x, fn n x = 0
    · simp [hAn0]
    by_cases hBn0 : ∫⁻ y, gn n y = 0
    · simp [hBn0]
    have hAn_top : ∫⁻ x, fn n x < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun x => indicator_le_self _ _ x) hAtop
    have hBn_top : ∫⁻ y, gn n y < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun y => indicator_le_self _ _ y) hBtop
    have hfn_le : ∀ x, fn n x ≤ ENNReal.ofReal (n : ℝ) := by
      intro x
      simp only [fn, Set.indicator, mem_ofPred_eq]
      split_ifs with hx
      · rw [← ENNReal.ofReal_toReal (hf_fin x).ne]
        exact ENNReal.ofReal_le_ofReal hx
      · exact zero_le
    have hgn_le : ∀ y, gn n y ≤ ENNReal.ofReal (n : ℝ) := by
      intro y
      simp only [gn, Set.indicator, mem_ofPred_eq]
      split_ifs with hy
      · rw [← ENNReal.ofReal_toReal (hg_fin y).ne]
        exact ENNReal.ofReal_le_ofReal hy
      · exact zero_le
    have hbbl_n : ∀ x y, 0 < fn n x → 0 < gn n y →
        ENNReal.ofReal (powerMean (-1) lam (fn n x).toReal (gn n y).toReal) ≤
          h ((1 - lam) * x + lam * y) := by
      intro x y hx hy
      have hx_mem : (f x).toReal ≤ (n : ℝ) := by
        by_contra hnot; simp [fn, hnot] at hx
      have hy_mem : (g y).toReal ≤ (n : ℝ) := by
        by_contra hnot; simp [gn, hnot] at hy
      have hfx_eq : fn n x = f x := by simp [fn, hx_mem]
      have hgy_eq : gn n y = g y := by simp [gn, hy_mem]
      rw [hfx_eq] at hx ⊢
      rw [hgy_eq] at hy ⊢
      exact hbbl x y hx hy
    obtain ⟨α, β, hα, hβ, hbound⟩ :=
      bbl_1d_bounded_core (by norm_num : (-1 : ℝ) < 0) hl0 hl1
        (hfn_meas n) (hgn_meas n) hh hfn_le hgn_le
        (pos_iff_ne_zero.mpr hAn0) hAn_top (pos_iff_ne_zero.mpr hBn0) hBn_top hbbl_n
    have hA_rpos : 0 < (∫⁻ x, fn n x).toReal := ENNReal.toReal_pos hAn0 hAn_top.ne
    have hB_rpos : 0 < (∫⁻ y, gn n y).toReal := ENNReal.toReal_pos hBn0 hBn_top.ne
    have hmin_le := powerMean_neg_one_mul_ge_min hl0 hl1 hA_rpos hB_rpos hα hβ
    have hmin_eq : min (∫⁻ x, fn n x) (∫⁻ y, gn n y) =
        ENNReal.ofReal (min (∫⁻ x, fn n x).toReal (∫⁻ y, gn n y).toReal) := by
      rw [ENNReal.ofReal_min, ENNReal.ofReal_toReal hAn_top.ne, ENNReal.ofReal_toReal hBn_top.ne]
    rw [hmin_eq]
    exact le_trans (ENNReal.ofReal_le_ofReal hmin_le) hbound
  -- Pass from min(A_n, B_n) ≤ ∫⁻ h to min(A, B) ≤ ∫⁻ h.
  have hA_tend : Tendsto (fun n => ∫⁻ x, fn n x) atTop (𝓝 (∫⁻ x, f x)) := by
    rw [← hAn_sup]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono fun x => hfn_mono hmn x
  have hB_tend : Tendsto (fun n => ∫⁻ y, gn n y) atTop (𝓝 (∫⁻ y, g y)) := by
    rw [← hBn_sup]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono fun y => hgn_mono hmn y
  exact le_of_tendsto (hA_tend.min hB_tend) (Eventually.of_forall hstep)

/-- Subcritical 1D Borell--Brascamp--Lieb inequality (`-1 < p < 0`, `q = p / (1 + p)`). -/
theorem bbl_1d_subcrit {p lam : ℝ} (hp_gt : -1 < p) (hp_lt : p < 0)
    (hl0 : 0 < lam) (hl1 : lam < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf_fin : ∀ x, f x < ⊤) (hg_fin : ∀ y, g y < ⊤)
    (hA0 : 0 < ∫⁻ x, f x) (hAtop : ∫⁻ x, f x < ⊤)
    (hB0 : 0 < ∫⁻ y, g y) (hBtop : ∫⁻ y, g y < ⊤)
    (hbbl : ∀ x y, 0 < f x → 0 < g y →
      ENNReal.ofReal (powerMean p lam (f x).toReal (g y).toReal) ≤
        h ((1 - lam) * x + lam * y)) :
    ENNReal.ofReal (powerMean (p / (1 + p)) lam (∫⁻ x, f x).toReal (∫⁻ y, g y).toReal) ≤
      ∫⁻ z, h z := by
  set fn : ℕ → ℝ → ℝ≥0∞ := fun n x =>
    ({x : ℝ | (f x).toReal ≤ (n : ℝ)}).indicator f x
  set gn : ℕ → ℝ → ℝ≥0∞ := fun n y =>
    ({y : ℝ | (g y).toReal ≤ (n : ℝ)}).indicator g y
  have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
    hf.indicator (measurableSet_le hf.ennreal_toReal measurable_const)
  have hgn_meas : ∀ n, Measurable (gn n) := fun n =>
    hg.indicator (measurableSet_le hg.ennreal_toReal measurable_const)
  have hfn_mono : Monotone fn := by
    intro m n hmn x
    simp only [fn, Set.indicator, mem_ofPred_eq]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (le_trans h1 (Nat.cast_le.mpr hmn))
    · exact zero_le
    · exact le_rfl
  have hgn_mono : Monotone gn := by
    intro m n hmn y
    simp only [gn, Set.indicator, mem_ofPred_eq]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (le_trans h1 (Nat.cast_le.mpr hmn))
    · exact zero_le
    · exact le_rfl
  have hfn_sup : (fun x => ⨆ n, fn n x) = f := by
    ext x
    refine le_antisymm (iSup_le fun n => indicator_le_self _ _ x) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (f x).toReal
    exact le_iSup_of_le n (by simp [fn, hn])
  have hgn_sup : (fun y => ⨆ n, gn n y) = g := by
    ext y
    refine le_antisymm (iSup_le fun n => indicator_le_self _ _ y) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (g y).toReal
    exact le_iSup_of_le n (by simp [gn, hn])
  have hAn_tend : Tendsto (fun n => ∫⁻ x, fn n x) atTop (𝓝 (∫⁻ x, f x)) := by
    have hsup : (⨆ n, ∫⁻ x, fn n x) = ∫⁻ x, f x := by
      rw [← lintegral_iSup hfn_meas hfn_mono, hfn_sup]
    rw [← hsup]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono fun x => hfn_mono hmn x
  have hBn_tend : Tendsto (fun n => ∫⁻ y, gn n y) atTop (𝓝 (∫⁻ y, g y)) := by
    have hsup : (⨆ n, ∫⁻ y, gn n y) = ∫⁻ y, g y := by
      rw [← lintegral_iSup hgn_meas hgn_mono, hgn_sup]
    rw [← hsup]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono fun y => hgn_mono hmn y
  have hAn_real_tend : Tendsto (fun n => (∫⁻ x, fn n x).toReal) atTop (𝓝 (∫⁻ x, f x).toReal) :=
    (ENNReal.continuousAt_toReal hAtop.ne).tendsto.comp hAn_tend
  have hBn_real_tend : Tendsto (fun n => (∫⁻ y, gn n y).toReal) atTop (𝓝 (∫⁻ y, g y).toReal) :=
    (ENNReal.continuousAt_toReal hBtop.ne).tendsto.comp hBn_tend
  have hA_rpos : 0 < (∫⁻ x, f x).toReal := ENNReal.toReal_pos hA0.ne' hAtop.ne
  have hB_rpos : 0 < (∫⁻ y, g y).toReal := ENNReal.toReal_pos hB0.ne' hBtop.ne
  have hevA : ∀ᶠ n in atTop, 0 < ∫⁻ x, fn n x :=
    hAn_tend.eventually (Ioi_mem_nhds hA0)
  have hevB : ∀ᶠ n in atTop, 0 < ∫⁻ y, gn n y :=
    hBn_tend.eventually (Ioi_mem_nhds hB0)
  have hev_bound : ∀ᶠ n in atTop,
      ENNReal.ofReal (powerMean (p / (1 + p)) lam (∫⁻ x, fn n x).toReal (∫⁻ y, gn n y).toReal) ≤
        ∫⁻ z, h z := by
    filter_upwards [hevA, hevB] with n hAn0 hBn0
    have hAn_top : ∫⁻ x, fn n x < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun x => indicator_le_self _ _ x) hAtop
    have hBn_top : ∫⁻ y, gn n y < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun y => indicator_le_self _ _ y) hBtop
    have hfn_le : ∀ x, fn n x ≤ ENNReal.ofReal (n : ℝ) := by
      intro x
      simp only [fn, Set.indicator, mem_ofPred_eq]
      split_ifs with hx
      · rw [← ENNReal.ofReal_toReal (hf_fin x).ne]
        exact ENNReal.ofReal_le_ofReal hx
      · exact zero_le
    have hgn_le : ∀ y, gn n y ≤ ENNReal.ofReal (n : ℝ) := by
      intro y
      simp only [gn, Set.indicator, mem_ofPred_eq]
      split_ifs with hy
      · rw [← ENNReal.ofReal_toReal (hg_fin y).ne]
        exact ENNReal.ofReal_le_ofReal hy
      · exact zero_le
    have hbbl_n : ∀ x y, 0 < fn n x → 0 < gn n y →
        ENNReal.ofReal (powerMean p lam (fn n x).toReal (gn n y).toReal) ≤
          h ((1 - lam) * x + lam * y) := by
      intro x y hx hy
      have hx_mem : (f x).toReal ≤ (n : ℝ) := by
        by_contra hnot; simp [fn, hnot] at hx
      have hy_mem : (g y).toReal ≤ (n : ℝ) := by
        by_contra hnot; simp [gn, hnot] at hy
      have hfx_eq : fn n x = f x := by simp [fn, hx_mem]
      have hgy_eq : gn n y = g y := by simp [gn, hy_mem]
      rw [hfx_eq] at hx ⊢
      rw [hgy_eq] at hy ⊢
      exact hbbl x y hx hy
    obtain ⟨α, β, hα, hβ, hbound⟩ :=
      bbl_1d_bounded_core hp_lt hl0 hl1
        (hfn_meas n) (hgn_meas n) hh hfn_le hgn_le hAn0 hAn_top hBn0 hBn_top hbbl_n
    have hAn_rpos : 0 < (∫⁻ x, fn n x).toReal := ENNReal.toReal_pos hAn0.ne' hAn_top.ne
    have hBn_rpos : 0 < (∫⁻ y, gn n y).toReal := ENNReal.toReal_pos hBn0.ne' hBn_top.ne
    exact le_trans (ENNReal.ofReal_le_ofReal
      (powerMean_subcrit_mul_ge hp_gt hp_lt hl0 hl1 hAn_rpos hBn_rpos hα hβ)) hbound
  -- Continuity of powerMean at (A.toReal, B.toReal) gives the limit bound.
  set q : ℝ := p / (1 + p)
  have hsum_pos : 0 < (1 - lam) * (∫⁻ x, f x).toReal ^ q + lam * (∫⁻ y, g y).toReal ^ q := by
    have h1 := mul_pos (sub_pos.mpr hl1) (Real.rpow_pos_of_pos hA_rpos q)
    have h2 := mul_pos hl0 (Real.rpow_pos_of_pos hB_rpos q)
    linarith
  have htend_pm : Tendsto
      (fun n => ENNReal.ofReal (powerMean q lam (∫⁻ x, fn n x).toReal (∫⁻ y, gn n y).toReal))
      atTop
      (𝓝 (ENNReal.ofReal (powerMean q lam (∫⁻ x, f x).toReal (∫⁻ y, g y).toReal))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    unfold powerMean
    have h1 : Tendsto (fun n => (1 - lam) * (∫⁻ x, fn n x).toReal ^ q) atTop
        (𝓝 ((1 - lam) * (∫⁻ x, f x).toReal ^ q)) :=
      tendsto_const_nhds.mul (hAn_real_tend.rpow_const (Or.inl hA_rpos.ne'))
    have h2 : Tendsto (fun n => lam * (∫⁻ y, gn n y).toReal ^ q) atTop
        (𝓝 (lam * (∫⁻ y, g y).toReal ^ q)) :=
      tendsto_const_nhds.mul (hBn_real_tend.rpow_const (Or.inl hB_rpos.ne'))
    exact (h1.add h2).rpow_const (Or.inl hsum_pos.ne')
  exact le_of_tendsto htend_pm hev_bound

end BezdekCap
