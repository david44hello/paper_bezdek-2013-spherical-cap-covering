/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Hypotheses
public import BezdekCap.Defs.Measure
public import BezdekCap.Proofs.SphereMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section

namespace BezdekCap

open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace ContDiff

/-! ## Section 1: Elementary Convexity, Cone Distance, and Spherical Geometry Helpers -/

/-- If `G` satisfies `min (G t) (G (-t)) ≤ G 0` for small `t > 0` and
    `(G t - G 0) / t^2 → Q / 2` as `t → 0` (`t ≠ 0`), then `Q ≤ 0`. -/
lemma quasiconcave_second_order_le_zero {G : ℝ → ℝ} {δ Q : ℝ} (hδ : 0 < δ)
    (hqc : ∀ t ∈ Ioc (0 : ℝ) δ, min (G t) (G (-t)) ≤ G 0)
    (htend : Tendsto (fun t => (G t - G 0) / t ^ 2) (𝓝[≠] 0) (𝓝 (Q / 2))) :
    Q ≤ 0 := by
  have ht_pos : Tendsto (fun t => (G t - G 0) / t ^ 2) (𝓝[>] 0) (𝓝 (Q / 2)) :=
    htend.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
  have ht_neg : Tendsto (fun t => (G (-t) - G 0) / t ^ 2) (𝓝[>] 0) (𝓝 (Q / 2)) := by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_neg : Continuous fun x : ℝ => -x).tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t ht => neg_ne_zero.mpr (ne_of_gt ht)⟩
    exact (htend.comp hneg).congr fun t => by simp
  have hmin : Tendsto (fun t => min ((G t - G 0) / t ^ 2) ((G (-t) - G 0) / t ^ 2))
      (𝓝[>] 0) (𝓝 (min (Q / 2) (Q / 2))) := ht_pos.min ht_neg
  rw [min_self] at hmin
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      min ((G t - G 0) / t ^ 2) ((G (-t) - G 0) / t ^ 2) ≤ 0 := by
    filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
    have hsq : 0 < t ^ 2 := sq_pos_of_pos ht.1
    have hq := hqc t ht
    rcases le_total (G t) (G (-t)) with h | h
    · have h1 : G t ≤ G 0 := by rwa [min_eq_left h] at hq
      exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hsq.le)
    · have h1 : G (-t) ≤ G 0 := by rwa [min_eq_right h] at hq
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hsq.le)
  have hQ2 : Q / 2 ≤ 0 := le_of_tendsto hmin hle
  linarith

/-- Convexity of a function on a convex set checked along every line segment. -/
lemma convexOn_of_segments {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {Φ : E → ℝ}
    (hseg : ∀ p₀ ∈ S, ∀ p₁ ∈ S,
      ConvexOn ℝ (Icc (0 : ℝ) 1) (fun s => Φ ((1 - s) • p₀ + s • p₁))) :
    ConvexOn ℝ S Φ := by
  refine ⟨hS, fun p₀ hp₀ p₁ hp₁ a b ha hb hab => ?_⟩
  have hconv := (hseg p₀ hp₀ p₁ hp₁).2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hres := hconv h0 h1 ha hb hab
  have ha_eq : 1 - b = a := by linarith
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_zero, zero_smul, add_zero,
    sub_self, one_smul, ha_eq] at hres
  exact hres

/-- A closed spherically convex set is closed in ambient space. -/
lemma isClosed_of_isClosedSphericallyConvex_bbl {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : IsClosedSphericallyConvex K) : IsClosed K := by
  obtain ⟨C, _, ⟨hCclosed, _, _⟩, _, _, hKeq⟩ := hK
  rw [hKeq]
  exact hCclosed.inter Metric.isClosed_sphere

/-- Positive homogeneity of `Metric.infDist` to a nonempty cone. -/
lemma infDist_cone_smul {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCne : C.Nonempty)
    (hcone : ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → t • z ∈ C)
    {r : ℝ} (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    Metric.infDist (r • z) C = r * Metric.infDist z C := by
  have h0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ C := by
    obtain ⟨c, hc⟩ := hCne
    simpa using hcone c hc 0 le_rfl
  by_cases hr0 : r = 0
  · subst hr0; simp [Metric.infDist_zero_of_mem h0]
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlt : Metric.infDist z C < Metric.infDist z C + ε / r :=
        lt_add_of_pos_right _ (div_pos hε hrp)
      obtain ⟨c, hc, hdist⟩ := (Metric.infDist_lt_iff hCne).mp hlt
      have hrc : r • c ∈ C := hcone c hc r hr
      calc Metric.infDist (r • z) C
          ≤ dist (r • z) (r • c) := Metric.infDist_le_dist_of_mem hrc
        _ = r * dist z c := by
            rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr]
        _ ≤ r * (Metric.infDist z C + ε / r) := mul_le_mul_of_nonneg_left hdist.le hr
        _ = r * Metric.infDist z C + ε := by field_simp [hr0]
    · have hinv : Metric.infDist z C ≤ r⁻¹ * Metric.infDist (r • z) C := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlt : Metric.infDist (r • z) C < Metric.infDist (r • z) C + r * ε :=
          lt_add_of_pos_right _ (mul_pos hrp hε)
        obtain ⟨c, hc, hdist⟩ := (Metric.infDist_lt_iff hCne).mp hlt
        have hrc : r⁻¹ • c ∈ C := hcone c hc r⁻¹ (inv_nonneg.mpr hr)
        calc Metric.infDist z C
            ≤ dist z (r⁻¹ • c) := Metric.infDist_le_dist_of_mem hrc
          _ = r⁻¹ * dist (r • z) c := by
              rw [dist_eq_norm, dist_eq_norm]
              have heq : z - r⁻¹ • c = r⁻¹ • (r • z - c) := by
                rw [smul_sub, smul_smul, inv_mul_cancel₀ hr0, one_smul]
              rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr)]
          _ ≤ r⁻¹ * (Metric.infDist (r • z) C + r * ε) :=
              mul_le_mul_of_nonneg_left hdist.le (inv_nonneg.mpr hr)
          _ = r⁻¹ * Metric.infDist (r • z) C + ε := by field_simp [hr0]
      have hmul := mul_le_mul_of_nonneg_left hinv hr
      rwa [← mul_assoc, mul_inv_cancel₀ hr0, one_mul] at hmul

/-- Convexity of `z ↦ Metric.infDist z C` for a nonempty convex set `C`. -/
lemma convexOn_infDist_of_convex {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCne : C.Nonempty) (hC : Convex ℝ C) :
    ConvexOn ℝ univ (fun z => Metric.infDist z C) := by
  refine ⟨convex_univ, fun z₀ _ z₁ _ a b ha hb hab => ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hex : ∀ z, ∃ c ∈ C, dist z c < Metric.infDist z C + ε := fun z => by
    have hlt : Metric.infDist z C < Metric.infDist z C + ε := lt_add_of_pos_right _ hε
    rw [Metric.infDist_lt_iff hCne] at hlt
    exact hlt
  obtain ⟨c₀, hc₀, h0⟩ := hex z₀
  obtain ⟨c₁, hc₁, h1⟩ := hex z₁
  have hc : a • c₀ + b • c₁ ∈ C := hC hc₀ hc₁ ha hb hab
  have hle : Metric.infDist (a • z₀ + b • z₁) C ≤ dist (a • z₀ + b • z₁) (a • c₀ + b • c₁) :=
    Metric.infDist_le_dist_of_mem hc
  have hdist : dist (a • z₀ + b • z₁) (a • c₀ + b • c₁) ≤ a * dist z₀ c₀ + b * dist z₁ c₁ := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have heq : (a • z₀ + b • z₁) - (a • c₀ + b • c₁) = a • (z₀ - c₀) + b • (z₁ - c₁) := by
      module
    rw [heq]
    calc ‖a • (z₀ - c₀) + b • (z₁ - c₁)‖
        ≤ ‖a • (z₀ - c₀)‖ + ‖b • (z₁ - c₁)‖ := norm_add_le _ _
      _ = a * ‖z₀ - c₀‖ + b * ‖z₁ - c₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  nlinarith

/-- Convexity and positive homogeneity of `projNorm E`. -/
lemma projNorm_smul {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {r : ℝ} (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    projNorm E (r • z) = r * projNorm E z := by
  simp only [projNorm, map_smul, Submodule.coe_smul_of_tower, norm_smul, Real.norm_of_nonneg hr]

lemma projNorm_le_norm_bbl {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    projNorm E z ≤ ‖z‖ := by
  let p : EuclideanSpace ℝ (Fin (d + 1)) := E.orthogonalProjectionOnto z
  have hq : z - p ∈ Eᗮ := by
    have hval : (Eᗮ.orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin (d + 1))) = z - p :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_orthogonal (K := E) z)
    rw [← hval]
    exact (Eᗮ.orthogonalProjectionOnto z).2
  have horth : ⟪p, z - p⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal E _).mp hq p (E.orthogonalProjectionOnto z).2
  have hsq : ‖z‖ ^ 2 = ‖p‖ ^ 2 + ‖z - p‖ ^ 2 := by
    have hsplit : z = p + (z - p) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hle_sq : ‖p‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z - p‖]
  change ‖p‖ ≤ ‖z‖
  nlinarith [norm_nonneg p, norm_nonneg z]

lemma projNorm_convexOn {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :
    ConvexOn ℝ univ (projNorm E) := by
  refine ⟨convex_univ, fun z₀ _ z₁ _ a b ha hb _ => ?_⟩
  simp only [projNorm, smul_eq_mul, map_add, map_smul, Submodule.coe_add,
    Submodule.coe_smul_of_tower]
  calc ‖a • (E.orthogonalProjectionOnto z₀ : EuclideanSpace ℝ (Fin (d + 1))) +
          b • (E.orthogonalProjectionOnto z₁ : EuclideanSpace ℝ (Fin (d + 1)))‖
      ≤ ‖a • (E.orthogonalProjectionOnto z₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ +
        ‖b • (E.orthogonalProjectionOnto z₁ : EuclideanSpace ℝ (Fin (d + 1)))‖ := norm_add_le _ _
    _ = a * ‖(E.orthogonalProjectionOnto z₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ +
        b * ‖(E.orthogonalProjectionOnto z₁ : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

lemma continuous_projNorm {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :
    Continuous (projNorm E) :=
  continuous_norm.comp (continuous_subtype_val.comp E.orthogonalProjectionOnto.continuous)

/-! ## Section 2: Truncated Cone `Ω_ε`, Regularized Weight `w_j`, and Radial Derivative -/

/-- The compact convex truncated cap-cone `Ω_ε = {z : ⟪z, o⟫ ≥ cos a ∧ ‖z‖ ≤ 1 + ε}`. -/
def omegaEps {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {z | Real.cos a ≤ ⟪z, o⟫_ℝ ∧ ‖z‖ ≤ 1 + ε}

lemma omegaEps_isCompact {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a ε : ℝ) :
    IsCompact (omegaEps o a ε) := by
  have h1 : IsClosed {z : EuclideanSpace ℝ (Fin (d + 1)) | Real.cos a ≤ ⟪z, o⟫_ℝ} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  have h2 : IsClosed {z : EuclideanSpace ℝ (Fin (d + 1)) | ‖z‖ ≤ 1 + ε} :=
    isClosed_le (continuous_norm : Continuous fun z : EuclideanSpace ℝ (Fin (d + 1)) => ‖z‖)
      continuous_const
  have hclosed : IsClosed (omegaEps o a ε) := h1.inter h2
  have hsub : omegaEps o a ε ⊆ Metric.closedBall 0 (1 + ε) := fun z hz => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (1 + ε)).of_isClosed_subset
    hclosed hsub

lemma omegaEps_convex {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a ε : ℝ) :
    Convex ℝ (omegaEps o a ε) := by
  intro z₀ hz₀ z₁ hz₁ α β hα hβ hαβ
  have h01 : Real.cos a ≤ ⟪z₀, o⟫_ℝ := hz₀.1
  have h11 : Real.cos a ≤ ⟪z₁, o⟫_ℝ := hz₁.1
  have h02 : ‖z₀‖ ≤ 1 + ε := hz₀.2
  have h12 : ‖z₁‖ ≤ 1 + ε := hz₁.2
  refine ⟨?_, ?_⟩
  · rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    calc Real.cos a = α * Real.cos a + β * Real.cos a := by linear_combination -Real.cos a * hαβ
      _ ≤ α * ⟪z₀, o⟫_ℝ + β * ⟪z₁, o⟫_ℝ :=
          add_le_add (mul_le_mul_of_nonneg_left h01 hα) (mul_le_mul_of_nonneg_left h11 hβ)
  · calc ‖α • z₀ + β • z₁‖
        ≤ ‖α • z₀‖ + ‖β • z₁‖ := norm_add_le _ _
      _ = α * ‖z₀‖ + β * ‖z₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      _ ≤ α * (1 + ε) + β * (1 + ε) :=
          add_le_add (mul_le_mul_of_nonneg_left h02 hα) (mul_le_mul_of_nonneg_left h12 hβ)
      _ = 1 + ε := by linear_combination (1 + ε) * hαβ

lemma norm_ge_cos_of_mem_omegaEps {d : ℕ} {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) {a ε : ℝ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ omegaEps o a ε) :
    Real.cos a ≤ ‖z‖ := by
  have ho_n : ‖o‖ = 1 := by simpa [unitSphere] using ho
  have hcs := abs_real_inner_le_norm z o
  rw [ho_n, mul_one] at hcs
  exact hz.1.trans ((le_abs_self _).trans hcs)

/-- The regularized `(-1/(d+1))`-concave weight `w_j(z) = (g(s(z)) + j * dist(z, C))^{-(d+1)}`. -/
def regWeight {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1)))) (m : ℝ → ℝ) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ((m (projNorm E z)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) + (j : ℝ) * Metric.infDist z C) ^
    (-((d : ℝ) + 1))

lemma regWeight_base_pos {d : ℕ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {ε₀ : ℝ} {m : ℝ → ℝ}
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : ‖z‖ ≤ 1 + ε₀) :
    0 < (m (projNorm E z)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) + (j : ℝ) * Metric.infDist z C := by
  have hs : projNorm E z ∈ Icc 0 (1 + ε₀) :=
    ⟨norm_nonneg _, (projNorm_le_norm_bbl E z).trans hz⟩
  have hg : 0 < (m (projNorm E z)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (hmPos _ hs) _
  have hd : 0 ≤ (j : ℝ) * Metric.infDist z C :=
    mul_nonneg (Nat.cast_nonneg j) Metric.infDist_nonneg
  linarith

lemma regWeight_pos {d : ℕ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {ε₀ : ℝ} {m : ℝ → ℝ}
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : ‖z‖ ≤ 1 + ε₀) :
    0 < regWeight E C m j z :=
  Real.rpow_pos_of_pos (regWeight_base_pos hmPos j hz) _

lemma regWeight_rpow_neg_inv {d : ℕ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {ε₀ : ℝ} {m : ℝ → ℝ}
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : ‖z‖ ≤ 1 + ε₀) :
    (regWeight E C m j z) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) =
      (m (projNorm E z)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) + (j : ℝ) * Metric.infDist z C := by
  unfold regWeight
  have hpos := regWeight_base_pos (d := d) (E := E) (C := C) hmPos j hz
  rw [← Real.rpow_mul hpos.le]
  have hN : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hexp : -((d : ℝ) + 1) * (-(1 : ℝ) / ((d : ℝ) + 1)) = 1 := by field_simp
  rw [hexp, Real.rpow_one]

lemma regWeight_neg_inv_convexOn {d : ℕ}
    {o : EuclideanSpace ℝ (Fin (d + 1))} {a ε ε₀ : ℝ} (hε : ε ≤ ε₀)
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCne : C.Nonempty) (hC : Convex ℝ C)
    {m : ℝ → ℝ}
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (hgConv : ConvexOn ℝ (Icc 0 (1 + ε₀)) (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))))
    (hgMono : MonotoneOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)))
    (j : ℕ) :
    ConvexOn ℝ (omegaEps o a ε)
      (fun z => (regWeight E C m j z) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) := by
  refine ⟨omegaEps_convex o a ε, fun z₀ hz₀ z₁ hz₁ α β hα hβ hαβ => ?_⟩
  dsimp only
  have hz₀' : ‖z₀‖ ≤ 1 + ε₀ := hz₀.2.trans (by linarith)
  have hz₁' : ‖z₁‖ ≤ 1 + ε₀ := hz₁.2.trans (by linarith)
  have hzcomb : α • z₀ + β • z₁ ∈ omegaEps o a ε := omegaEps_convex o a ε hz₀ hz₁ hα hβ hαβ
  have hzcomb' : ‖α • z₀ + β • z₁‖ ≤ 1 + ε₀ := hzcomb.2.trans (by linarith)
  rw [regWeight_rpow_neg_inv hmPos j hz₀', regWeight_rpow_neg_inv hmPos j hz₁',
    regWeight_rpow_neg_inv hmPos j hzcomb', smul_eq_mul, smul_eq_mul]
  let g : ℝ → ℝ := fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
  have hs₀ : projNorm E z₀ ∈ Icc 0 (1 + ε₀) := ⟨norm_nonneg _, (projNorm_le_norm_bbl E z₀).trans hz₀'⟩
  have hs₁ : projNorm E z₁ ∈ Icc 0 (1 + ε₀) := ⟨norm_nonneg _, (projNorm_le_norm_bbl E z₁).trans hz₁'⟩
  have hs_le : projNorm E (α • z₀ + β • z₁) ≤ α * projNorm E z₀ + β * projNorm E z₁ := by
    simpa [smul_eq_mul] using (projNorm_convexOn E).2 (mem_univ z₀) (mem_univ z₁) hα hβ hαβ
  have hs_comb_mem : projNorm E (α • z₀ + β • z₁) ∈ Icc 0 (1 + ε₀) :=
    ⟨norm_nonneg _, (projNorm_le_norm_bbl E _).trans hzcomb'⟩
  have hs_lin_mem : α * projNorm E z₀ + β * projNorm E z₁ ∈ Icc 0 (1 + ε₀) :=
    convex_Icc 0 (1 + ε₀) hs₀ hs₁ hα hβ hαβ
  have hg_ineq : g (projNorm E (α • z₀ + β • z₁)) ≤ α * g (projNorm E z₀) + β * g (projNorm E z₁) :=
    (hgMono hs_comb_mem hs_lin_mem hs_le).trans (by simpa [smul_eq_mul] using hgConv.2 hs₀ hs₁ hα hβ hαβ)
  have hd_ineq : Metric.infDist (α • z₀ + β • z₁) C ≤
      α * Metric.infDist z₀ C + β * Metric.infDist z₁ C := by
    simpa [smul_eq_mul] using (convexOn_infDist_of_convex hCne hC).2 (mem_univ z₀) (mem_univ z₁) hα hβ hαβ
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  nlinarith

lemma regWeight_continuousOn {d : ℕ}
    {o : EuclideanSpace ℝ (Fin (d + 1))} {a ε ε₀ : ℝ} (hε : ε ≤ ε₀)
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) :
    ContinuousOn (regWeight E C m j) (omegaEps o a ε) := by
  have hm_cont : ContinuousOn m (Icc 0 (1 + ε₀)) := hmSmooth.continuousOn
  have hg_cont : ContinuousOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)) :=
    fun r hr => (hm_cont r hr).rpow_const (Or.inl (hmPos r hr).ne')
  have hmaps : MapsTo (projNorm E) (omegaEps o a ε) (Icc 0 (1 + ε₀)) := fun z hz =>
    ⟨norm_nonneg _, (projNorm_le_norm_bbl E z).trans (hz.2.trans (by linarith))⟩
  have hbase : ContinuousOn
      (fun z => (m (projNorm E z)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) + (j : ℝ) * Metric.infDist z C)
      (omegaEps o a ε) :=
    (hg_cont.comp (continuous_projNorm E).continuousOn hmaps).add
      (continuousOn_const.mul (Metric.continuous_infDist_pt C).continuousOn)
  intro z hz
  exact (hbase z hz).rpow_const (Or.inl (regWeight_base_pos hmPos j (hz.2.trans (by linarith))).ne')

/-- Pointwise radial derivative of `w_j` at `X ∈ S^d`. -/
def drRegWeight {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1)))) (m : ℝ → ℝ) (ε₀ : ℝ) (j : ℕ)
    (X : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  let g : ℝ → ℝ := fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
  let s := projNorm E X
  let D := (j : ℝ) * Metric.infDist X C
  (-((d : ℝ) + 1)) * (g s + D) ^ (-((d : ℝ) + 1) - 1) *
    (s * derivWithin g (Icc 0 (1 + ε₀)) s + D)

/-- Derivative of `r ↦ w_j(r • X) * r^d` along a fixed unit ray `X ∈ S^d`. -/
lemma hasDerivAt_regWeight_ray {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCne : C.Nonempty)
    (hcone : ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → t • z ∈ C)
    {ε₀ : ℝ} (_hε₀ : 0 < ε₀)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ)
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 + ε₀) :
    let g : ℝ → ℝ := fun t => (m t) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
    let s := projNorm E X
    let D := (j : ℝ) * Metric.infDist X C
    let u := g (r * s) + r * D
    let u' := s * derivWithin g (Icc 0 (1 + ε₀)) (r * s) + D
    HasDerivAt (fun t => regWeight E C m j (t • X) * t ^ d)
      ((-((d : ℝ) + 1)) * u ^ (-((d : ℝ) + 1) - 1) * u' * r ^ d +
        u ^ (-((d : ℝ) + 1)) * ((d : ℝ) * r ^ (d - 1))) r := by
  intro g s D u u'
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs1 : s ≤ 1 := by simpa [s, hXn] using projNorm_le_norm_bbl E X
  have hev : (fun t => regWeight E C m j (t • X) * t ^ d) =ᶠ[𝓝 r]
      (fun t => (g (t * s) + t * D) ^ (-((d : ℝ) + 1)) * t ^ d) := by
    filter_upwards [Ioi_mem_nhds hr0] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    simp only [regWeight, projNorm_smul E ht0, infDist_cone_smul hCne hcone ht0, g, s, D]
    ring_nf
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hg_deriv : HasDerivAt (fun t => g (t * s)) (s * derivWithin g (Icc 0 (1 + ε₀)) (r * s)) r := by
    by_cases hs_eq : s = 0
    · simp only [hs_eq, mul_zero, zero_mul]
      exact hasDerivAt_const r (g 0)
    · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_eq)
      have hrs_mem : r * s ∈ Ioo 0 (1 + ε₀) := ⟨mul_pos hr0 hsp, by nlinarith⟩
      have hm_at : ContDiffAt ℝ ∞ m (r * s) :=
        (hmSmooth.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hrs_mem)
      have hdiff_m : DifferentiableAt ℝ m (r * s) := hm_at.differentiableAt (by simp)
      have hpos_m : 0 < m (r * s) := hmPos (r * s) (Ioo_subset_Icc_self hrs_mem)
      have hg_at : HasDerivAt g
          ((-(1 : ℝ) / ((d : ℝ) + 1)) * (m (r * s)) ^ (-(1 : ℝ) / ((d : ℝ) + 1) - 1) * deriv m (r * s))
          (r * s) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          hdiff_m.hasDerivAt.rpow_const (p := -(1 : ℝ) / ((d : ℝ) + 1)) (Or.inl hpos_m.ne')
      have hdw : derivWithin g (Icc 0 (1 + ε₀)) (r * s) = deriv g (r * s) :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hrs_mem.1 hrs_mem.2)
      rw [hdw, hg_at.deriv]
      have hmul : HasDerivAt (fun t : ℝ => t * s) s r := by
        simpa using (hasDerivAt_id r).mul_const s
      have hcomp : HasDerivAt (fun t => g (t * s))
          ((-(1 : ℝ) / ((d : ℝ) + 1)) * (m (r * s)) ^ (-(1 : ℝ) / ((d : ℝ) + 1) - 1) * deriv m (r * s) * s) r := by
        simpa [Function.comp_def] using hg_at.comp r hmul
      have hmul_eq : s * (-(1 : ℝ) / ((d : ℝ) + 1) * (m (r * s)) ^ (-(1 : ℝ) / ((d : ℝ) + 1) - 1) * deriv m (r * s)) =
          (-(1 : ℝ) / ((d : ℝ) + 1)) * (m (r * s)) ^ (-(1 : ℝ) / ((d : ℝ) + 1) - 1) * deriv m (r * s) * s := by ring
      rwa [hmul_eq]
  have hlin : HasDerivAt (fun t : ℝ => t * D) D r := by
    simpa using (hasDerivAt_id r).mul_const D
  have hu_deriv : HasDerivAt (fun t => g (t * s) + t * D) u' r :=
    hg_deriv.fun_add hlin
  have hu_pos : 0 < u := by
    have hrs_mem : r * s ∈ Icc 0 (1 + ε₀) := ⟨mul_nonneg hr0.le hs0, by nlinarith⟩
    have hg_pos : 0 < g (r * s) := Real.rpow_pos_of_pos (hmPos _ hrs_mem) _
    have hD_nn : 0 ≤ r * D := mul_nonneg hr0.le (mul_nonneg (Nat.cast_nonneg j) Metric.infDist_nonneg)
    linarith
  have hw_deriv : HasDerivAt (fun t => (g (t * s) + t * D) ^ (-((d : ℝ) + 1)))
      ((-((d : ℝ) + 1)) * u ^ (-((d : ℝ) + 1) - 1) * u') r := by
    have h1 := hu_deriv.rpow_const (p := -((d : ℝ) + 1)) (Or.inl hu_pos.ne')
    convert h1 using 1
    simp only [u]; ring
  have hpow : HasDerivAt (fun t : ℝ => t ^ d) ((d : ℝ) * r ^ (d - 1)) r :=
    hasDerivAt_pow d r
  exact hw_deriv.fun_mul hpow

lemma hasDerivAt_regWeight_ray_one {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCne : C.Nonempty)
    (hcone : ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → t • z ∈ C)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ)
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    HasDerivAt (fun t => regWeight E C m j (t • X) * t ^ d)
      ((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) 1 := by
  have h := hasDerivAt_regWeight_ray E hCne hcone hε₀ hmSmooth hmPos j hX
    (r := 1) zero_lt_one (by linarith)
  simp only [one_mul, one_pow, mul_one] at h
  convert h using 1
  simp only [regWeight, drRegWeight]
  ring

/-- Helper: `(a + b)^(-p - 1) * b ≤ (a + b)^(-p)` for `a > 0`, `b ≥ 0`. -/
lemma rpow_sub_one_mul_le {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a + b) ^ (-p - 1) * b ≤ (a + b) ^ (-p) := by
  have hab : 0 < a + b := by linarith
  calc (a + b) ^ (-p - 1) * b
      ≤ (a + b) ^ (-p - 1) * (a + b) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hab.le _)
    _ = (a + b) ^ (-p - 1) * (a + b) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (a + b) ^ (-p) := by rw [← Real.rpow_add hab]; ring_nf

/-- Pointwise limit of `w_j(X)` and `dr_w_j(X)` as `j → ∞` for every `X ∈ S^d`. -/
lemma tendsto_regWeight_atTop {d : ℕ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    {K C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hKeq : K = C ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {m : ℝ → ℝ}
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    open Classical in
    Tendsto (fun j : ℕ => regWeight E C m j X) atTop
      (𝓝 (if X ∈ K then m (projNorm E X) else 0)) := by
  classical
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hs : projNorm E X ∈ Icc 0 (1 + ε₀) :=
    ⟨norm_nonneg _, (projNorm_le_norm_bbl E X).trans (by linarith)⟩
  have hm_pos : 0 < m (projNorm E X) := hmPos _ hs
  by_cases hXK : X ∈ K
  · simp only [hXK, ↓reduceIte]
    have hmem : X ∈ C := (hKeq ▸ hXK).1
    have hdist0 : Metric.infDist X C = 0 := Metric.infDist_zero_of_mem hmem
    have hconst : ∀ j : ℕ, regWeight E C m j X = m (projNorm E X) := by
      intro j
      simp only [regWeight, hdist0, mul_zero, add_zero]
      rw [← Real.rpow_mul hm_pos.le]
      have hN : ((d : ℝ) + 1) ≠ 0 := by positivity
      have hexp : -(1 : ℝ) / ((d : ℝ) + 1) * -((d : ℝ) + 1) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    simp only [hconst]
    exact tendsto_const_nhds
  · simp only [hXK, ↓reduceIte]
    have hnotmem : X ∉ C := fun hXC => hXK (hKeq ▸ ⟨hXC, hX⟩)
    have hdist_pos : 0 < Metric.infDist X C := by
      rcases lt_or_eq_of_le (Metric.infDist_nonneg (x := X) (s := C)) with h | h
      · exact h
      · exfalso; exact hnotmem ((hCclosed.mem_iff_infDist_zero hCne).mpr h.symm)
    have hbase_top : Tendsto (fun j : ℕ =>
        (m (projNorm E X)) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) +
          (j : ℝ) * Metric.infDist X C) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        (Tendsto.atTop_mul_const hdist_pos tendsto_natCast_atTop_atTop)
    have hrpow : Tendsto (fun y : ℝ => y ^ (-((d : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by positivity)
    exact hrpow.comp hbase_top

lemma tendsto_drRegWeight_atTop {d : ℕ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    {K C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hKeq : K = C ∩ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    open Classical in
    Tendsto (fun j : ℕ => drRegWeight E C m ε₀ j X) atTop
      (𝓝 (if X ∈ K then projNorm E X * deriv m (projNorm E X) else 0)) := by
  classical
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  let s := projNorm E X
  let g : ℝ → ℝ := fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs1 : s ≤ 1 := by simpa [s, hXn] using projNorm_le_norm_bbl E X
  have hm_pos : 0 < m s := hmPos s ⟨hs0, by linarith⟩
  have hg_pos : 0 < g s := Real.rpow_pos_of_pos hm_pos _
  by_cases hXK : X ∈ K
  · simp only [hXK, ↓reduceIte]
    have hmem : X ∈ C := (hKeq ▸ hXK).1
    have hdist0 : Metric.infDist X C = 0 := Metric.infDist_zero_of_mem hmem
    have hconst : ∀ j : ℕ, drRegWeight E C m ε₀ j X = s * deriv m s := by
      intro j
      simp only [drRegWeight, hdist0, mul_zero, add_zero]
      by_cases hs_eq : s = 0
      · simp [s, hs_eq]
      · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_eq)
        have hs_oo : s ∈ Ioo 0 (1 + ε₀) := ⟨hsp, by linarith⟩
        have hm_at : ContDiffAt ℝ ∞ m s :=
          (hmSmooth.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hs_oo)
        have hdiff_m : DifferentiableAt ℝ m s := hm_at.differentiableAt (by simp)
        have hdw : derivWithin g (Icc 0 (1 + ε₀)) s = deriv g s :=
          derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2)
        have hg_deriv : HasDerivAt g
            ((-(1 : ℝ) / ((d : ℝ) + 1)) * (m s) ^ (-(1 : ℝ) / ((d : ℝ) + 1) - 1) * deriv m s) s := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            hdiff_m.hasDerivAt.rpow_const (p := -(1 : ℝ) / ((d : ℝ) + 1)) (Or.inl hm_pos.ne')
        change (-((d : ℝ) + 1)) * (g s) ^ (-((d : ℝ) + 1) - 1) * (s * derivWithin g (Icc 0 (1 + ε₀)) s) =
          s * deriv m s
        rw [hdw, hg_deriv.deriv]
        have hN : ((d : ℝ) + 1) ≠ 0 := by positivity
        have hpow1 : (g s) ^ (-((d : ℝ) + 1) - 1) = (m s) ^ (1 + 1 / ((d : ℝ) + 1)) := by
          dsimp only [g]
          rw [← Real.rpow_mul hm_pos.le]
          congr 1; field_simp; ring
        rw [hpow1]
        have hpow2 : (m s) ^ (1 + 1 / ((d : ℝ) + 1)) * (m s) ^ (-(1 : ℝ) / ((d : ℝ) + 1) - 1) = 1 := by
          rw [← Real.rpow_add hm_pos]
          have : (1 + 1 / ((d : ℝ) + 1)) + (-(1 : ℝ) / ((d : ℝ) + 1) - 1) = 0 := by ring
          rw [this, Real.rpow_zero]
        have hcoeff : (-((d : ℝ) + 1)) * (-(1 : ℝ) / ((d : ℝ) + 1)) = 1 := by field_simp
        calc (-((d : ℝ) + 1)) * (m s) ^ (1 + 1 / ((d : ℝ) + 1)) *
              (s * (-(1 : ℝ) / ((d : ℝ) + 1) * (m s) ^ (-(1 : ℝ) / ((d : ℝ) + 1) - 1) * deriv m s))
            = ((-((d : ℝ) + 1)) * (-(1 : ℝ) / ((d : ℝ) + 1))) *
              ((m s) ^ (1 + 1 / ((d : ℝ) + 1)) * (m s) ^ (-(1 : ℝ) / ((d : ℝ) + 1) - 1)) *
              (s * deriv m s) := by ring
          _ = 1 * 1 * (s * deriv m s) := by rw [hcoeff, hpow2]
          _ = s * deriv m s := by ring
    simp only [hconst]
    exact tendsto_const_nhds
  · simp only [hXK, ↓reduceIte]
    have hnotmem : X ∉ C := fun hXC => hXK (hKeq ▸ ⟨hXC, hX⟩)
    have hdist_pos : 0 < Metric.infDist X C := by
      rcases lt_or_eq_of_le (Metric.infDist_nonneg (x := X) (s := C)) with h | h
      · exact h
      · exfalso; exact hnotmem ((hCclosed.mem_iff_infDist_zero hCne).mpr h.symm)
    let gs : ℝ := g s
    let distX : ℝ := Metric.infDist X C
    let c : ℝ := s * derivWithin g (Icc 0 (1 + ε₀)) s
    let p : ℝ := (d : ℝ) + 1
    have hp : 0 < p := by positivity
    have hbase_top : Tendsto (fun j : ℕ => gs + (j : ℝ) * distX) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        (Tendsto.atTop_mul_const hdist_pos tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun j : ℕ => (gs + (j : ℝ) * distX) ^ (-p - 1) * c) atTop (𝓝 0) := by
      have hrp : Tendsto (fun y : ℝ => y ^ (-(p + 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h1' : Tendsto (fun j : ℕ => (gs + (j : ℝ) * distX) ^ (-(p + 1)) * c) atTop (𝓝 (0 * c)) :=
        (hrp.comp hbase_top).mul_const c
      rw [zero_mul] at h1'
      refine h1'.congr fun j => ?_
      have he : -(p + 1) = -p - 1 := by ring
      rw [he]
    have h2 : Tendsto (fun j : ℕ => (gs + (j : ℝ) * distX) ^ (-p - 1) * ((j : ℝ) * distX))
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun j : ℕ => (gs + (j : ℝ) * distX) ^ (-p)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hp).comp hbase_top
      refine squeeze_zero (fun j => ?_) (fun j => ?_) hdom
      · have hD_nn : 0 ≤ (j : ℝ) * distX := mul_nonneg (Nat.cast_nonneg j) hdist_pos.le
        exact mul_nonneg (Real.rpow_nonneg (by linarith) _) hD_nn
      · exact rpow_sub_one_mul_le hg_pos (mul_nonneg (Nat.cast_nonneg j) hdist_pos.le)
    have hsum := (h1.add h2).const_mul (-p)
    simp only [add_zero, mul_zero] at hsum
    refine hsum.congr fun j => ?_
    change (-p) * ((gs + (j : ℝ) * distX) ^ (-p - 1) * c +
      (gs + (j : ℝ) * distX) ^ (-p - 1) * ((j : ℝ) * distX)) =
      (-p) * (gs + (j : ℝ) * distX) ^ (-p - 1) * (c + (j : ℝ) * distX)
    ring

/-! ## Section 3: Potential `Φ(z, t)`, Joint Convexity, and Exact Radial Root `r(X, t)` -/

/-- The radial `1`-homogeneous extension `H(z) = ‖z‖ * h(z / ‖z‖)`. -/
def homOneExt {d : ℕ} (h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ‖z‖ * radialZeroExt h z

lemma contDiffOn_radialZeroExt {d : ℕ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (radialZeroExt f) ({(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ) := by
  have heq : EqOn (radialZeroExt f) (fun z => f ((‖z‖)⁻¹ • z)) ({0}ᶜ) := fun z hz => by
    simp [radialZeroExt, mem_compl_iff, mem_singleton_iff] at hz ⊢
    simp [hz]
  refine ContDiffOn.congr ?_ heq
  have hnorm : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (d + 1)) => ‖z‖) ({0}ᶜ) :=
    fun z hz => (contDiffAt_norm ℝ (by simpa using hz)).contDiffWithinAt
  have hinv : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (d + 1)) => (‖z‖)⁻¹) ({0}ᶜ) :=
    hnorm.inv fun z hz => norm_ne_zero_iff.mpr (by simpa using hz)
  exact hf.contDiffOn.comp (hinv.smul contDiffOn_id) (mapsTo_univ _ _)

lemma contDiffOn_homOneExt {d : ℕ} {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh : ContDiff ℝ ∞ h) :
    ContDiffOn ℝ ∞ (homOneExt h) ({(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ) := by
  have hnorm : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (d + 1)) => ‖z‖) ({0}ᶜ) :=
    fun z hz => (contDiffAt_norm ℝ (by simpa using hz)).contDiffWithinAt
  exact hnorm.mul (contDiffOn_radialZeroExt hh)

/-- Orthogonal radial-tangential decomposition of `∇ H(z)` for `z ≠ 0`. -/
lemma gradient_homOneExt_eq {d : ℕ} {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh : ContDiff ℝ ∞ h)
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ≠ 0) :
    gradient (homOneExt h) z =
      radialZeroExt h z • ((‖z‖)⁻¹ • z) + ‖z‖ • gradient (radialZeroExt h) z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_diff : HasGradientAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) => ‖w‖) ((‖z‖)⁻¹ • z) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) => ‖w‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ _ z) z := by
      have h1 := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
      have h2 : (fun w : EuclideanSpace ℝ (Fin (d + 1)) => ‖w‖ ^ 2) =
          (fun w => ⟪id w, id w⟫_ℝ) := by ext w; simp
      rw [h2]
      refine h1.congr_fderiv ?_
      ext v
      change ⟪z, v⟫_ℝ + ⟪v, z⟫_ℝ = (2 : ℝ) * ⟪z, v⟫_ℝ
      rw [real_inner_comm v z]; ring
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖z‖ ^ 2))) (‖z‖ ^ 2) :=
      Real.hasDerivAt_sqrt (by positivity)
    have hcomp := hsqrt.comp_hasFDerivAt z hsq
    have heq_fn : (Real.sqrt ∘ fun w : EuclideanSpace ℝ (Fin (d + 1)) => ‖w‖ ^ 2) =
        (fun w => ‖w‖) := by ext w; exact Real.sqrt_sq (norm_nonneg w)
    rw [heq_fn, Real.sqrt_sq (norm_nonneg z)] at hcomp
    refine hcomp.congr_fderiv ?_
    ext v
    change (1 / (2 * ‖z‖)) * ((2 : ℝ) * ⟪z, v⟫_ℝ) = ⟪‖z‖⁻¹ • z, v⟫_ℝ
    rw [inner_smul_left]; simp only [RCLike.conj_to_real]
    field_simp [hnorm_pos.ne']
  have hrad_diff : DifferentiableAt ℝ (radialZeroExt h) z :=
    ((contDiffOn_radialZeroExt hh).contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)
  have hprod : HasGradientAt (fun w => ‖w‖ * radialZeroExt h w)
      (radialZeroExt h z • ((‖z‖)⁻¹ • z) + ‖z‖ • gradient (radialZeroExt h) z) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hnorm_diff.hasFDerivAt.mul hrad_diff.hasGradientAt.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext v
    change ‖z‖ * ⟪gradient (radialZeroExt h) z, v⟫_ℝ + radialZeroExt h z * ⟪‖z‖⁻¹ • z, v⟫_ℝ =
      ⟪radialZeroExt h z • (‖z‖⁻¹ • z) + ‖z‖ • gradient (radialZeroExt h) z, v⟫_ℝ
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  exact hprod.gradient

/-- `⟪∇ (radialZeroExt h) z, z⟫ = 0` for `z ≠ 0` by `0`-homogeneity. -/
lemma inner_gradient_radialZeroExt_self {d : ℕ} {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh : ContDiff ℝ ∞ h)
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ≠ 0) :
    ⟪gradient (radialZeroExt h) z, z⟫_ℝ = 0 := by
  have hdiff : DifferentiableAt ℝ (radialZeroExt h) z :=
    ((contDiffOn_radialZeroExt hh).contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => t • z) z (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have hfd : HasFDerivAt (radialZeroExt h)
      (InnerProductSpace.toDual ℝ _ (gradient (radialZeroExt h) z)) ((fun t : ℝ => t • z) 1) := by
    simpa using hdiff.hasGradientAt.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => radialZeroExt h (t • z))
      (⟪gradient (radialZeroExt h) z, z⟫_ℝ) (1 : ℝ) := by
    have h1 := hfd.comp_hasDerivAt (1 : ℝ) hline
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h1
  have hev : (fun t : ℝ => radialZeroExt h (t • z)) =ᶠ[𝓝 (1 : ℝ)] (fun _ => radialZeroExt h z) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    have ht0 : 0 < t := ht
    have htz : t • z ≠ 0 := smul_ne_zero ht0.ne' hz
    simp only [radialZeroExt, htz, hz, ↓reduceIte, norm_smul, Real.norm_of_nonneg ht0.le,
      mul_inv, smul_smul]
    congr 1
    rw [mul_comm t⁻¹ ‖z‖⁻¹, mul_assoc, inv_mul_cancel₀ ht0.ne', mul_one]
  have hconst : HasDerivAt (fun t : ℝ => radialZeroExt h (t • z)) 0 (1 : ℝ) :=
    (hasDerivAt_const (1 : ℝ) (radialZeroExt h z)).congr_of_eventuallyEq hev
  exact hcomp.unique hconst

/-- Positive `0`-homogeneity of `∇ H`: `∇ H (r • X) = ∇ H X` for `r > 0`, `X ≠ 0`. -/
lemma gradient_homOneExt_smul {d : ℕ} {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh : ContDiff ℝ ∞ h)
    {r : ℝ} (hr : 0 < r) {X : EuclideanSpace ℝ (Fin (d + 1))} (hX : X ≠ 0) :
    gradient (homOneExt h) (r • X) = gradient (homOneExt h) X := by
  have hrX : r • X ≠ 0 := smul_ne_zero hr.ne' hX
  have hdiff1 : DifferentiableAt ℝ (homOneExt h) (r • X) :=
    ((contDiffOn_homOneExt hh).contDiffAt (isOpen_compl_singleton.mem_nhds hrX)).differentiableAt (by simp)
  have hdiff2 : DifferentiableAt ℝ (homOneExt h) X :=
    ((contDiffOn_homOneExt hh).contDiffAt (isOpen_compl_singleton.mem_nhds hX)).differentiableAt (by simp)
  have hhom : (fun w => r * homOneExt h w) =ᶠ[𝓝 X] (fun w => homOneExt h (r • w)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hX] with w hw
    have hw0 : w ≠ 0 := hw
    have hrw0 : r • w ≠ 0 := smul_ne_zero hr.ne' hw0
    simp only [homOneExt, radialZeroExt, hrw0, hw0, ↓reduceIte, norm_smul,
      Real.norm_of_nonneg hr.le, mul_inv, smul_smul]
    rw [mul_assoc]; congr 2
    rw [mul_comm r⁻¹ ‖w‖⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  have h1 : HasFDerivAt (fun w => homOneExt h (r • w))
      ((fderiv ℝ (homOneExt h) (r • X)).comp (r • ContinuousLinearMap.id ℝ _)) X :=
    hdiff1.hasFDerivAt.comp X ((hasFDerivAt_id X).const_smul r)
  have h2 : HasFDerivAt (fun w => r * homOneExt h w)
      (r • fderiv ℝ (homOneExt h) X) X :=
    hdiff2.hasFDerivAt.const_mul r
  have heq_fd := (h1.congr_of_eventuallyEq hhom).unique h2
  apply ext_inner_right ℝ
  intro v
  have hv := ContinuousLinearMap.ext_iff.mp heq_fd v
  change (fderiv ℝ (homOneExt h) (r • X)) (r • v) = r * (fderiv ℝ (homOneExt h) X) v at hv
  rw [map_smul, smul_eq_mul] at hv
  have hcancel : fderiv ℝ (homOneExt h) (r • X) v = fderiv ℝ (homOneExt h) X v :=
    mul_left_cancel₀ hr.ne' hv
  simpa [gradient, InnerProductSpace.toDual_symm_apply] using hcancel

lemma norm_sq_gradient_homOneExt {d : ℕ} {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh : ContDiff ℝ ∞ h)
    {r : ℝ} (hr : 0 < r)
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    ‖gradient (homOneExt h) (r • X)‖ ^ 2 = (h X) ^ 2 + ‖sphericalGrad h X‖ ^ 2 := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hXne : X ≠ 0 := by intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  rw [gradient_homOneExt_smul hh hr hXne, gradient_homOneExt_eq hh hXne]
  have hradX : radialZeroExt h X = h X := by simp [radialZeroExt, hXne, hXn]
  rw [hradX, hXn, inv_one, one_smul, one_smul]
  have horth : ⟪X, gradient (radialZeroExt h) X⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_gradient_radialZeroExt_self hh hXne
  rw [norm_add_sq_real, norm_smul, hXn, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_left, horth]
  simp [sphericalGrad]

lemma sphericalGrad_sub_const {d : ℕ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (c : ℝ) {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :
    sphericalGrad (fun z => f z - c) X = sphericalGrad f X := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hXne : X ≠ 0 := by intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hev : radialZeroExt (fun z => f z - c) =ᶠ[𝓝 X] (fun z => radialZeroExt f z - c) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hXne] with z hz
    have hz0 : z ≠ 0 := hz
    simp [radialZeroExt, hz0]
  unfold sphericalGrad
  rw [hev.gradient_eq]
  by_cases hd : DifferentiableAt ℝ (radialZeroExt f) X
  · have hfd : HasFDerivAt (fun z => radialZeroExt f z - c)
        (InnerProductSpace.toDual ℝ _ (gradient (radialZeroExt f) X)) X := by
      have h1 := hd.hasGradientAt.hasFDerivAt.fun_sub (hasFDerivAt_const c X)
      rwa [sub_zero] at h1
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  · have hnd : ¬ DifferentiableAt ℝ (fun z => radialZeroExt f z - c) X := by
      intro hsub
      apply hd
      have h1 := hsub.fun_add (differentiableAt_const c)
      simpa only [sub_add_cancel] using h1
    rw [gradient_eq_zero_of_not_differentiableAt hnd, gradient_eq_zero_of_not_differentiableAt hd]

/-- The quadratic-in-`t` potential `Φ(z, t) = ‖z‖²/2 + t H(z) + (t²/2)(‖∇ H(z)‖² + η)`. -/
def bblPhi {d : ℕ} (h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (η : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℝ :=
  ‖z‖ ^ 2 / 2 + t * homOneExt h z + t ^ 2 / 2 * (‖gradient (homOneExt h) z‖ ^ 2 + η)

/-- Exact radial root `r(X, t) = -t h(X) + √(1 - t²(‖∇_{S^d} h(X)‖² + η))`. -/
def radialRoot {d : ℕ} (h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (η : ℝ)
    (X : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℝ :=
  -t * h X + Real.sqrt (1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η))

/-- Exact algebraic characterization of `Φ(r • X, t) ≤ 1/2` along a ray. -/
lemma bblPhi_ray_eq {d : ℕ} {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh : ContDiff ℝ ∞ h) (η : ℝ)
    {r : ℝ} (hr : 0 < r)
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (t : ℝ) :
    bblPhi h η (r • X) t =
      ((r + t * h X) ^ 2 + t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η)) / 2 := by
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hXne : X ≠ 0 := by intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hrXne : r • X ≠ 0 := smul_ne_zero hr.ne' hXne
  have hH : homOneExt h (r • X) = r * h X := by
    simp only [homOneExt, radialZeroExt, hrXne, ↓reduceIte, norm_smul,
      Real.norm_of_nonneg hr.le, hXn, mul_one]
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  unfold bblPhi
  rw [norm_smul, Real.norm_of_nonneg hr.le, hXn, mul_one, hH, norm_sq_gradient_homOneExt hh hr hX]
  ring

lemma bblPhi_ray_le_half_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh : ContDiff ℝ ∞ h) (η : ℝ)
    {r : ℝ} (hr : 0 < r)
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) {t : ℝ}
    (hpos : 0 ≤ r + t * h X)
    (hdisc : 0 ≤ 1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η)) :
    bblPhi h η (r • X) t ≤ 1 / 2 ↔ r ≤ radialRoot h η X t := by
  rw [bblPhi_ray_eq hh η hr hX t]
  unfold radialRoot
  constructor
  · intro hle
    have hsq : (r + t * h X) ^ 2 ≤ 1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η) := by linarith
    have hrt : r + t * h X ≤ Real.sqrt (1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η)) := by
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_le_sqrt hsq
    linarith
  · intro hle
    have hrt : r + t * h X ≤ Real.sqrt (1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η)) := by linarith
    have hsq : (r + t * h X) ^ 2 ≤ 1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η) := by
      calc (r + t * h X) ^ 2
          ≤ (Real.sqrt (1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η))) ^ 2 :=
            pow_le_pow_left₀ hpos hrt 2
        _ = 1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η) := Real.sq_sqrt hdisc
    linarith

/-- Smoothness of `z ↦ ‖gradient (homOneExt h) z‖^2 + η` on `{0}ᶜ`. -/
lemma contDiffOn_psi2 {d : ℕ} {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh : ContDiff ℝ ∞ h) (η : ℝ) :
    ContDiffOn ℝ ∞ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η)
      ({(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ) := by
  have hH : ContDiffOn ℝ ∞ (homOneExt h) ({0}ᶜ) := contDiffOn_homOneExt hh
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (homOneExt h)) ({0}ᶜ) :=
    hH.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
  have hgrad : ContDiffOn ℝ ∞ (gradient (homOneExt h)) ({0}ᶜ) := by
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact hdual.comp_contDiffOn hfd
  have hsq : ContDiffOn ℝ ∞ (fun z => ⟪gradient (homOneExt h) z, gradient (homOneExt h) z⟫_ℝ) ({0}ᶜ) :=
    hgrad.inner ℝ hgrad
  have heq : (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η) =
      (fun z => ⟪gradient (homOneExt h) z, gradient (homOneExt h) z⟫_ℝ + η) := by
    ext z; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact hsq.add contDiffOn_const

/-- Helper: bound a continuous norm on a compact set. -/
lemma exists_norm_bound_on_compact {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K) :
    ∃ M : ℝ, ∀ x ∈ K, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun x => ‖f x‖) hf.norm
  exact ⟨M, fun x hx => by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM x hx⟩

/-- Pure algebraic Hessian positivity helper for `exists_delta_bblPhi_convex`. -/
lemma hessian_quad_nonneg {d : ℕ} {M η θ c δ t u a1 a2 a3 : ℝ}
    {v w : EuclideanSpace ℝ (Fin (d + 1))}
    (hM : 0 < M) (_hη : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hθM : θ * M ^ 2 ≤ η / 2)
    (hc1 : c ≤ θ / 2) (hc2 : c ≤ η / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδM : δ * (3 * M) ≤ c)
    (ht : |t| ≤ δ) (hw : ‖w‖ ≤ M)
    (ha1 : |a1| ≤ M * ‖v‖ ^ 2) (ha2 : |a2| ≤ M * ‖v‖) (ha3 : |a3| ≤ M * ‖v‖ ^ 2) :
    0 ≤ ‖v‖ ^ 2 + 2 * u * ⟪w, v⟫_ℝ + t * a1 + u ^ 2 * (‖w‖ ^ 2 + η) +
      2 * u * t * a2 + t ^ 2 / 2 * a3 := by
  have hmain : c * (‖v‖ ^ 2 + u ^ 2) ≤ ‖v‖ ^ 2 + 2 * u * ⟪w, v⟫_ℝ + u ^ 2 * (‖w‖ ^ 2 + η) := by
    have hsq_eq : ‖v‖ ^ 2 + 2 * u * ⟪w, v⟫_ℝ + u ^ 2 * (‖w‖ ^ 2 + η) = ‖v + u • w‖ ^ 2 + η * u ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm v w]
      ring
    rw [hsq_eq]
    have htri : ‖v‖ ^ 2 ≤ 2 * ‖v + u • w‖ ^ 2 + 2 * u ^ 2 * ‖w‖ ^ 2 := by
      have h1 : ‖v‖ ≤ ‖v + u • w‖ + |u| * ‖w‖ := by
        have hv_eq : v = (v + u • w) - u • w := by abel
        calc ‖v‖ = ‖(v + u • w) - u • w‖ := congrArg norm hv_eq
          _ ≤ ‖v + u • w‖ + ‖u • w‖ := norm_sub_le _ _
          _ = ‖v + u • w‖ + |u| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hsq : ‖v‖ ^ 2 ≤ (‖v + u • w‖ + |u| * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖v + u • w‖ - |u| * ‖w‖), sq_abs u]
    have hwsq : ‖w‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have htri2 : (1 / 2 : ℝ) * ‖v‖ ^ 2 - u ^ 2 * M ^ 2 ≤ ‖v + u • w‖ ^ 2 := by nlinarith
    have hstep : θ * ((1 / 2 : ℝ) * ‖v‖ ^ 2 - u ^ 2 * M ^ 2) + η * u ^ 2 ≤
        ‖v + u • w‖ ^ 2 + η * u ^ 2 := by
      have hle1 : θ * ‖v + u • w‖ ^ 2 ≤ ‖v + u • w‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hθ1
      have hle2 : θ * ((1 / 2 : ℝ) * ‖v‖ ^ 2 - u ^ 2 * M ^ 2) ≤ θ * ‖v + u • w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left htri2 hθ0.le
      linarith
    nlinarith [sq_nonneg ‖v‖, sq_nonneg u]
  have ht1 : |t * a1| ≤ δ * M * ‖v‖ ^ 2 := by
    rw [abs_mul]
    calc |t| * |a1| ≤ δ * (M * ‖v‖ ^ 2) := mul_le_mul ht ha1 (abs_nonneg _) hδ0.le
      _ = δ * M * ‖v‖ ^ 2 := by ring
  have ht2 : |2 * u * t * a2| ≤ δ * M * (‖v‖ ^ 2 + u ^ 2) := by
    have h1 : |2 * u * t * a2| = 2 * |u| * |t| * |a2| := by simp [abs_mul]
    rw [h1]
    have h2 : 2 * |u| * |t| * |a2| ≤ 2 * |u| * δ * (M * ‖v‖) := by gcongr
    have h3 : 2 * |u| * ‖v‖ ≤ ‖v‖ ^ 2 + u ^ 2 := by
      nlinarith [sq_nonneg (|u| - ‖v‖), sq_abs u]
    nlinarith [mul_nonneg hδ0.le hM.le]
  have ht3 : |t ^ 2 / 2 * a3| ≤ δ * M * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_pow, abs_two]
    have hsq : |t| ^ 2 ≤ δ := by
      calc |t| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
        _ ≤ δ * 1 := by nlinarith
        _ = δ := mul_one δ
    calc |t| ^ 2 / 2 * |a3| ≤ δ / 2 * (M * ‖v‖ ^ 2) :=
          mul_le_mul (by linarith) ha3 (abs_nonneg _) (by linarith)
      _ ≤ δ * M * ‖v‖ ^ 2 := by nlinarith [mul_nonneg hδ0.le hM.le, sq_nonneg ‖v‖]
  have htot := (abs_add_le (t * a1 + 2 * u * t * a2) (t ^ 2 / 2 * a3)).trans
    (add_le_add (abs_add_le (t * a1) (2 * u * t * a2)) le_rfl)
  have hsum_le : δ * M * ‖v‖ ^ 2 + δ * M * (‖v‖ ^ 2 + u ^ 2) + δ * M * ‖v‖ ^ 2 ≤
      c * (‖v‖ ^ 2 + u ^ 2) := by
    have h1 : δ * M * ‖v‖ ^ 2 + δ * M * (‖v‖ ^ 2 + u ^ 2) + δ * M * ‖v‖ ^ 2 ≤
        (δ * (3 * M)) * (‖v‖ ^ 2 + u ^ 2) := by
      nlinarith [mul_nonneg hδ0.le hM.le, sq_nonneg ‖v‖, sq_nonneg u]
    exact h1.trans (mul_le_mul_of_nonneg_right hδM (by positivity))
  have hrem_neg : -(c * (‖v‖ ^ 2 + u ^ 2)) ≤ t * a1 + 2 * u * t * a2 + t ^ 2 / 2 * a3 :=
    (abs_le.mp (htot.trans (by linarith))).1
  linarith

/-- Helper: 1D second-derivative convexity along a segment for `γ(s) = ‖z(s)‖²/2 + t(s) f1(s) + t(s)²/2 f2(s)`. -/
lemma convexOn_quad_segment {d : ℕ}
    {z₀ v : EuclideanSpace ℝ (Fin (d + 1))} {t₀ u : ℝ}
    {f1 f1' f1'' f2 f2' f2'' : ℝ → ℝ}
    (hf1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f1 (f1' s) s)
    (hf1' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f1' (f1'' s) s)
    (hf2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f2 (f2' s) s)
    (hf2' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f2' (f2'' s) s)
    (hnonneg : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ ‖v‖ ^ 2 + 2 * u * f1' s + (t₀ + s * u) * f1'' s + u ^ 2 * f2 s +
        2 * u * (t₀ + s * u) * f2' s + (t₀ + s * u) ^ 2 / 2 * f2'' s) :
    ConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun s => ‖z₀ + s • v‖ ^ 2 / 2 + (t₀ + s * u) * f1 s + (t₀ + s * u) ^ 2 / 2 * f2 s) := by
  let zp : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun s => z₀ + s • v
  let tp : ℝ → ℝ := fun s => t₀ + s * u
  let γ : ℝ → ℝ := fun s => ‖zp s‖ ^ 2 / 2 + tp s * f1 s + (tp s) ^ 2 / 2 * f2 s
  let γ' : ℝ → ℝ := fun s =>
    ⟪zp s, v⟫_ℝ + (u * f1 s + tp s * f1' s) + (tp s * u * f2 s + (tp s) ^ 2 / 2 * f2' s)
  let γ'' : ℝ → ℝ := fun s =>
    ‖v‖ ^ 2 + 2 * u * f1' s + tp s * f1'' s + u ^ 2 * f2 s +
      2 * u * tp s * f2' s + (tp s) ^ 2 / 2 * f2'' s
  have hzp_d : ∀ s, HasDerivAt zp v s := fun s => by
    have h1 := (hasDerivAt_id s).smul_const v
    have h2 := (hasDerivAt_const s z₀).fun_add h1
    simpa [zp] using h2
  have htp_d : ∀ s, HasDerivAt tp u s := fun s => by
    have h1 := (hasDerivAt_id s).mul_const u
    have h2 := (hasDerivAt_const s t₀).fun_add h1
    simpa [tp] using h2
  have htp2_d : ∀ s, HasDerivAt (fun r => (tp r) ^ 2 / 2) (tp s * u) s := fun s => by
    have h1 := ((htp_d s).fun_mul (htp_d s)).div_const 2
    have hfn : (fun r => tp r * tp r / 2) = (fun r => (tp r) ^ 2 / 2) := by
      ext r; rw [sq]
    have heq : (u * tp s + tp s * u) / 2 = tp s * u := by ring
    rwa [hfn, heq] at h1
  have hγ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' s) s := fun s hs => by
    have hnormsq : HasDerivAt (fun r => ‖zp r‖ ^ 2 / 2) (⟪zp s, v⟫_ℝ) s := by
      have h1 := ((hzp_d s).inner ℝ (hzp_d s)).div_const 2
      have hfn : (fun r => ⟪zp r, zp r⟫_ℝ / 2) = (fun r => ‖zp r‖ ^ 2 / 2) := by
        ext r; rw [real_inner_self_eq_norm_sq]
      have hd_eq : (⟪zp s, v⟫_ℝ + ⟪v, zp s⟫_ℝ) / 2 = ⟪zp s, v⟫_ℝ := by
        rw [real_inner_comm v (zp s)]; ring
      rwa [hfn, hd_eq] at h1
    exact (hnormsq.fun_add ((htp_d s).fun_mul (hf1 s hs))).fun_add ((htp2_d s).fun_mul (hf2 s hs))
  have hγ'_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ' (γ'' s) s := fun s hs => by
    have h1 : HasDerivAt (fun r => ⟪zp r, v⟫_ℝ) (‖v‖ ^ 2) s := by
      have ha := (hzp_d s).inner ℝ (hasDerivAt_const s v)
      have hd_eq : ⟪zp s, 0⟫_ℝ + ⟪v, v⟫_ℝ = ‖v‖ ^ 2 := by
        rw [inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
      rwa [hd_eq] at ha
    have h2 := ((hf1 s hs).const_mul u).fun_add ((htp_d s).fun_mul (hf1' s hs))
    have h3 := (((htp_d s).mul_const u).fun_mul (hf2 s hs)).fun_add ((htp2_d s).fun_mul (hf2' s hs))
    have htot := (h1.fun_add h2).fun_add h3
    have hd_eq : ‖v‖ ^ 2 + (u * f1' s + (u * f1' s + tp s * f1'' s)) +
        (u * u * f2 s + tp s * u * f2' s + (tp s * u * f2' s + tp s ^ 2 / 2 * f2'' s)) = γ'' s := by
      simp only [γ'']; ring
    rwa [hd_eq] at htot
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
    (fun s hs => (hγ_d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hγ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_) (fun s hs => ?_)
  · have hmem : s ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
    have hev : deriv γ =ᶠ[𝓝 s] γ' := by
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with r hr
      exact (hγ_d r (Ioo_subset_Icc_self hr)).deriv
    exact ((hγ'_d s (Ioo_subset_Icc_self hmem)).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
  · have hmem : s ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
    have hev : deriv γ =ᶠ[𝓝 s] γ' := by
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with r hr
      exact (hγ_d r (Ioo_subset_Icc_self hr)).deriv
    change 0 ≤ deriv (deriv γ) s
    rw [hev.deriv_eq, (hγ'_d s (Ioo_subset_Icc_self hmem)).deriv]
    exact hnonneg s hmem

/-- Helper: given uniform derivative bounds `M` on `Ω_ε`, `bblPhi h η` is convex on `Ω_ε × [-δ, δ]`. -/
lemma bblPhi_convex_of_bounds {d : ℕ}
    {a : ℝ} {o : EuclideanSpace ℝ (Fin (d + 1))} {ε : ℝ}
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {η M θ c δ : ℝ}
    (hΩ_sub : omegaEps o a ε ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hH_smooth : ContDiffOn ℝ ∞ (homOneExt h) ({0}ᶜ))
    (hψ₂_smooth : ContDiffOn ℝ ∞ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η) ({0}ᶜ))
    (hH_f1 : ContDiffOn ℝ ∞ (fderiv ℝ (homOneExt h)) ({0}ᶜ))
    (hψ_f1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η)) ({0}ᶜ))
    (hM_pos : 0 < M) (hη : 0 < η) (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1)
    (hθ_bound : θ * M ^ 2 ≤ η / 2) (hc1 : c ≤ θ / 2) (hc2 : c ≤ η / 2)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (hδ_bound : δ * (3 * M) ≤ c)
    (hM₀_le : ∀ z ∈ omegaEps o a ε, ‖gradient (homOneExt h) z‖ ≤ M)
    (hM₁_le : ∀ z ∈ omegaEps o a ε, ‖fderiv ℝ (fderiv ℝ (homOneExt h)) z‖ ≤ M)
    (hM₂_le : ∀ z ∈ omegaEps o a ε, ‖fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η) z‖ ≤ M)
    (hM₃_le : ∀ z ∈ omegaEps o a ε, ‖fderiv ℝ (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η)) z‖ ≤ M) :
    ConvexOn ℝ (omegaEps o a ε ×ˢ Icc (-δ) δ) (fun p => bblPhi h η p.1 p.2) := by
  refine ⟨(omegaEps_convex o a ε).prod (convex_Icc (-δ) δ), fun p₀ hp₀ p₁ hp₁ α β hα hβ hαβ => ?_⟩
  set z₀ := p₀.1; set t₀ := p₀.2
  set v := p₁.1 - p₀.1; set u := p₁.2 - p₀.2
  let zp : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun s => z₀ + s • v
  suffices hseg : ConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun s => ‖z₀ + s • v‖ ^ 2 / 2 + (t₀ + s * u) * homOneExt h (zp s) +
        (t₀ + s * u) ^ 2 / 2 * (‖gradient (homOneExt h) (zp s)‖ ^ 2 + η)) by
    have hres := hseg.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) hα hβ hαβ
    have hpt1 : z₀ + (α * 0 + β * 1) • v = α • p₀.1 + β • p₁.1 := by
      have ha : α = 1 - β := by linarith
      rw [ha]; dsimp only [z₀, v]; simp only [mul_zero, zero_add, mul_one]; module
    have hpt2 : t₀ + (α * 0 + β * 1) * u = α * p₀.2 + β * p₁.2 := by
      have ha : α = 1 - β := by linarith
      rw [ha]; dsimp only [t₀, u]; ring
    have h0 : z₀ + (0 : ℝ) • v = p₀.1 := by simp [z₀]
    have h1 : z₀ + (1 : ℝ) • v = p₁.1 := by dsimp only [z₀, v]; simp
    have ht0 : t₀ + (0 : ℝ) * u = p₀.2 := by simp [t₀]
    have ht1 : t₀ + (1 : ℝ) * u = p₁.2 := by dsimp only [t₀, u]; ring
    simp only [smul_eq_mul, zp] at hres
    rw [hpt1, hpt2, h0, h1, ht0, ht1] at hres
    simpa only [bblPhi, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] using hres
  have hzp_mem : ∀ s ∈ Icc (0 : ℝ) 1, zp s ∈ omegaEps o a ε := fun s hs => by
    have heq : zp s = (1 - s) • p₀.1 + s • p₁.1 := by change p₀.1 + s • (p₁.1 - p₀.1) = _; module
    rw [heq]; exact omegaEps_convex o a ε hp₀.1 hp₁.1 (by linarith [hs.2]) hs.1 (by ring)
  have htp_mem : ∀ s ∈ Icc (0 : ℝ) 1, t₀ + s * u ∈ Icc (-δ) δ := fun s hs => by
    have heq : t₀ + s * u = (1 - s) * p₀.2 + s * p₁.2 := by change p₀.2 + s * (p₁.2 - p₀.2) = _; ring
    rw [heq]; exact convex_Icc (-δ) δ hp₀.2 hp₁.2 (by linarith [hs.2]) hs.1 (by ring)
  have hzp_d : ∀ s, HasDerivAt zp v s := fun s => by
    simpa [zp] using (hasDerivAt_const s z₀).fun_add ((hasDerivAt_id s).smul_const v)
  have hf1_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => homOneExt h (zp s)) (fderiv ℝ (homOneExt h) (zp s) v) s := by
    intro s hs
    have hd := (hH_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (hΩ_sub (hzp_mem s hs)))).differentiableAt (by simp)
    simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt s (hzp_d s)
  have hf1'_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => fderiv ℝ (homOneExt h) (zp s) v)
      ((fderiv ℝ (fderiv ℝ (homOneExt h)) (zp s) v) v) s := by
    intro s hs
    have hd := (hH_f1.contDiffAt (isOpen_compl_singleton.mem_nhds (hΩ_sub (hzp_mem s hs)))).differentiableAt (by simp)
    have h1 := hd.hasFDerivAt.comp_hasDerivAt s (hzp_d s)
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s h1
  have hf2_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => ‖gradient (homOneExt h) (zp s)‖ ^ 2 + η)
      (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η) (zp s) v) s := by
    intro s hs
    have hd := (hψ₂_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (hΩ_sub (hzp_mem s hs)))).differentiableAt (by simp)
    simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt s (hzp_d s)
  have hf2'_d : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η) (zp s) v)
        ((fderiv ℝ (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η)) (zp s) v) v) s := by
    intro s hs
    have hd := (hψ_f1.contDiffAt (isOpen_compl_singleton.mem_nhds (hΩ_sub (hzp_mem s hs)))).differentiableAt (by simp)
    have h1 := hd.hasFDerivAt.comp_hasDerivAt s (hzp_d s)
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s h1
  refine convexOn_quad_segment hf1_d hf1'_d hf2_d hf2'_d (fun s hs => ?_)
  have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hz_mem := hzp_mem s hs_cc
  have hf1'_eq : fderiv ℝ (homOneExt h) (zp s) v = ⟪gradient (homOneExt h) (zp s), v⟫_ℝ := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  have hb1 : |(fderiv ℝ (fderiv ℝ (homOneExt h)) (zp s) v) v| ≤ M * ‖v‖ ^ 2 := by
    calc |(fderiv ℝ (fderiv ℝ (homOneExt h)) (zp s) v) v| = ‖(fderiv ℝ (fderiv ℝ (homOneExt h)) (zp s) v) v‖ := Real.norm_eq_abs _
      _ ≤ ‖fderiv ℝ (fderiv ℝ (homOneExt h)) (zp s) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ (‖fderiv ℝ (fderiv ℝ (homOneExt h)) (zp s)‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
      _ ≤ M * ‖v‖ ^ 2 := by nlinarith [hM₁_le (zp s) hz_mem, sq_nonneg ‖v‖]
  have hb2 : |fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η) (zp s) v| ≤ M * ‖v‖ := by
    calc |fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η) (zp s) v| =
          ‖fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η) (zp s) v‖ := Real.norm_eq_abs _
      _ ≤ ‖fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η) (zp s)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (hM₂_le (zp s) hz_mem) (norm_nonneg v)
  have hb3 : |(fderiv ℝ (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η)) (zp s) v) v| ≤ M * ‖v‖ ^ 2 := by
    calc |(fderiv ℝ (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η)) (zp s) v) v| =
          ‖(fderiv ℝ (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η)) (zp s) v) v‖ := Real.norm_eq_abs _
      _ ≤ ‖fderiv ℝ (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η)) (zp s) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ (‖fderiv ℝ (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η)) (zp s)‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
      _ ≤ M * ‖v‖ ^ 2 := by nlinarith [hM₃_le (zp s) hz_mem, sq_nonneg ‖v‖]
  rw [hf1'_eq]
  exact hessian_quad_nonneg hM_pos hη hθ_pos hθ_le1 hθ_bound hc1 hc2
    hδ_pos hδ_le1 hδ_bound (abs_le.mpr (htp_mem s hs_cc)) (hM₀_le (zp s) hz_mem) hb1 hb2 hb3

/-- Joint convexity of `Φ(z, t)` on `Ω_ε × [-δ, δ]` for small enough `δ > 0`. -/
lemma exists_delta_bblPhi_convex {d : ℕ}
    {a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {ε : ℝ} (_hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ConvexOn ℝ (omegaEps o a ε ×ˢ Icc (-δ) δ) (fun p => bblPhi h η p.1 p.2) := by
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hΩ_sub : omegaEps o a ε ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := fun z hz => by
    have hzn : Real.cos a ≤ ‖z‖ := norm_ge_cos_of_mem_omegaEps ho hz
    intro h0; rw [h0, norm_zero] at hzn; linarith
  have hΩ_comp : IsCompact (omegaEps o a ε) := omegaEps_isCompact o a ε
  have hH_smooth : ContDiffOn ℝ ∞ (homOneExt h) ({0}ᶜ) := contDiffOn_homOneExt hh
  have hψ₂_smooth : ContDiffOn ℝ ∞ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η) ({0}ᶜ) := contDiffOn_psi2 hh η
  have hH_f1 : ContDiffOn ℝ ∞ (fderiv ℝ (homOneExt h)) ({0}ᶜ) :=
    hH_smooth.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
  have hH_f2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (homOneExt h))) ({0}ᶜ) :=
    hH_f1.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
  have hψ_f1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η)) ({0}ᶜ) :=
    hψ₂_smooth.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
  have hψ_f2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (fun z => ‖gradient (homOneExt h) z‖ ^ 2 + η))) ({0}ᶜ) :=
    hψ_f1.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
  have hgrad_cont : ContinuousOn (gradient (homOneExt h)) (omegaEps o a ε) := by
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact (hdual.comp_contDiffOn hH_f1).continuousOn.mono hΩ_sub
  obtain ⟨M₀, hM₀⟩ := exists_norm_bound_on_compact hΩ_comp hgrad_cont
  obtain ⟨M₁, hM₁⟩ := exists_norm_bound_on_compact hΩ_comp (hH_f2.continuousOn.mono hΩ_sub)
  obtain ⟨M₂, hM₂⟩ := exists_norm_bound_on_compact hΩ_comp (hψ_f1.continuousOn.mono hΩ_sub)
  obtain ⟨M₃, hM₃⟩ := exists_norm_bound_on_compact hΩ_comp (hψ_f2.continuousOn.mono hΩ_sub)
  let M := max (max (max (max M₀ M₁) M₂) M₃) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let θ := min 1 (η / (2 * (M ^ 2 + 1)))
  have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos hη (by positivity))
  have hθ_bound : θ * M ^ 2 ≤ η / 2 := by
    have h2 : θ * (2 * (M ^ 2 + 1)) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  let c := min (θ / 2) (η / 2)
  have hc_pos : 0 < c := lt_min (by linarith) (by linarith)
  let δ := min 1 (c / (3 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc_pos (by positivity))
  refine ⟨δ, hδ_pos, bblPhi_convex_of_bounds hΩ_sub hH_smooth hψ₂_smooth hH_f1 hψ_f1
    hM_pos hη hθ_pos (min_le_left _ _) hθ_bound (min_le_left _ _) (min_le_right _ _)
    hδ_pos (min_le_left _ _) ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))
    (fun z hz => (hM₀ z hz).trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)))
    (fun z hz => (hM₁ z hz).trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)))
    (fun z hz => (hM₂ z hz).trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)))
    (fun z hz => (hM₃ z hz).trans (le_trans (le_max_right _ _) (le_max_left _ _)))⟩


/-- Uniform bound on `|derivWithin g (Icc 0 (1 + ε₀)) r|` on `Icc 0 (1 + ε₀)`. -/
lemma exists_bound_derivWithin_g {d : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc 0 (1 + ε₀),
      |derivWithin (fun t => (m t) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)) r| ≤ M := by
  let g : ℝ → ℝ := fun t => (m t) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
  have hm1 : ContDiffOn ℝ 1 m (Icc 0 (1 + ε₀)) := hmSmooth.of_le (by simp)
  have hg1 : ContDiffOn ℝ 1 g (Icc 0 (1 + ε₀)) := by
    intro r hr
    have hpow : ContDiffAt ℝ 1 (fun y : ℝ => y ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (m r) :=
      Real.contDiffAt_rpow_const (Or.inl (hmPos r hr).ne')
    exact hpow.comp_contDiffWithinAt r (hm1 r hr)
  have hud : UniqueDiffOn ℝ (Icc 0 (1 + ε₀)) := uniqueDiffOn_Icc (by linarith)
  have hcont : ContinuousOn (derivWithin g (Icc 0 (1 + ε₀))) (Icc 0 (1 + ε₀)) :=
    hg1.continuousOn_derivWithin hud le_rfl
  obtain ⟨M, hM⟩ := exists_norm_bound_on_compact isCompact_Icc hcont
  refine ⟨max M 0, le_max_right _ _, fun r hr => ?_⟩
  exact (by simpa [Real.norm_eq_abs] using hM r hr : |derivWithin g (Icc 0 (1 + ε₀)) r| ≤ M).trans (le_max_left _ _)

/-- Uniform bounds (independent of `j`) on `regWeight` and `drRegWeight` on `S^d`. -/
lemma exists_uniform_bounds_regWeight {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (hgMono : MonotoneOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀))) :
    ∃ B > 0, ∀ (j : ℕ) (X : EuclideanSpace ℝ (Fin (d + 1))),
      X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) →
      |regWeight E C m j X| ≤ B ∧ |drRegWeight E C m ε₀ j X| ≤ B := by
  let g : ℝ → ℝ := fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
  have hg0 : 0 < g 0 := Real.rpow_pos_of_pos (hmPos 0 ⟨le_rfl, by linarith⟩) _
  obtain ⟨M_dg, hM_dg0, hM_dg⟩ := exists_bound_derivWithin_g (d := d) hε₀ hmSmooth hmPos
  let B₁ := (g 0) ^ (-((d : ℝ) + 1))
  let B₂ := ((d : ℝ) + 1) * ((g 0) ^ (-((d : ℝ) + 1) - 1) * M_dg + (g 0) ^ (-((d : ℝ) + 1)))
  refine ⟨max (max B₁ B₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun j X hX => ?_⟩
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hs0 : 0 ≤ projNorm E X := norm_nonneg _
  have hs1 : projNorm E X ≤ 1 := by simpa [hXn] using projNorm_le_norm_bbl E X
  have hs_mem : projNorm E X ∈ Icc 0 (1 + ε₀) := ⟨hs0, by linarith⟩
  have hgs_ge : g 0 ≤ g (projNorm E X) := hgMono ⟨le_rfl, by linarith⟩ hs_mem hs0
  have hD_nn : 0 ≤ (j : ℝ) * Metric.infDist X C := mul_nonneg (Nat.cast_nonneg j) Metric.infDist_nonneg
  have hbase_ge : g 0 ≤ g (projNorm E X) + (j : ℝ) * Metric.infDist X C := by linarith
  have hbase_pos : 0 < g (projNorm E X) + (j : ℝ) * Metric.infDist X C := by linarith
  have hw_pos : 0 < regWeight E C m j X := regWeight_pos hmPos j (by linarith)
  have hw_le : regWeight E C m j X ≤ B₁ := by
    unfold regWeight
    exact Real.rpow_le_rpow_of_nonpos hg0 hbase_ge (by linarith)
  have hdr_le : |drRegWeight E C m ε₀ j X| ≤ B₂ := by
    unfold drRegWeight
    set u := g (projNorm E X) + (j : ℝ) * Metric.infDist X C
    set c := projNorm E X * derivWithin g (Icc 0 (1 + ε₀)) (projNorm E X)
    set D := (j : ℝ) * Metric.infDist X C
    have hu_ge : g 0 ≤ u := hbase_ge
    have hu_pos : 0 < u := hbase_pos
    have hc_le : |c| ≤ M_dg := by
      rw [abs_mul, abs_of_nonneg hs0]
      calc projNorm E X * |derivWithin g (Icc 0 (1 + ε₀)) (projNorm E X)|
          ≤ 1 * M_dg := mul_le_mul hs1 (hM_dg _ hs_mem) (abs_nonneg _) zero_le_one
        _ = M_dg := one_mul M_dg
    have hp1 : u ^ (-((d : ℝ) + 1) - 1) ≤ (g 0) ^ (-((d : ℝ) + 1) - 1) :=
      Real.rpow_le_rpow_of_nonpos hg0 hu_ge (by linarith)
    have hp2 : u ^ (-((d : ℝ) + 1) - 1) * D ≤ (g 0) ^ (-((d : ℝ) + 1)) := by
      have hgs_pos : 0 < g (projNorm E X) := by linarith
      exact (rpow_sub_one_mul_le hgs_pos hD_nn).trans
        (Real.rpow_le_rpow_of_nonpos hg0 hu_ge (by linarith))
    have hsplit : |(-((d : ℝ) + 1)) * u ^ (-((d : ℝ) + 1) - 1) * (c + D)| =
        ((d : ℝ) + 1) * |u ^ (-((d : ℝ) + 1) - 1) * c + u ^ (-((d : ℝ) + 1) - 1) * D| := by
      rw [mul_assoc, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
      congr 1; ring_nf
    rw [hsplit]
    have htri : |u ^ (-((d : ℝ) + 1) - 1) * c + u ^ (-((d : ℝ) + 1) - 1) * D| ≤
        (g 0) ^ (-((d : ℝ) + 1) - 1) * M_dg + (g 0) ^ (-((d : ℝ) + 1)) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
        exact mul_le_mul hp1 hc_le (abs_nonneg _) (Real.rpow_nonneg hg0.le _)
      · rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) hD_nn)]
        exact hp2
    exact mul_le_mul_of_nonneg_left htri (by positivity)
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos hw_pos]
    exact hw_le.trans ((le_max_left B₁ B₂).trans (le_max_left _ _))
  · exact hdr_le.trans ((le_max_right B₁ B₂).trans (le_max_left _ _))

/-- Uniform radial derivative bound (for fixed `j`) on `S^d × [cos a, 1 + ε]`. -/
lemma exists_ray_deriv_bound_regWeight {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCne : C.Nonempty)
    (hcone : ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → t • z ∈ C)
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    (hε0 : 0 < ε) (hε : ε < ε₀)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (hgMono : MonotoneOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)))
    (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))),
      ∀ r ∈ Icc (Real.cos a) (1 + ε),
        |deriv (fun t => regWeight E C m j (t • X) * t ^ d) r| ≤ M := by
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  let g : ℝ → ℝ := fun t => (m t) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
  have hg0 : 0 < g 0 := Real.rpow_pos_of_pos (hmPos 0 ⟨le_rfl, by linarith⟩) _
  obtain ⟨M_dg, hM_dg0, hM_dg⟩ := exists_bound_derivWithin_g (d := d) (by linarith) hmSmooth hmPos
  obtain ⟨M_dist, hM_dist⟩ := exists_norm_bound_on_compact
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Metric.continuous_infDist_pt C).continuousOn
  let M_d := max M_dist 0
  have hM_d0 : 0 ≤ M_d := le_max_right _ _
  let M := ((d : ℝ) + 1) * (g 0) ^ (-((d : ℝ) + 1) - 1) * (M_dg + (j : ℝ) * M_d) * (1 + ε) ^ d +
    (g 0) ^ (-((d : ℝ) + 1)) * ((d : ℝ) * (1 + ε) ^ (d - 1))
  refine ⟨M, by positivity, fun X hX r hr => ?_⟩
  have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
  have hr0 : 0 < r := lt_of_lt_of_le hcos hr.1
  have hr1 : r < 1 + ε₀ := lt_of_le_of_lt hr.2 (by linarith)
  have hd_at := hasDerivAt_regWeight_ray E hCne hcone (by linarith) hmSmooth hmPos j hX hr0 hr1
  rw [hd_at.deriv]
  set s := projNorm E X
  set D := (j : ℝ) * Metric.infDist X C
  set u := g (r * s) + r * D
  set u' := s * derivWithin g (Icc 0 (1 + ε₀)) (r * s) + D
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs1 : s ≤ 1 := by simpa [s, hXn] using projNorm_le_norm_bbl E X
  have hrs_mem : r * s ∈ Icc 0 (1 + ε₀) := ⟨mul_nonneg hr0.le hs0, by nlinarith [hr.2]⟩
  have hu_ge : g 0 ≤ u := by
    have h1 : g 0 ≤ g (r * s) := hgMono ⟨le_rfl, by linarith⟩ hrs_mem hrs_mem.1
    have h2 : 0 ≤ r * D := mul_nonneg hr0.le (mul_nonneg (Nat.cast_nonneg j) Metric.infDist_nonneg)
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hg0 hu_ge
  have hdist_le : Metric.infDist X C ≤ M_d := by
    have h1 := hM_dist X hX
    rw [Real.norm_of_nonneg Metric.infDist_nonneg] at h1
    exact h1.trans (le_max_left _ _)
  have hu'_le : |u'| ≤ M_dg + (j : ℝ) * M_d := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hs0]
      exact (mul_le_mul hs1 (hM_dg _ hrs_mem) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) Metric.infDist_nonneg)]
      exact mul_le_mul_of_nonneg_left hdist_le (Nat.cast_nonneg j)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h1 : |(-((d : ℝ) + 1)) * u ^ (-((d : ℝ) + 1) - 1) * u' * r ^ d| =
        ((d : ℝ) + 1) * u ^ (-((d : ℝ) + 1) - 1) * |u'| * r ^ d := by
      simp only [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1),
        abs_of_nonneg (Real.rpow_nonneg hu_pos.le _), abs_of_nonneg (pow_nonneg hr0.le d)]
    rw [h1]
    have hp1 : u ^ (-((d : ℝ) + 1) - 1) ≤ (g 0) ^ (-((d : ℝ) + 1) - 1) :=
      Real.rpow_le_rpow_of_nonpos hg0 hu_ge (by linarith)
    have hpow : r ^ d ≤ (1 + ε) ^ d := pow_le_pow_left₀ hr0.le hr.2 d
    gcongr
  · have h2 : |u ^ (-((d : ℝ) + 1)) * ((d : ℝ) * r ^ (d - 1))| =
        u ^ (-((d : ℝ) + 1)) * ((d : ℝ) * r ^ (d - 1)) :=
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
        (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hr0.le _)))
    rw [h2]
    have hp2 : u ^ (-((d : ℝ) + 1)) ≤ (g 0) ^ (-((d : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_nonpos hg0 hu_ge (by linarith)
    have hpow : r ^ (d - 1) ≤ (1 + ε) ^ (d - 1) := pow_le_pow_left₀ hr0.le hr.2 (d - 1)
    gcongr

end BezdekCap
