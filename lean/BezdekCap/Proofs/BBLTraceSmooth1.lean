/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.BBLTracePolar

@[expose] public section

noncomputable section

namespace BezdekCap

open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace ContDiff

/-! ## Section 3: Marginal Integral `G(t)` — Quasiconcavity from `hBBL` and Polar Formula -/

/-- The moving integrand `F(z, t) = w_j(z) * 1_{U}(z, t)`. -/
def bblIntegrand {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) (a ε : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1)))) (m : ℝ → ℝ) (j : ℕ)
    (h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (η δ : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℝ :=
  open Classical in
  if z ∈ omegaEps o a ε ∧ t ∈ Icc (-δ) δ ∧ bblPhi h η z t ≤ 1 / 2 then
    regWeight E C m j z
  else 0

lemma bblIntegrand_nonneg {d : ℕ} {o : EuclideanSpace ℝ (Fin (d + 1))} {a ε ε₀ : ℝ} (hε : ε ≤ ε₀)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℝ → ℝ} (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) (h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (η δ : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    0 ≤ bblIntegrand o a ε E C m j h η δ z t := by
  classical
  unfold bblIntegrand
  split_ifs with hcond
  · exact (regWeight_pos hmPos j (hcond.1.2.trans (by linarith))).le
  · exact le_rfl

lemma bblIntegrand_measurable {d : ℕ} {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hε : ε ≤ ε₀)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h) (η δ t : ℝ) :
    Measurable (fun z => bblIntegrand o a ε E C m j h η δ z t) := by
  classical
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hΩ_sub : omegaEps o a ε ⊆ ({0}ᶜ : Set _) := fun z hz => by
    have hzn := norm_ge_cos_of_mem_omegaEps ho hz
    intro h0; rw [h0, norm_zero] at hzn; linarith
  have hΩ_closed : IsClosed (omegaEps o a ε) := (omegaEps_isCompact o a ε).isClosed
  have hΦ_cont : ContinuousOn (fun z => bblPhi h η z t) (omegaEps o a ε) := by
    have hH := (contDiffOn_homOneExt hh).continuousOn.mono hΩ_sub
    have hψ := (contDiffOn_psi2 hh η).continuousOn.mono hΩ_sub
    have hn : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (d + 1)) => ‖z‖ ^ 2 / 2) (omegaEps o a ε) :=
      ((continuous_norm.pow 2).div_const 2).continuousOn
    exact (hn.add (continuousOn_const.mul hH)).add (continuousOn_const.mul hψ)
  let S : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    {z | z ∈ omegaEps o a ε ∧ t ∈ Icc (-δ) δ ∧ bblPhi h η z t ≤ 1 / 2}
  have hset_closed : IsClosed S := by
    by_cases ht : t ∈ Icc (-δ) δ
    · have heq : S = omegaEps o a ε ∩ {z | bblPhi h η z t ≤ 1 / 2} := by ext z; simp [S, ht]
      rw [heq]
      exact hΦ_cont.preimage_isClosed_of_isClosed hΩ_closed isClosed_Iic
    · have heq : S = ∅ := by ext z; simp [S, ht]
      rw [heq]; exact isClosed_empty
  have hw_cont : ContinuousOn (regWeight E C m j) S :=
    (regWeight_continuousOn hε hmSmooth hmPos j).mono fun _ hz => hz.1
  have heq_ind : (fun z => bblIntegrand o a ε E C m j h η δ z t) = S.indicator (regWeight E C m j) := by
    ext z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact ite_eq_left_iff.mpr fun hne => absurd hz hne
    · rw [indicator_of_notMem hz]
      exact ite_eq_right_iff.mpr fun hmem => absurd hmem hz
  rw [heq_ind]
  exact measurable_indicator_of_continuousOn_isClosed hset_closed hw_cont

lemma bblIntegrand_integrable {d : ℕ} {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hε : ε ≤ ε₀)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h) (η δ t : ℝ) :
    Integrable (fun z => bblIntegrand o a ε E C m j h η δ z t) volume := by
  classical
  have hmeas : AEStronglyMeasurable (fun z => bblIntegrand o a ε E C m j h η δ z t) volume :=
    (bblIntegrand_measurable ho ha0 ha hε E C hmSmooth hmPos j hh η δ t).aestronglyMeasurable
  obtain ⟨M, hM⟩ := exists_norm_bound_on_compact (omegaEps_isCompact o a ε)
    (regWeight_continuousOn hε hmSmooth hmPos j)
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hdom_int : Integrable ((omegaEps o a ε).indicator (fun _ => max M 0)) volume :=
    (integrableOn_const (omegaEps_isCompact o a ε).measure_lt_top.ne).integrable_indicator
      (omegaEps_isCompact o a ε).isClosed.measurableSet
  refine hdom_int.mono' hmeas (Eventually.of_forall fun z => ?_)
  unfold bblIntegrand
  split_ifs with hcond
  · rw [indicator_of_mem hcond.1]
    exact (hM z hcond.1).trans (le_max_left _ _)
  · rw [norm_zero]
    exact indicator_nonneg (fun _ _ => hM_nn) z

/-- Quasiconcavity of `G(t) = ∫ z, F(z, t) ∂volume` from `hBBL`. -/
lemma marginalG_quasiconcave {d : ℕ}
    (hBBL : BorellBrascampLiebMarginal)
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hε : ε ≤ ε₀)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCne : C.Nonempty) (hC : Convex ℝ C)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (hgConv : ConvexOn ℝ (Icc 0 (1 + ε₀)) (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))))
    (hgMono : MonotoneOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)))
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h) {η : ℝ}
    (D : PolarBBLData o a ε h η) :
    ∀ t ∈ Ioc (0 : ℝ) D.δ,
      min (∫ z, bblIntegrand o a ε E C m j h η D.δ z t)
          (∫ z, bblIntegrand o a ε E C m j h η D.δ z (-t)) ≤
        ∫ z, bblIntegrand o a ε E C m j h η D.δ z 0 := by
  classical
  have hqc := hBBL (d + 1) (by omega) D.δ D.hδ_pos
    (bblIntegrand o a ε E C m j h η D.δ)
    (fun z t => bblIntegrand_nonneg hε E C hmPos j h η D.δ z t)
    (fun t _ => bblIntegrand_integrable ho ha0 ha hε E C hmSmooth hmPos j hh η D.δ t)
    (fun z₀ z₁ t₀ t₁ lam ht₀ ht₁ hlam0 hlam1 hpos₀ hpos₁ => ?_)
  · intro t ht
    have h0 : (1 - (1 / 2 : ℝ)) * t + (1 / 2 : ℝ) * (-t) = 0 := by ring
    have hres := hqc t (-t) (1 / 2) ⟨by linarith [ht.1, D.hδ_pos], ht.2⟩
      ⟨by linarith [ht.2], by linarith [ht.1, D.hδ_pos]⟩ (by norm_num) (by norm_num)
    rwa [h0] at hres
  · have hc₀ : z₀ ∈ omegaEps o a ε ∧ t₀ ∈ Icc (-D.δ) D.δ ∧ bblPhi h η z₀ t₀ ≤ 1 / 2 := by
      by_contra hnc
      have h0 : bblIntegrand o a ε E C m j h η D.δ z₀ t₀ = 0 := by simp only [bblIntegrand, hnc, ↓reduceIte]
      linarith
    have hc₁ : z₁ ∈ omegaEps o a ε ∧ t₁ ∈ Icc (-D.δ) D.δ ∧ bblPhi h η z₁ t₁ ≤ 1 / 2 := by
      by_contra hnc
      have h0 : bblIntegrand o a ε E C m j h η D.δ z₁ t₁ = 0 := by simp only [bblIntegrand, hnc, ↓reduceIte]
      linarith
    have h1lam : 0 ≤ 1 - lam := by linarith
    have hz_mem : (1 - lam) • z₀ + lam • z₁ ∈ omegaEps o a ε :=
      omegaEps_convex o a ε hc₀.1 hc₁.1 h1lam hlam0.le (by ring)
    have ht_mem : (1 - lam) * t₀ + lam * t₁ ∈ Icc (-D.δ) D.δ :=
      convex_Icc (-D.δ) D.δ ht₀ ht₁ h1lam hlam0.le (by ring)
    have hphi_le : bblPhi h η ((1 - lam) • z₀ + lam • z₁) ((1 - lam) * t₀ + lam * t₁) ≤ 1 / 2 := by
      have hp0 : (z₀, t₀) ∈ omegaEps o a ε ×ˢ Icc (-D.δ) D.δ := ⟨hc₀.1, hc₀.2.1⟩
      have hp1 : (z₁, t₁) ∈ omegaEps o a ε ×ˢ Icc (-D.δ) D.δ := ⟨hc₁.1, hc₁.2.1⟩
      have hc := D.hconv.2 hp0 hp1 h1lam hlam0.le (by ring)
      simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hc
      nlinarith [hc₀.2.2, hc₁.2.2]
    have hcond_comb : (1 - lam) • z₀ + lam • z₁ ∈ omegaEps o a ε ∧
        (1 - lam) * t₀ + lam * t₁ ∈ Icc (-D.δ) D.δ ∧
        bblPhi h η ((1 - lam) • z₀ + lam • z₁) ((1 - lam) * t₀ + lam * t₁) ≤ 1 / 2 :=
      ⟨hz_mem, ht_mem, hphi_le⟩
    have hval0 : bblIntegrand o a ε E C m j h η D.δ z₀ t₀ = regWeight E C m j z₀ := by simp only [bblIntegrand, hc₀, and_self, ↓reduceIte]
    have hval1 : bblIntegrand o a ε E C m j h η D.δ z₁ t₁ = regWeight E C m j z₁ := by simp only [bblIntegrand, hc₁, and_self, ↓reduceIte]
    have hvalc : bblIntegrand o a ε E C m j h η D.δ ((1 - lam) • z₀ + lam • z₁) ((1 - lam) * t₀ + lam * t₁) =
        regWeight E C m j ((1 - lam) • z₀ + lam • z₁) := by simp only [bblIntegrand, hcond_comb, and_self, ↓reduceIte]
    rw [hval0, hval1, hvalc]
    have hw_conv := (regWeight_neg_inv_convexOn (E := E) hε hCne hC hmPos hgConv hgMono j).2
      hc₀.1 hc₁.1 h1lam hlam0.le (by ring)
    simp only [smul_eq_mul] at hw_conv
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hpos_lhs : 0 < regWeight E C m j ((1 - lam) • z₀ + lam • z₁) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) :=
      Real.rpow_pos_of_pos (regWeight_pos hmPos j (hz_mem.2.trans (by linarith))) _
    have hrp := Real.rpow_le_rpow_of_nonpos hpos_lhs hw_conv (by linarith : -((d : ℝ) + 1) ≤ 0)
    have hcancel : (regWeight E C m j ((1 - lam) • z₀ + lam • z₁) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) ^
        (-((d : ℝ) + 1)) = regWeight E C m j ((1 - lam) • z₀ + lam • z₁) := by
      rw [← Real.rpow_mul (regWeight_pos hmPos j (hz_mem.2.trans (by linarith))).le]
      have hN : ((d : ℝ) + 1) ≠ 0 := by positivity
      have hexp : -(1 : ℝ) / ((d : ℝ) + 1) * -((d : ℝ) + 1) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    rwa [hcancel] at hrp

/-- Continuity of `(ξ, r, ρ) ↦ r • polarPt o ξ ρ`. -/
lemma continuous_polar_smul_triple {d : ℕ} (o : EuclideanSpace ℝ (Fin (d + 1))) :
    Continuous (fun q : (Metric.sphere (0 : orthoSubspace o) 1 × ℝ) × ℝ =>
      q.1.2 • polarPt o q.1.1 q.2) :=
  (continuous_snd.comp continuous_fst).smul
    ((continuous_polarPt o).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

/-- Exact polar formula for `G(t) = ∫ z, bblIntegrand ... z t ∂volume`. -/
lemma marginalG_polar_eq {d : ℕ} (hd : 1 ≤ d)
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
    {t : ℝ} (ht : t ∈ Icc (-D.δ) D.δ) :
    ∫ z, bblIntegrand o a ε E C m j h η D.δ z t =
      ∫ ξ, (∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t),
        (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))
        ∂(subspaceVolume (orthoSubspace o)).toSphere := by
  classical
  let μ := (subspaceVolume (orthoSubspace o)).toSphere
  have : (subspaceVolume (orthoSubspace o)).IsAddHaarMeasure :=
    subspaceVolume_isAddHaarMeasure (orthoSubspace o)
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hF_meas := bblIntegrand_measurable ho ha0 ha hε E C hmSmooth hmPos j hh η D.δ t
  have hF_int := bblIntegrand_integrable ho ha0 ha hε E C hmSmooth hmPos j hh η D.δ t
  have hLHS : ∫ z, bblIntegrand o a ε E C m j h η D.δ z t =
      (∫⁻ z, ENNReal.ofReal (bblIntegrand o a ε E C m j h η D.δ z t) ∂volume).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => bblIntegrand_nonneg hε E C hmPos j h η D.δ z t)
      hF_int.aestronglyMeasurable
  have hpol := lintegral_euclidean_polar hd o ho (ENNReal.continuous_ofReal.measurable.comp hF_meas)
  have hinner_ξ : ∀ ξ : Metric.sphere (0 : orthoSubspace o) 1,
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
          ENNReal.ofReal (bblIntegrand o a ε E C m j h η D.δ (r • polarPt o ξ ρ) t) ∂volume ∂volume =
      ENNReal.ofReal (∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t),
        (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) := by
    intro ξ
    have hspec := rhoRoot_spec ha0 ha ho D ξ ht
    set ρ_max := rhoRoot ha0 ha ho D ξ t
    have hmeas_2d : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.1 ^ d * Real.sin p.2 ^ (d - 1)) *
          ENNReal.ofReal (bblIntegrand o a ε E C m j h η D.δ (p.1 • polarPt o ξ p.2) t)) := by
      have hp1 : Measurable (fun p : ℝ × ℝ => p.1 ^ d * Real.sin p.2 ^ (d - 1)) :=
        (measurable_fst.pow_const d).mul ((Real.continuous_sin.measurable.comp measurable_snd).pow_const (d - 1))
      have hp2 : Measurable (fun p : ℝ × ℝ => p.1 • polarPt o ξ p.2) :=
        measurable_fst.smul (((continuous_polarPt o).comp (continuous_const.prodMk continuous_id)).measurable.comp measurable_snd)
      exact (ENNReal.continuous_ofReal.measurable.comp hp1).mul
        (ENNReal.continuous_ofReal.measurable.comp (hF_meas.comp hp2))
    rw [lintegral_lintegral_swap hmeas_2d.aemeasurable]
    have hfor_ρ : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi, ρ ≠ ρ_max →
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
            ENNReal.ofReal (bblIntegrand o a ε E C m j h η D.δ (r • polarPt o ξ ρ) t) ∂volume =
        (Ioo (0 : ℝ) ρ_max).indicator (fun ρ => ENNReal.ofReal
          ((∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))) ρ := by
      intro ρ hρ hρ_ne
      set X := polarPt o ξ ρ
      have hX_mem : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))) := polarPt_mem_unitSphere ho ξ ρ
      have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX_mem
      have hsin_pos : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ.1 hρ.2
      by_cases hρ_lt : ρ < ρ_max
      · have hρ_lt_half : ρ < Real.pi / 2 := hρ_lt.trans hspec.1.2
        have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ_lt_half⟩
        have hρ_in : ρ ∈ Ioo (0 : ℝ) ρ_max := ⟨hρ.1, hρ_lt⟩
        rw [indicator_of_mem hρ_in]
        set L := Real.cos a / Real.cos ρ
        set U := radialRoot h η X t
        have hL_pos : 0 < L := div_pos hcos hcos_ρ
        have hL_le_U : L ≤ U := (rhoRoot_le_iff ha0 ha ho D ξ ht ⟨hρ.1, hρ_lt_half⟩).mpr hρ_lt.le
        have hU_lt : U < 1 + ε := (D.hr_hi X hX_mem t ht).trans (by linarith)
        have hchar : ∀ r ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
              ENNReal.ofReal (bblIntegrand o a ε E C m j h η D.δ (r • X) t) =
            (Icc L U).indicator (fun r =>
              ENNReal.ofReal (regWeight E C m j (r • X) * r ^ d * Real.sin ρ ^ (d - 1))) r := by
          intro r hr
          have hr_pos : 0 < r := hr
          have hmem_iff : (r • X ∈ omegaEps o a ε ∧ t ∈ Icc (-D.δ) D.δ ∧ bblPhi h η (r • X) t ≤ 1 / 2) ↔
              r ∈ Icc L U := by
            have hnorm_rX : ‖r • X‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hXn, mul_one]
            have hinner_rX : ⟪r • X, o⟫_ℝ = r * Real.cos ρ := by
              rw [inner_smul_left, inner_polarPt_o ho ξ ρ]; simp
            constructor
            · rintro ⟨⟨h1, _⟩, _, hphi⟩
              rw [hinner_rX] at h1
              have hL_le : L ≤ r := (div_le_iff₀ hcos_ρ).mpr (by linarith)
              have hr_ge_cos : Real.cos a ≤ r := by
                have hcos_le1 : Real.cos ρ ≤ 1 := Real.cos_le_one ρ
                calc Real.cos a = Real.cos a / 1 := (div_one _).symm
                  _ ≤ Real.cos a / Real.cos ρ := div_le_div_of_nonneg_left hcos.le hcos_ρ hcos_le1
                  _ ≤ r := hL_le
              have hpos_rt : 0 ≤ r + t * h X := by linarith [D.hrpos X hX_mem t ht r hr_ge_cos]
              have hdisc : 0 ≤ 1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η) := by
                linarith [D.hdisc X hX_mem t ht]
              exact ⟨hL_le, (bblPhi_ray_le_half_iff hh η hr_pos hX_mem hpos_rt hdisc).mp hphi⟩
            · rintro ⟨hL_le, hr_le⟩
              have hr_ge_cos : Real.cos a ≤ r := by
                have hcos_le1 : Real.cos ρ ≤ 1 := Real.cos_le_one ρ
                calc Real.cos a = Real.cos a / 1 := (div_one _).symm
                  _ ≤ Real.cos a / Real.cos ρ := div_le_div_of_nonneg_left hcos.le hcos_ρ hcos_le1
                  _ ≤ r := hL_le
              have hpos_rt : 0 ≤ r + t * h X := by linarith [D.hrpos X hX_mem t ht r hr_ge_cos]
              have hdisc : 0 ≤ 1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η) := by
                linarith [D.hdisc X hX_mem t ht]
              refine ⟨⟨?_, ?_⟩, ht, (bblPhi_ray_le_half_iff hh η hr_pos hX_mem hpos_rt hdisc).mpr hr_le⟩
              · rw [hinner_rX]; exact (div_le_iff₀ hcos_ρ).mp hL_le
              · rw [hnorm_rX]; linarith
          by_cases hr_cc : r ∈ Icc L U
          · have hc := hmem_iff.mpr hr_cc
            have hval : bblIntegrand o a ε E C m j h η D.δ (r • X) t = regWeight E C m j (r • X) := by simp only [bblIntegrand, hc, and_self, ↓reduceIte]
            rw [hval, indicator_of_mem hr_cc,
              ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr_pos.le d) (pow_nonneg hsin_pos.le _))]
            congr 1; ring
          · have hnc : ¬ (r • X ∈ omegaEps o a ε ∧ t ∈ Icc (-D.δ) D.δ ∧ bblPhi h η (r • X) t ≤ 1 / 2) :=
              fun hc => hr_cc (hmem_iff.mp hc)
            have hval : bblIntegrand o a ε E C m j h η D.δ (r • X) t = 0 := by simp only [bblIntegrand, hnc, ↓reduceIte]
            rw [hval, indicator_of_notMem hr_cc, ENNReal.ofReal_zero, mul_zero]
        have hLU_pos : Icc L U ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hL_pos hr.1
        rw [setLIntegral_congr_fun measurableSet_Ioi hchar, lintegral_indicator measurableSet_Icc,
          Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hLU_pos]
        have hcont_r : ContinuousOn (fun r => regWeight E C m j (r • X) * r ^ d * Real.sin ρ ^ (d - 1)) (Icc L U) := by
          have hmaps : MapsTo (fun r : ℝ => r • X) (Icc L U) (Metric.closedBall 0 (1 + ε)) := fun r hr => by
            have hr_pos : 0 < r := lt_of_lt_of_le hL_pos hr.1
            simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le, hXn, mul_one]
            linarith [hr.2]
          have hw_c := (regWeight_continuousOn_closedBall (E := E) (C := C) hε hmSmooth hmPos j).comp
            (continuous_id.smul continuous_const).continuousOn hmaps
          exact (hw_c.mul (continuous_pow d).continuousOn).mul continuousOn_const
        have hnn_r : ∀ r ∈ Icc L U, 0 ≤ regWeight E C m j (r • X) * r ^ d * Real.sin ρ ^ (d - 1) := fun r hr => by
          have hr_pos : 0 < r := lt_of_lt_of_le hL_pos hr.1
          have hr_norm : ‖r • X‖ ≤ 1 + ε₀ := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hXn, mul_one]; linarith [hr.2]
          exact mul_nonneg (mul_nonneg (regWeight_pos hmPos j hr_norm).le (pow_nonneg hr_pos.le d))
            (pow_nonneg hsin_pos.le _)
        rw [← ofReal_integral_eq_lintegral_ofReal hcont_r.integrableOn_Icc
          ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hnn_r)),
          Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hL_le_U,
          intervalIntegral.integral_mul_const]
      · have hρ_gt : ρ_max < ρ := lt_of_le_of_ne (not_lt.mp hρ_lt) (Ne.symm hρ_ne)
        have hnot_in : ρ ∉ Ioo (0 : ℝ) ρ_max := fun hm => not_lt.mpr hρ_gt.le hm.2
        rw [indicator_of_notMem hnot_in]
        have hzero : ∀ r ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
              ENNReal.ofReal (bblIntegrand o a ε E C m j h η D.δ (r • X) t) = 0 := by
          intro r hr
          have hr_pos : 0 < r := hr
          have hnc : ¬ (r • X ∈ omegaEps o a ε ∧ t ∈ Icc (-D.δ) D.δ ∧ bblPhi h η (r • X) t ≤ 1 / 2) := by
            rintro ⟨⟨h1, _⟩, _, hphi⟩
            rw [inner_smul_left, inner_polarPt_o ho ξ ρ] at h1; simp at h1
            by_cases hρ_half : ρ < Real.pi / 2
            · have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ_half⟩
              have hL_le : Real.cos a / Real.cos ρ ≤ r := (div_le_iff₀ hcos_ρ).mpr (by linarith)
              have hr_ge_cos : Real.cos a ≤ r := by
                have hcos_le1 : Real.cos ρ ≤ 1 := Real.cos_le_one ρ
                calc Real.cos a = Real.cos a / 1 := (div_one _).symm
                  _ ≤ Real.cos a / Real.cos ρ := div_le_div_of_nonneg_left hcos.le hcos_ρ hcos_le1
                  _ ≤ r := hL_le
              have hpos_rt : 0 ≤ r + t * h X := by linarith [D.hrpos X hX_mem t ht r hr_ge_cos]
              have hdisc : 0 ≤ 1 - t ^ 2 * (‖sphericalGrad h X‖ ^ 2 + η) := by
                linarith [D.hdisc X hX_mem t ht]
              have hr_le : r ≤ radialRoot h η X t :=
                (bblPhi_ray_le_half_iff hh η hr_pos hX_mem hpos_rt hdisc).mp hphi
              have hρ_le := (rhoRoot_le_iff ha0 ha ho D ξ ht ⟨hρ.1, hρ_half⟩).mp (hL_le.trans hr_le)
              linarith
            · have hcos_le0 : Real.cos ρ ≤ 0 :=
                Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hρ_half) (by linarith [hρ.2])
              nlinarith
          have hval : bblIntegrand o a ε E C m j h η D.δ (r • X) t = 0 := by simp only [bblIntegrand, hnc, ↓reduceIte]
          rw [hval, ENNReal.ofReal_zero, mul_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
    have hae_ρ : ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
            ENNReal.ofReal (bblIntegrand o a ε E C m j h η D.δ (r • polarPt o ξ ρ) t) ∂volume =
        (Ioo (0 : ℝ) ρ_max).indicator (fun ρ => ENNReal.ofReal
          ((∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))) ρ := by
      have hne_ae : ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), ρ ≠ ρ_max :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_ae] with ρ hρ hne
      exact hfor_ρ ρ hρ hne
    rw [lintegral_congr_ae hae_ρ, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right (by linarith [hspec.1.2]))]
    have hcont_Ψ : ContinuousOn (fun ρ =>
        (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))
        (Icc 0 ρ_max) := by
      have hS_sub : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ ({0}ᶜ : Set _) := fun X hX => by
        have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
        intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
      have hgrad_cont : ContinuousOn (sphericalGrad h) ({0}ᶜ) := by
        have hfd := (contDiffOn_radialZeroExt hh).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
        have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
        exact (hdual.comp_contDiffOn hfd).continuousOn
      have hL_cont : ContinuousOn (fun ρ => Real.cos a / Real.cos ρ) (Icc 0 ρ_max) :=
        continuousOn_const.div Real.continuous_cos.continuousOn fun ρ hρ =>
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ.2.trans_lt hspec.1.2⟩).ne'
      have hU_cont : ContinuousOn (fun ρ => radialRoot h η (polarPt o ξ ρ) t) (Icc 0 ρ_max) := by
        have hp : Continuous (fun ρ => polarPt o ξ ρ) :=
          (continuous_polarPt o).comp (continuous_const.prodMk continuous_id)
        have h1 := hh.continuous.comp hp
        have h2 : Continuous (fun ρ => ‖sphericalGrad h (polarPt o ξ ρ)‖ ^ 2 + η) :=
          ((hgrad_cont.comp_continuous hp (fun ρ => hS_sub (polarPt_mem_unitSphere ho ξ ρ))).norm.pow 2).add continuous_const
        exact ((continuous_const.mul h1).add (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul h2)))).continuousOn
      have heq_on : EqOn (fun ρ =>
          ∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d)
          (fun ρ => (radialRoot h η (polarPt o ξ ρ) t - Real.cos a / Real.cos ρ) *
            ∫ u in (0 : ℝ)..1,
              regWeight E C m j
                (((radialRoot h η (polarPt o ξ ρ) t - Real.cos a / Real.cos ρ) * u +
                  Real.cos a / Real.cos ρ) • polarPt o ξ ρ) *
                ((radialRoot h η (polarPt o ξ ρ) t - Real.cos a / Real.cos ρ) * u +
                  Real.cos a / Real.cos ρ) ^ d) (Icc 0 ρ_max) := fun ρ _ => by
        have hsm := intervalIntegral.smul_integral_comp_mul_add
          (f := fun r => regWeight E C m j (r • polarPt o ξ ρ) * r ^ d)
          (a := (0 : ℝ)) (b := 1)
          (radialRoot h η (polarPt o ξ ρ) t - Real.cos a / Real.cos ρ)
          (Real.cos a / Real.cos ρ)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hsm
        exact hsm.symm
      have hcont_inner : ContinuousOn (fun ρ =>
          ∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) (Icc 0 ρ_max) := by
        refine ContinuousOn.congr ?_ heq_on
        have hbase_cont : ContinuousOn (fun p : ℝ × ℝ =>
            regWeight E C m j
              (((radialRoot h η (polarPt o ξ p.1) t - Real.cos a / Real.cos p.1) * p.2 +
                Real.cos a / Real.cos p.1) • polarPt o ξ p.1) *
              ((radialRoot h η (polarPt o ξ p.1) t - Real.cos a / Real.cos p.1) * p.2 +
                Real.cos a / Real.cos p.1) ^ d)
            (Icc 0 ρ_max ×ˢ Icc (0 : ℝ) 1) := by
          have hr_map_cont : ContinuousOn (fun p : ℝ × ℝ =>
              (radialRoot h η (polarPt o ξ p.1) t - Real.cos a / Real.cos p.1) * p.2 +
                Real.cos a / Real.cos p.1) (Icc 0 ρ_max ×ˢ Icc (0 : ℝ) 1) :=
            (((hU_cont.comp continuousOn_fst mapsTo_fst_prod).sub
              (hL_cont.comp continuousOn_fst mapsTo_fst_prod)).mul continuousOn_snd).add
              (hL_cont.comp continuousOn_fst mapsTo_fst_prod)
          have hpt_cont : ContinuousOn (fun p : ℝ × ℝ =>
              ((radialRoot h η (polarPt o ξ p.1) t - Real.cos a / Real.cos p.1) * p.2 +
                Real.cos a / Real.cos p.1) • polarPt o ξ p.1)
              (Icc 0 ρ_max ×ˢ Icc (0 : ℝ) 1) :=
            hr_map_cont.smul (((continuous_polarPt o).comp (continuous_const.prodMk continuous_id)).continuousOn.comp
              continuousOn_fst mapsTo_fst_prod)
          have hmaps_B : MapsTo (fun p : ℝ × ℝ =>
              ((radialRoot h η (polarPt o ξ p.1) t - Real.cos a / Real.cos p.1) * p.2 +
                Real.cos a / Real.cos p.1) • polarPt o ξ p.1)
              (Icc 0 ρ_max ×ˢ Icc (0 : ℝ) 1) (Metric.closedBall 0 (1 + ε)) := by
            rintro ⟨ρ, u⟩ ⟨hρ, hu⟩
            have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ.2.trans_lt hspec.1.2⟩
            have hL_le_U : Real.cos a / Real.cos ρ ≤ radialRoot h η (polarPt o ξ ρ) t := by
              by_cases hρ0 : ρ = 0
              · rw [hρ0]; simp only [Real.cos_zero, div_one]
                have hcos_lt1 : Real.cos a < 1 := by
                  have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ha0.le, by linarith⟩ ha0
                  simpa [Real.cos_zero] using this
                linarith [D.hr_lo (polarPt o ξ 0) (polarPt_mem_unitSphere ho ξ 0) t ht]
              · exact (rhoRoot_le_iff ha0 ha ho D ξ ht
                  ⟨lt_of_le_of_ne hρ.1 (Ne.symm hρ0), hρ.2.trans_lt hspec.1.2⟩).mpr hρ.2
            have hr_pos : 0 < (radialRoot h η (polarPt o ξ ρ) t - Real.cos a / Real.cos ρ) * u + Real.cos a / Real.cos ρ :=
              lt_of_lt_of_le (div_pos hcos hcos_ρ) (by nlinarith [hu.1])
            have hr_le_U : (radialRoot h η (polarPt o ξ ρ) t - Real.cos a / Real.cos ρ) * u + Real.cos a / Real.cos ρ ≤
                radialRoot h η (polarPt o ξ ρ) t := by nlinarith [hu.2]
            have hXn : ‖polarPt o ξ ρ‖ = 1 := by simpa [unitSphere] using polarPt_mem_unitSphere ho ξ ρ
            simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le, hXn, mul_one]
            linarith [D.hr_hi (polarPt o ξ ρ) (polarPt_mem_unitSphere ho ξ ρ) t ht]
          exact ((regWeight_continuousOn_closedBall hε hmSmooth hmPos j).comp hpt_cont hmaps_B).mul
            (hr_map_cont.pow d)
        have hint_cont : ContinuousOn (fun ρ => ∫ u in (0 : ℝ)..1,
            regWeight E C m j
              (((radialRoot h η (polarPt o ξ ρ) t - Real.cos a / Real.cos ρ) * u +
                Real.cos a / Real.cos ρ) • polarPt o ξ ρ) *
              ((radialRoot h η (polarPt o ξ ρ) t - Real.cos a / Real.cos ρ) * u +
                Real.cos a / Real.cos ρ) ^ d) (Icc 0 ρ_max) :=
          continuousOn_intervalIntegral_01 hbase_cont
        exact (hU_cont.sub hL_cont).mul hint_cont
      exact hcont_inner.mul (Real.continuous_sin.pow (d - 1)).continuousOn
    have hnn_Ψ : ∀ ρ ∈ Ioo (0 : ℝ) ρ_max,
        0 ≤ (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1) := fun ρ hρ => by
      have hρ_lt_half : ρ < Real.pi / 2 := hρ.2.trans hspec.1.2
      have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ_lt_half⟩
      have hL_le_U := (rhoRoot_le_iff ha0 ha ho D ξ ht ⟨hρ.1, hρ_lt_half⟩).mpr hρ.2.le
      refine mul_nonneg (intervalIntegral.integral_nonneg hL_le_U fun r hr => ?_)
        (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi hρ.1 (by linarith [hρ_lt_half])).le _)
      have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hcos hcos_ρ) hr.1
      have hXn : ‖polarPt o ξ ρ‖ = 1 := by simpa [unitSphere] using polarPt_mem_unitSphere ho ξ ρ
      have hr_norm : ‖r • polarPt o ξ ρ‖ ≤ 1 + ε₀ := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hXn, mul_one]
        linarith [hr.2, D.hr_hi (polarPt o ξ ρ) (polarPt_mem_unitSphere ho ξ ρ) t ht]
      exact mul_nonneg (regWeight_pos hmPos j hr_norm).le (pow_nonneg hr_pos.le d)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_Ψ.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn_Ψ)),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [hspec.1.1])]
  have hpol' : (∫⁻ z, ENNReal.ofReal (bblIntegrand o a ε E C m j h η D.δ z t) ∂volume) =
      ∫⁻ ξ, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
          (ENNReal.ofReal ∘ fun z => bblIntegrand o a ε E C m j h η D.δ z t)
            (r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1)))))
        ∂volume ∂volume ∂(subspaceVolume (orthoSubspace o)).toSphere := hpol
  rw [hLHS, hpol']
  have hinner_ξ' : ∀ ξ : Metric.sphere (0 : orthoSubspace o) 1,
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
          (ENNReal.ofReal ∘ fun z => bblIntegrand o a ε E C m j h η D.δ z t)
            (r • (Real.cos ρ • o + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))))) ∂volume ∂volume =
      ENNReal.ofReal (∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t),
        (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) :=
    fun ξ => hinner_ξ ξ
  simp_rw [hinner_ξ']
  have houter_nn : ∀ ξ : Metric.sphere (0 : orthoSubspace o) 1,
      0 ≤ ∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t),
        (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1) := fun ξ => by
    have hspec := rhoRoot_spec ha0 ha ho D ξ ht
    refine intervalIntegral.integral_nonneg (by linarith [hspec.1.1]) fun ρ hρ => ?_
    have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ.2.trans_lt hspec.1.2⟩
    have hL_le_U : Real.cos a / Real.cos ρ ≤ radialRoot h η (polarPt o ξ ρ) t := by
      by_cases hρ0 : ρ = 0
      · rw [hρ0]; simp only [Real.cos_zero, div_one]
        have hcos_lt1 : Real.cos a < 1 := by
          have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ha0.le, by linarith⟩ ha0
          simpa [Real.cos_zero] using this
        linarith [D.hr_lo (polarPt o ξ 0) (polarPt_mem_unitSphere ho ξ 0) t ht]
      · exact (rhoRoot_le_iff ha0 ha ho D ξ ht
          ⟨lt_of_le_of_ne hρ.1 (Ne.symm hρ0), hρ.2.trans_lt hspec.1.2⟩).mpr hρ.2
    refine mul_nonneg (intervalIntegral.integral_nonneg hL_le_U fun r hr => ?_)
      (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hρ.1, by linarith [hρ.2, hspec.1.2]⟩) _)
    have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hcos hcos_ρ) hr.1
    have hXn : ‖polarPt o ξ ρ‖ = 1 := by simpa [unitSphere] using polarPt_mem_unitSphere ho ξ ρ
    have hr_norm : ‖r • polarPt o ξ ρ‖ ≤ 1 + ε₀ := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hXn, mul_one]
      linarith [hr.2, D.hr_hi (polarPt o ξ ρ) (polarPt_mem_unitSphere ho ξ ρ) t ht]
    exact mul_nonneg (regWeight_pos hmPos j hr_norm).le (pow_nonneg hr_pos.le d)
  have houter_int : Integrable (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
      ∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t),
        (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) μ := by
    have hmeas_enn : Measurable (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
        ENNReal.ofReal (∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t),
          (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))) := by
      have hmeas_pol : Measurable (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
          ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal (r ^ d * Real.sin ρ ^ (d - 1)) *
              ENNReal.ofReal (bblIntegrand o a ε E C m j h η D.δ (r • polarPt o ξ ρ) t) ∂volume ∂volume) := by
        have hm3 : Measurable (fun q : (Metric.sphere (0 : orthoSubspace o) 1 × ℝ) × ℝ =>
            ENNReal.ofReal (q.1.2 ^ d * Real.sin q.2 ^ (d - 1)) *
              ENNReal.ofReal (bblIntegrand o a ε E C m j h η D.δ (q.1.2 • polarPt o q.1.1 q.2) t)) := by
          have hp1 : Measurable (fun q : (Metric.sphere (0 : orthoSubspace o) 1 × ℝ) × ℝ =>
              q.1.2 ^ d * Real.sin q.2 ^ (d - 1)) :=
            ((measurable_snd.comp measurable_fst).pow_const d).mul
              ((Real.continuous_sin.measurable.comp measurable_snd).pow_const (d - 1))
          have hp2 : Measurable (fun q : (Metric.sphere (0 : orthoSubspace o) 1 × ℝ) × ℝ =>
              q.1.2 • polarPt o q.1.1 q.2) := (continuous_polar_smul_triple o).measurable
          exact (ENNReal.continuous_ofReal.measurable.comp hp1).mul
            (ENNReal.continuous_ofReal.measurable.comp (hF_meas.comp hp2))
        exact (hm3.lintegral_prod_right').lintegral_prod_right'
      simpa only [hinner_ξ] using hmeas_pol
    have hmeas_real : Measurable (fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
        ∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t),
          (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) := by
      have h1 := ENNReal.measurable_toReal.comp hmeas_enn
      have heq : (ENNReal.toReal ∘ fun ξ : Metric.sphere (0 : orthoSubspace o) 1 =>
          ENNReal.ofReal (∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t),
            (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
              regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1))) =
          (fun ξ => ∫ ρ in (0 : ℝ)..(rhoRoot ha0 ha ho D ξ t),
            (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
              regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) := by
        ext ξ; exact ENNReal.toReal_ofReal (houter_nn ξ)
      rwa [heq] at h1
    obtain ⟨Mw, hMw⟩ := exists_norm_bound_on_compact (isCompact_closedBall 0 (1 + ε))
      (regWeight_continuousOn_closedBall (E := E) (C := C) hε hmSmooth hmPos j)
    let B := (Real.pi / 2) * ((1 + ε) * (max Mw 0 * (1 + ε) ^ d))
    refine Integrable.mono' (integrable_const B) hmeas_real.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (houter_nn ξ)]
    have hspec := rhoRoot_spec ha0 ha ho D ξ ht
    have hbound_ρ : ∀ ρ ∈ Icc (0 : ℝ) (rhoRoot ha0 ha ho D ξ t),
        (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1) ≤
        (1 + ε) * (max Mw 0 * (1 + ε) ^ d) := fun ρ hρ => by
      have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ.2.trans_lt hspec.1.2⟩
      have hL_le_U : Real.cos a / Real.cos ρ ≤ radialRoot h η (polarPt o ξ ρ) t := by
        by_cases hρ0 : ρ = 0
        · rw [hρ0]; simp only [Real.cos_zero, div_one]
          have hcos_lt1 : Real.cos a < 1 := by
            have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ha0.le, by linarith⟩ ha0
            simpa [Real.cos_zero] using this
          linarith [D.hr_lo (polarPt o ξ 0) (polarPt_mem_unitSphere ho ξ 0) t ht]
        · exact (rhoRoot_le_iff ha0 ha ho D ξ ht
            ⟨lt_of_le_of_ne hρ.1 (Ne.symm hρ0), hρ.2.trans_lt hspec.1.2⟩).mpr hρ.2
      have hsin_le1 : Real.sin ρ ^ (d - 1) ≤ 1 :=
        pow_le_one₀ (Real.sin_nonneg_of_mem_Icc ⟨hρ.1, by linarith [hρ.2, hspec.1.2]⟩) (Real.sin_le_one ρ)
      have hU_le : radialRoot h η (polarPt o ξ ρ) t ≤ 1 + ε :=
        (D.hr_hi _ (polarPt_mem_unitSphere ho ξ ρ) t ht).le.trans (by linarith)
      have hint_le : ∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d ≤ (1 + ε) * (max Mw 0 * (1 + ε) ^ d) := by
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := max Mw 0 * (1 + ε) ^ d)
          (f := fun r => regWeight E C m j (r • polarPt o ξ ρ) * r ^ d)
          (a := Real.cos a / Real.cos ρ) (b := radialRoot h η (polarPt o ξ ρ) t) fun r hr => by
            rw [uIoc_of_le hL_le_U] at hr
            have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hcos hcos_ρ) hr.1.le
            have hXn : ‖polarPt o ξ ρ‖ = 1 := by simpa [unitSphere] using polarPt_mem_unitSphere ho ξ ρ
            have hr_mem : r • polarPt o ξ ρ ∈ Metric.closedBall 0 (1 + ε) := by
              simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le, hXn, mul_one]
              exact hr.2.trans hU_le
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le d)]
            exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hMw _ hr_mem : |regWeight E C m j _| ≤ Mw).trans (le_max_left _ _))
              (pow_le_pow_left₀ hr_pos.le (hr.2.trans hU_le) d) (pow_nonneg hr_pos.le d) (le_max_right _ _)
        have hlen : |radialRoot h η (polarPt o ξ ρ) t - Real.cos a / Real.cos ρ| ≤ 1 + ε := by
          rw [abs_of_nonneg (sub_nonneg.mpr hL_le_U)]
          linarith [div_pos hcos hcos_ρ]
        have h1 : ∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d ≤
            ‖∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
              regWeight E C m j (r • polarPt o ξ ρ) * r ^ d‖ := le_abs_self _
        calc _ ≤ max Mw 0 * (1 + ε) ^ d * |radialRoot h η (polarPt o ξ ρ) t - Real.cos a / Real.cos ρ| :=
              h1.trans hbd
          _ ≤ max Mw 0 * (1 + ε) ^ d * (1 + ε) :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = (1 + ε) * (max Mw 0 * (1 + ε) ^ d) := by ring
      have hnn_int : 0 ≤ ∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
          regWeight E C m j (r • polarPt o ξ ρ) * r ^ d :=
        intervalIntegral.integral_nonneg hL_le_U fun r hr => by
          have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hcos hcos_ρ) hr.1
          have hXn : ‖polarPt o ξ ρ‖ = 1 := by simpa [unitSphere] using polarPt_mem_unitSphere ho ξ ρ
          have hr_norm : ‖r • polarPt o ξ ρ‖ ≤ 1 + ε₀ := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hXn, mul_one]; linarith [hr.2, hU_le]
          exact mul_nonneg (regWeight_pos hmPos j hr_norm).le (pow_nonneg hr_pos.le d)
      calc _ ≤ (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
              regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * 1 :=
            mul_le_mul_of_nonneg_left hsin_le1 hnn_int
        _ ≤ (1 + ε) * (max Mw 0 * (1 + ε) ^ d) := by linarith
    have hbd2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 + ε) * (max Mw 0 * (1 + ε) ^ d))
      (a := (0 : ℝ)) (b := rhoRoot ha0 ha ho D ξ t)
      (f := fun ρ => (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
        regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1)) fun ρ hρ => by
        rw [uIoc_of_le (by linarith [hspec.1.1])] at hρ
        have hρ_cc : ρ ∈ Icc 0 (rhoRoot ha0 ha ho D ξ t) := ⟨hρ.1.le, hρ.2⟩
        have hnn_ρ : 0 ≤ (∫ r in (Real.cos a / Real.cos ρ)..(radialRoot h η (polarPt o ξ ρ) t),
            regWeight E C m j (r • polarPt o ξ ρ) * r ^ d) * Real.sin ρ ^ (d - 1) := by
          have hcos_ρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1], hρ.2.trans_lt hspec.1.2⟩
          have hL_le_U := (rhoRoot_le_iff ha0 ha ho D ξ ht ⟨hρ.1, hρ.2.trans_lt hspec.1.2⟩).mpr hρ.2
          refine mul_nonneg (intervalIntegral.integral_nonneg hL_le_U fun r hr => ?_)
            (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hρ.1.le, by linarith [hρ.2, hspec.1.2]⟩) _)
          have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hcos hcos_ρ) hr.1
          have hXn : ‖polarPt o ξ ρ‖ = 1 := by simpa [unitSphere] using polarPt_mem_unitSphere ho ξ ρ
          have hr_norm : ‖r • polarPt o ξ ρ‖ ≤ 1 + ε₀ := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hXn, mul_one]
            linarith [hr.2, D.hr_hi (polarPt o ξ ρ) (polarPt_mem_unitSphere ho ξ ρ) t ht]
          exact mul_nonneg (regWeight_pos hmPos j hr_norm).le (pow_nonneg hr_pos.le d)
        rw [Real.norm_of_nonneg hnn_ρ]
        exact hbound_ρ ρ hρ_cc
    have hlen : |rhoRoot ha0 ha ho D ξ t - 0| ≤ Real.pi / 2 := by
      rw [sub_zero, abs_of_pos (by linarith [hspec.1.1])]
      exact hspec.1.2.le
    rw [Real.norm_eq_abs] at hbd2
    calc _ ≤ (1 + ε) * (max Mw 0 * (1 + ε) ^ d) * |rhoRoot ha0 ha ho D ξ t - 0| := (le_abs_self _).trans hbd2
      _ ≤ (1 + ε) * (max Mw 0 * (1 + ε) ^ d) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = B := by dsimp only [B]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal houter_int (Eventually.of_forall houter_nn),
    ENNReal.toReal_ofReal (integral_nonneg houter_nn)]

/-! ## Section 4: Second-Order Taylor Limit (`Piece 1` + `Piece 2`) and Fixed `(j, η)` Trace Inequality -/

/-- Continuity of `X ↦ ∫_1^{r(X, t)} w_j(r • X) r^d dr` on `S^d`. -/
lemma continuousOn_radialIntegral {d : ℕ}
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hε0 : 0 < ε) (hε : ε ≤ ε₀)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (C : Set (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h) {η : ℝ}
    (D : PolarBBLData o a ε h η)
    {t : ℝ} (ht : t ∈ Icc (-D.δ) D.δ) :
    ContinuousOn
      (fun X => ∫ r in (1 : ℝ)..(radialRoot h η X t), regWeight E C m j (r • X) * r ^ d)
      (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hS_sub : unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ⊆ ({0}ᶜ : Set _) := fun X hX => by
    have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
    intro h0; rw [h0, norm_zero] at hXn; norm_num at hXn
  have hgrad_cont : ContinuousOn (sphericalGrad h) ({0}ᶜ) := by
    have hfd := (contDiffOn_radialZeroExt hh).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)
    have hdual : ContDiff ℝ ∞ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff
    exact (hdual.comp_contDiffOn hfd).continuousOn
  have hr_cont : ContinuousOn (fun X => radialRoot h η X t) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h2 : ContinuousOn (fun X => ‖sphericalGrad h X‖ ^ 2 + η) (unitSphere _) :=
      ((hgrad_cont.mono hS_sub).norm.pow 2).add continuousOn_const
    exact (continuousOn_const.mul hh.continuous.continuousOn).add
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_const.mul h2)))
  have heq : EqOn (fun X => ∫ r in (1 : ℝ)..(radialRoot h η X t), regWeight E C m j (r • X) * r ^ d)
      (fun X => (radialRoot h η X t - 1) *
        ∫ u in (0 : ℝ)..1,
          regWeight E C m j (((radialRoot h η X t - 1) * u + 1) • X) *
            ((radialRoot h η X t - 1) * u + 1) ^ d)
      (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) := fun X _ => by
    have hsm := intervalIntegral.smul_integral_comp_mul_add
      (f := fun r => regWeight E C m j (r • X) * r ^ d)
      (a := (0 : ℝ)) (b := 1) (radialRoot h η X t - 1) 1
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hsm
    exact hsm.symm
  refine ContinuousOn.congr ?_ heq
  refine (hr_cont.sub continuousOn_const).mul ?_
  have hbase : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ =>
      regWeight E C m j (((radialRoot h η p.1 t - 1) * p.2 + 1) • p.1) *
        ((radialRoot h η p.1 t - 1) * p.2 + 1) ^ d)
      (unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ×ˢ Icc (0 : ℝ) 1) := by
    have hrmap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ =>
        (radialRoot h η p.1 t - 1) * p.2 + 1)
        (unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ×ˢ Icc (0 : ℝ) 1) :=
      (((hr_cont.comp continuousOn_fst mapsTo_fst_prod).sub continuousOn_const).mul continuousOn_snd).add
        continuousOn_const
    have hpt : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ =>
        ((radialRoot h η p.1 t - 1) * p.2 + 1) • p.1)
        (unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ×ˢ Icc (0 : ℝ) 1) :=
      hrmap.smul continuousOn_fst
    have hmaps : MapsTo (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ =>
        ((radialRoot h η p.1 t - 1) * p.2 + 1) • p.1)
        (unitSphere (EuclideanSpace ℝ (Fin (d + 1))) ×ˢ Icc (0 : ℝ) 1)
        (Metric.closedBall 0 (1 + ε)) := by
      rintro ⟨X, u⟩ ⟨hX, hu⟩
      have hXn : ‖X‖ = 1 := by simpa [unitSphere] using hX
      have hr_pos : 0 < (radialRoot h η X t - 1) * u + 1 := by
        have := D.hr_lo X hX t ht; nlinarith [hu.1, hu.2]
      have hr_hi : (radialRoot h η X t - 1) * u + 1 ≤ 1 + ε := by
        have := D.hr_hi X hX t ht; nlinarith [hu.1, hu.2]
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, hXn, mul_one]
      rwa [Real.norm_of_nonneg hr_pos.le]
    exact ((regWeight_continuousOn_closedBall hε hmSmooth hmPos j).comp hpt hmaps).mul (hrmap.pow d)
  exact continuousOn_intervalIntegral_01 hbase

/-- Pointwise limit for Piece 1 at a fixed `X ∈ S^d`. -/
lemma piece1_pointwise_tendsto {d : ℕ}
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (_hε0 : 0 < ε) (hε : ε < ε₀)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCne : C.Nonempty) (hcone : ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → t • z ∈ C)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {η : ℝ}
    (D : PolarBBLData o a ε h η)
    {K_Δ : ℝ} (hK_nn : 0 ≤ K_Δ)
    {X : EuclideanSpace ℝ (Fin (d + 1))}
    (hX : X ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    (hΔ_bound : ∀ t ∈ Icc (-D.δ) D.δ, |radialRoot h η X t - 1| ≤ K_Δ * |t|) :
    Tendsto (fun t =>
      ((∫ r in (1 : ℝ)..(radialRoot h η X t), regWeight E C m j (r • X) * r ^ d) +
        t * (regWeight E C m j X * h X)) / t ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * (((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (h X) ^ 2 -
        regWeight E C m j X * (‖sphericalGrad h X‖ ^ 2 + η)))) := by
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  set φ : ℝ → ℝ := fun r => regWeight E C m j (r • X) * r ^ d
  set φ0 := regWeight E C m j X
  set φ1 := (d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X
  have hφ_at1 : φ 1 = φ0 := by simp [φ, φ0]
  have hφ_d1 : HasDerivAt φ φ1 1 := hasDerivAt_regWeight_ray_one E hCne hcone (by linarith) hmSmooth hmPos j hX
  set G := ‖sphericalGrad h X‖ ^ 2 + η
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hΔ_div : Tendsto (fun t => (radialRoot h η X t - 1) / t) (𝓝[≠] 0) (𝓝 (-h X)) := by
    have hrem : Tendsto (fun t => -(t * G / (1 + Real.sqrt (1 - t ^ 2 * G)))) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t => t * G / (1 + Real.sqrt (1 - t ^ 2 * G))) (𝓝[≠] 0)
          (𝓝 (0 * G / (1 + Real.sqrt (1 - 0 ^ 2 * G)))) :=
        (ht0.mul_const G).div (tendsto_const_nhds.add
          (Real.continuous_sqrt.continuousAt.tendsto.comp
            (tendsto_const_nhds.sub ((ht0.pow 2).mul_const G)))) (by norm_num)
      simpa using h1.neg
    have hsum := (tendsto_const_nhds (x := -h X)).add hrem
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr D.hδ_pos) D.hδ_pos),
      self_mem_nhdsWithin] with t ht ht_ne
    have hdisc : 0 ≤ 1 - t ^ 2 * G := by linarith [D.hdisc X hX t ⟨ht.1.le, ht.2.le⟩]
    have hden : 0 < 1 + Real.sqrt (1 - t ^ 2 * G) := by linarith [Real.sqrt_nonneg (1 - t ^ 2 * G)]
    have hsq : (Real.sqrt (1 - t ^ 2 * G)) ^ 2 = 1 - t ^ 2 * G := Real.sq_sqrt hdisc
    have ht_ne' : t ≠ 0 := ht_ne
    unfold radialRoot
    dsimp only [G] at hsq hden ⊢
    field_simp [ht_ne', hden.ne']; nlinarith
  have hterm1_tend : Tendsto (fun t => φ0 * (radialRoot h η X t - 1 + t * h X) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℝ) * φ0 * G)) := by
    have h1 : Tendsto (fun t => -(φ0 * G / (1 + Real.sqrt (1 - t ^ 2 * G)))) (𝓝[≠] 0)
        (𝓝 (-(φ0 * G / (1 + Real.sqrt (1 - 0 ^ 2 * G))))) :=
      (tendsto_const_nhds.div (tendsto_const_nhds.add
        (Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub ((ht0.pow 2).mul_const G)))) (by norm_num)).neg
    have hlim : -(φ0 * G / (1 + Real.sqrt (1 - 0 ^ 2 * G))) = -(1 / 2 : ℝ) * φ0 * G := by norm_num; ring
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr D.hδ_pos) D.hδ_pos),
      self_mem_nhdsWithin] with t ht ht_ne
    have hdisc : 0 ≤ 1 - t ^ 2 * G := by linarith [D.hdisc X hX t ⟨ht.1.le, ht.2.le⟩]
    have hden : 0 < 1 + Real.sqrt (1 - t ^ 2 * G) := by linarith [Real.sqrt_nonneg (1 - t ^ 2 * G)]
    have hsq : (Real.sqrt (1 - t ^ 2 * G)) ^ 2 = 1 - t ^ 2 * G := Real.sq_sqrt hdisc
    have ht_ne' : t ≠ 0 := ht_ne
    have hdiff_rt : Real.sqrt (1 - t ^ 2 * G) - 1 = -(t ^ 2 * G) / (1 + Real.sqrt (1 - t ^ 2 * G)) := by
      rw [eq_div_iff hden.ne']; nlinarith
    unfold radialRoot
    change -(φ0 * G / (1 + Real.sqrt (1 - t ^ 2 * G))) =
      φ0 * (-t * h X + Real.sqrt (1 - t ^ 2 * G) - 1 + t * h X) / t ^ 2
    have hsimp : -t * h X + Real.sqrt (1 - t ^ 2 * G) - 1 + t * h X = Real.sqrt (1 - t ^ 2 * G) - 1 := by ring
    rw [hsimp, hdiff_rt]
    field_simp [ht_ne', hden.ne']
  have hterm2_tend : Tendsto (fun t => (1 / 2 : ℝ) * φ1 * ((radialRoot h η X t - 1) / t) ^ 2)
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) * φ1 * (h X) ^ 2)) := by
    simpa [neg_sq] using (hΔ_div.pow 2).const_mul ((1 / 2 : ℝ) * φ1)
  have hrem_tend : Tendsto (fun t =>
      (∫ r in (1 : ℝ)..(radialRoot h η X t), (φ r - φ0 - φ1 * (r - 1))) / t ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε' hε'
    have hK_pos : 0 < K_Δ ^ 2 + 1 := by positivity
    have hslope := hasDerivAt_iff_tendsto_slope.mp hφ_d1
    rw [Metric.tendsto_nhds] at hslope
    have hε1 : 0 < ε' / (K_Δ ^ 2 + 1) := div_pos hε' hK_pos
    have hs_ev := hslope (ε' / (K_Δ ^ 2 + 1)) hε1
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hs_ev
    obtain ⟨ρ_sm, hρ_sm_pos, hρ_sm⟩ := hs_ev
    have hδ_sm : 0 < min D.δ (ρ_sm / (K_Δ + 1)) :=
      lt_min D.hδ_pos (div_pos hρ_sm_pos (by linarith))
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ_sm) hδ_sm),
      self_mem_nhdsWithin] with t ht ht_ne
    have ht_cc : t ∈ Icc (-D.δ) D.δ :=
      ⟨(neg_le_neg (min_le_left _ _)).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have ht_abs : |t| < ρ_sm / (K_Δ + 1) := abs_lt.mpr
      ⟨(neg_le_neg (min_le_right _ _)).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩
    set Δ := radialRoot h η X t - 1
    have hΔ_le : |Δ| ≤ K_Δ * |t| := hΔ_bound t ht_cc
    have hΔ_lt : |Δ| < ρ_sm := by
      have h1 : K_Δ * |t| ≤ (K_Δ + 1) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h2 : (K_Δ + 1) * |t| < ρ_sm := by
        have := mul_lt_mul_of_pos_left ht_abs (by linarith : 0 < K_Δ + 1)
        rwa [mul_div_cancel₀ _ (by linarith : K_Δ + 1 ≠ 0)] at this
      linarith
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (ε' / (K_Δ ^ 2 + 1)) * |Δ|)
      (f := fun r => φ r - φ0 - φ1 * (r - 1)) (a := (1 : ℝ)) (b := radialRoot h η X t) fun r hr => by
        have hru := uIoc_subset_uIcc hr
        have hr_dist : |r - 1| ≤ |Δ| := by
          rw [mem_uIcc] at hru
          rcases hru with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : 0 ≤ Δ)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : Δ ≤ 0)]; linarith
        rw [Real.norm_eq_abs]
        by_cases hr1 : r = 1
        · rw [hr1]; simp [hφ_at1]; positivity
        · have hdist_r : dist r 1 < ρ_sm := by rw [Real.dist_eq]; linarith
          have hsl := hρ_sm hdist_r hr1
          rw [Real.dist_eq, slope_def_field, hφ_at1] at hsl
          have hmul : |φ r - φ0 - φ1 * (r - 1)| = |(φ r - φ0) / (r - 1) - φ1| * |r - 1| := by
            rw [← abs_mul]; congr 1; field_simp [sub_ne_zero.mpr hr1]
          rw [hmul]
          exact mul_le_mul hsl.le hr_dist (abs_nonneg _) hε1.le
    rw [Real.dist_eq, sub_zero, abs_div, abs_pow, sq_abs]
    have h1 : |∫ r in (1 : ℝ)..(radialRoot h η X t), (φ r - φ0 - φ1 * (r - 1))| ≤
        (ε' / (K_Δ ^ 2 + 1)) * (|Δ| * |Δ|) := by
      have := hbd; simp only [Real.norm_eq_abs, Δ] at this; linarith
    have h2 : |Δ| * |Δ| ≤ K_Δ ^ 2 * t ^ 2 := by
      calc |Δ| * |Δ| ≤ (K_Δ * |t|) * (K_Δ * |t|) := mul_le_mul hΔ_le hΔ_le (abs_nonneg _) (by positivity)
        _ = K_Δ ^ 2 * |t| ^ 2 := by ring
        _ = K_Δ ^ 2 * t ^ 2 := by rw [sq_abs]
    have htsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
    rw [div_lt_iff₀ htsq_pos]
    have hfrac : K_Δ ^ 2 / (K_Δ ^ 2 + 1) < 1 := (div_lt_one hK_pos).mpr (by linarith)
    calc |∫ r in (1 : ℝ)..(radialRoot h η X t), (φ r - φ0 - φ1 * (r - 1))|
        ≤ (ε' / (K_Δ ^ 2 + 1)) * (K_Δ ^ 2 * t ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hε1.le)
      _ = (K_Δ ^ 2 / (K_Δ ^ 2 + 1)) * (ε' * t ^ 2) := by ring
      _ < 1 * (ε' * t ^ 2) := mul_lt_mul_of_pos_right hfrac (mul_pos hε' htsq_pos)
      _ = ε' * t ^ 2 := one_mul _
  have htot := (hterm1_tend.add hterm2_tend).add hrem_tend
  have hlim_eq : -(1 / 2 : ℝ) * φ0 * G + (1 / 2 : ℝ) * φ1 * h X ^ 2 + 0 =
      (1 / 2 : ℝ) * (φ1 * (h X) ^ 2 - φ0 * G) := by ring
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr D.hδ_pos) D.hδ_pos),
    self_mem_nhdsWithin] with t ht ht_ne
  have ht_cc : t ∈ Icc (-D.δ) D.δ := ⟨ht.1.le, ht.2.le⟩
  have hφ_int : IntervalIntegrable φ volume 1 (radialRoot h η X t) := by
    have hcont : ContinuousOn φ (uIcc 1 (radialRoot h η X t)) := fun s hs => by
      rw [mem_uIcc] at hs
      have h1 := D.hr_lo X hX t ht_cc
      have h2 := D.hr_hi X hX t ht_cc
      have hcos_lt1 : Real.cos a < 1 := by
        have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ha0.le, by linarith⟩ ha0
        simpa [Real.cos_zero] using this
      have hs_mem : s ∈ Icc (Real.cos a) (1 + ε) := by
        rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> constructor <;> linarith
      exact (hasDerivAt_regWeight_ray E hCne hcone (by linarith) hmSmooth hmPos j hX
        (lt_of_lt_of_le hcos hs_mem.1) (lt_of_le_of_lt hs_mem.2 (by linarith))).continuousAt.continuousWithinAt
    exact hcont.intervalIntegrable
  have hlin_int : IntervalIntegrable (fun r : ℝ => φ0 + φ1 * (r - 1)) volume 1 (radialRoot h η X t) :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hlin_val : ∫ r in (1 : ℝ)..(radialRoot h η X t), (φ0 + φ1 * (r - 1)) =
      φ0 * (radialRoot h η X t - 1) + (1 / 2 : ℝ) * φ1 * (radialRoot h η X t - 1) ^ 2 := by
    have hF : ∀ r ∈ uIcc (1 : ℝ) (radialRoot h η X t),
        HasDerivAt (fun x => φ0 * (x - 1) + (1 / 2 : ℝ) * φ1 * (x - 1) ^ 2) (φ0 + φ1 * (r - 1)) r := fun r _ => by
      have hd1 : HasDerivAt (fun x : ℝ => x - 1) 1 r := by simpa using (hasDerivAt_id r).sub_const 1
      have h1 := hd1.const_mul φ0
      have h2 := ((hd1.fun_mul hd1).const_mul ((1 / 2 : ℝ) * φ1))
      have hfn : (fun x : ℝ => φ0 * (x - 1) + (1 / 2 : ℝ) * φ1 * ((x - 1) * (x - 1))) =
          (fun x => φ0 * (x - 1) + (1 / 2 : ℝ) * φ1 * (x - 1) ^ 2) := by ext x; rw [sq]
      have hsum := h1.fun_add h2
      rw [hfn] at hsum
      have hd_eq : φ0 * 1 + 1 / 2 * φ1 * (1 * (r - 1) + (r - 1) * 1) = φ0 + φ1 * (r - 1) := by ring
      rwa [hd_eq] at hsum
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hlin_int
    simpa using hftc
  have hsub_int : ∫ r in (1 : ℝ)..(radialRoot h η X t), (φ r - φ0 - φ1 * (r - 1)) =
      (∫ r in (1 : ℝ)..(radialRoot h η X t), φ r) -
        (φ0 * (radialRoot h η X t - 1) + (1 / 2 : ℝ) * φ1 * (radialRoot h η X t - 1) ^ 2) := by
    have heq : (fun r => φ r - φ0 - φ1 * (r - 1)) = (fun r => φ r - (φ0 + φ1 * (r - 1))) := by
      ext r; ring
    rw [heq, intervalIntegral.integral_sub hφ_int hlin_int, hlin_val]
  rw [hsub_int]
  field_simp [ht_ne]; ring

/-- Piece 1 (cap interior) limit:
    `(1 / t^2) * ∫_{B(o, a)} (∫_1^{r(X, t)} w_j(r X) r^d dr) dV → (1/2) * Q_vol`. -/
lemma piece1_second_order_tendsto {d : ℕ}
    {a ε ε₀ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hε0 : 0 < ε) (hε : ε < ε₀)
    {o : EuclideanSpace ℝ (Fin (d + 1))}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hCne : C.Nonempty) (hcone : ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → t • z ∈ C)
    {m : ℝ → ℝ}
    (hmSmooth : ContDiffOn ℝ ∞ m (Icc 0 (1 + ε₀)))
    (hmPos : ∀ r ∈ Icc 0 (1 + ε₀), 0 < m r)
    (hgMono : MonotoneOn (fun r => (m r) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) (Icc 0 (1 + ε₀)))
    (j : ℕ) {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hh : ContDiff ℝ ∞ h)
    {η : ℝ} (hη : 0 < η)
    (D : PolarBBLData o a ε h η)
    (hmean : (∫ X in sphericalCap o a, regWeight E C m j X * h X ∂(sphereMeasure d)) = 0) :
    Tendsto (fun t =>
      (∫ X in sphericalCap o a,
        (∫ r in (1 : ℝ)..(radialRoot h η X t), regWeight E C m j (r • X) * r ^ d)
        ∂(sphereMeasure d)) / t ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * ∫ X in sphericalCap o a,
        (((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (h X) ^ 2 -
          regWeight E C m j X * (‖sphericalGrad h X‖ ^ 2 + η)) ∂(sphereMeasure d))) := by
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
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
  obtain ⟨Mh, hMh⟩ := exists_norm_bound_on_compact hS_comp hh.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ := exists_norm_bound_on_compact hS_comp (hgrad_cont.mono hS_sub)
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ := exists_ray_deriv_bound_regWeight E hCne hcone ha0 ha hε0 hε hmSmooth hmPos hgMono j
  obtain ⟨Bw, hBw_pos, hBw⟩ := exists_uniform_bounds_regWeight E C (by linarith) hmSmooth hmPos hgMono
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
  let Q_fn : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun t X =>
    ((∫ r in (1 : ℝ)..(radialRoot h η X t), regWeight E C m j (r • X) * r ^ d) +
      t * (regWeight E C m j X * h X)) / t ^ 2
  let L_fn : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun X =>
    (1 / 2 : ℝ) * (((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (h X) ^ 2 -
      regWeight E C m j X * (‖sphericalGrad h X‖ ^ 2 + η))
  let B_bound : ℝ := Bw * M_g + ((d : ℝ) * Bw + Bw + 2 * Mφ) * K_Δ ^ 2
  have hw_cont_S : ContinuousOn (regWeight E C m j) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (regWeight_continuousOn_closedBall hε.le hmSmooth hmPos j).mono hS_ball
  have hdom : Tendsto (fun t => ∫ X in sphericalCap o a, Q_fn t X ∂(sphereMeasure d))
      (𝓝[≠] 0) (𝓝 (∫ X in sphericalCap o a, L_fn X ∂(sphereMeasure d))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B_bound) ?_ ?_
      (integrable_const B_bound) ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr D.hδ_pos) D.hδ_pos)] with t ht
      have ht_cc : t ∈ Icc (-D.δ) D.δ := ⟨ht.1.le, ht.2.le⟩
      have hQ_cont : ContinuousOn (Q_fn t) (unitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
        ((continuousOn_radialIntegral ha0 ha hε0 hε.le E C hmSmooth hmPos j hh D ht_cc).add
          (continuousOn_const.mul (hw_cont_S.mul hh.continuous.continuousOn))).div_const (t ^ 2)
      have hm := hQ_cont.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr D.hδ_pos) D.hδ_pos),
        self_mem_nhdsWithin] with t ht ht0
      have ht_cc : t ∈ Icc (-D.δ) D.δ := ⟨ht.1.le, ht.2.le⟩
      have ht_ne : t ≠ 0 := ht0
      filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)] with X hX
      set Δ := radialRoot h η X t - 1
      set φ : ℝ → ℝ := fun r => regWeight E C m j (r • X) * r ^ d
      set φ0 := regWeight E C m j X
      have hφ_at1 : φ 1 = φ0 := by simp [φ, φ0]
      have hφ_diff : ∀ r ∈ uIcc (1 : ℝ) (radialRoot h η X t), |φ r - φ0| ≤ Mφ * |r - 1| := fun r hr => by
        have hr_mem : ∀ s ∈ uIcc (1 : ℝ) (radialRoot h η X t), s ∈ Icc (Real.cos a) (1 + ε) := fun s hs => by
          rw [mem_uIcc] at hs
          have h1 := D.hr_lo X hX t ht_cc
          have h2 := D.hr_hi X hX t ht_cc
          have hcos_lt1 : Real.cos a < 1 := by
            have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ha0.le, by linarith⟩ ha0
            simpa [Real.cos_zero] using this
          rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> constructor <;> linarith
        have hmv : ∀ u v : ℝ, u ∈ Icc (Real.cos a) (1 + ε) → v ∈ Icc (Real.cos a) (1 + ε) →
            |φ u - φ v| ≤ Mφ * |u - v| := fun u v hu hv => by
          have hpair : ∀ x y : ℝ, x ∈ Icc (Real.cos a) (1 + ε) → y ∈ Icc (Real.cos a) (1 + ε) →
              x < y → |φ y - φ x| ≤ Mφ * (y - x) := fun x y hx hy hxy => by
            have hd_xy : ∀ s ∈ Icc x y, DifferentiableAt ℝ φ s := fun s hs =>
              (hasDerivAt_regWeight_ray E hCne hcone (by linarith) hmSmooth hmPos j hX
                (lt_of_lt_of_le hcos (hx.1.trans hs.1)) (lt_of_le_of_lt (hs.2.trans hy.2) (by linarith))).differentiableAt
            obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope φ hxy
              (fun s hs => (hd_xy s hs).continuousAt.continuousWithinAt)
              (fun s hs => (hd_xy s (Ioo_subset_Icc_self hs)).differentiableWithinAt)
            have hdiff : φ y - φ x = deriv φ c * (y - x) := by
              have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
              field_simp [hne] at hce; linarith
            rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
            exact mul_le_mul_of_nonneg_right (hMφ X hX c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩) (sub_pos.mpr hxy).le
          rcases lt_trichotomy u v with hlt | rfl | hgt
          · rw [abs_sub_comm, abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact hpair u v hu hv hlt
          · simp
          · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hpair v u hv hu hgt
        rw [← hφ_at1]
        exact hmv r 1 (hr_mem r hr) (hr_mem 1 left_mem_uIcc)
      have hφ_int : IntervalIntegrable φ volume 1 (radialRoot h η X t) := by
        have hcont : ContinuousOn φ (uIcc 1 (radialRoot h η X t)) := fun s hs => by
          rw [mem_uIcc] at hs
          have h1 := D.hr_lo X hX t ht_cc
          have h2 := D.hr_hi X hX t ht_cc
          have hcos_lt1 : Real.cos a < 1 := by
            have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ha0.le, by linarith⟩ ha0
            simpa [Real.cos_zero] using this
          have hs_mem : s ∈ Icc (Real.cos a) (1 + ε) := by
            rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> constructor <;> linarith
          exact (hasDerivAt_regWeight_ray E hCne hcone (by linarith) hmSmooth hmPos j hX
            (lt_of_lt_of_le hcos hs_mem.1) (lt_of_le_of_lt hs_mem.2 (by linarith))).continuousAt.continuousWithinAt
        exact hcont.intervalIntegrable
      have hsplit : (∫ r in (1 : ℝ)..(radialRoot h η X t), φ r) =
          φ0 * Δ + ∫ r in (1 : ℝ)..(radialRoot h η X t), (φ r - φ0) := by
        have hsub := intervalIntegral.integral_sub hφ_int (intervalIntegrable_const (c := φ0))
        rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
        linarith
      set G := ‖sphericalGrad h X‖ ^ 2 + η
      have hdisc : 0 ≤ 1 - t ^ 2 * G := by linarith [D.hdisc X hX t ht_cc]
      have hden_ge1 : 1 ≤ 1 + Real.sqrt (1 - t ^ 2 * G) := by linarith [Real.sqrt_nonneg (1 - t ^ 2 * G)]
      have hΔ_plus : Δ + t * h X = -(t ^ 2 * G / (1 + Real.sqrt (1 - t ^ 2 * G))) := by
        have hsq : (Real.sqrt (1 - t ^ 2 * G)) ^ 2 = 1 - t ^ 2 * G := Real.sq_sqrt hdisc
        have hden_pos : 0 < 1 + Real.sqrt (1 - t ^ 2 * G) := by linarith
        dsimp only [Δ, radialRoot]
        have h1 : Real.sqrt (1 - t ^ 2 * G) - 1 = -(t ^ 2 * G / (1 + Real.sqrt (1 - t ^ 2 * G))) := by
          rw [eq_neg_iff_add_eq_zero]
          field_simp [hden_pos.ne']; nlinarith
        linarith
      have hterm1 : |φ0 * (Δ + t * h X) / t ^ 2| ≤ Bw * M_g := by
        have heq1 : φ0 * (Δ + t * h X) / t ^ 2 = -(φ0 * G / (1 + Real.sqrt (1 - t ^ 2 * G))) := by
          rw [hΔ_plus]; field_simp [ht_ne]
        rw [heq1, abs_neg, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 + Real.sqrt (1 - t ^ 2 * G))]
        have hgn : |G| ≤ M_g := by
          rw [abs_of_pos (by positivity)]
          have h1 : ‖sphericalGrad h X‖ ≤ max Mg 0 := (hMg X hX).trans (le_max_left _ _)
          dsimp only [M_g]; nlinarith [norm_nonneg (sphericalGrad h X)]
        have hnum : |φ0| * |G| ≤ Bw * M_g :=
          mul_le_mul (hBw j X hX).1 hgn (abs_nonneg _) hBw_pos.le
        exact (div_le_self (by positivity) hden_ge1).trans hnum
      have hterm2 : |(∫ r in (1 : ℝ)..(radialRoot h η X t), (φ r - φ0)) / t ^ 2| ≤ Mφ * K_Δ ^ 2 := by
        have hint_bd : |∫ r in (1 : ℝ)..(radialRoot h η X t), (φ r - φ0)| ≤ Mφ * |Δ| * |Δ| := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mφ * |Δ|)
            (f := fun r => φ r - φ0) (a := (1 : ℝ)) (b := radialRoot h η X t) fun r hr => by
              have hru : r ∈ uIcc 1 (radialRoot h η X t) := uIoc_subset_uIcc hr
              have hr_dist : |r - 1| ≤ |Δ| := by
                rw [mem_uIcc] at hru
                rcases hru with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : 0 ≤ Δ)]; linarith
                · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : Δ ≤ 0)]; linarith
              simpa [Real.norm_eq_abs] using (hφ_diff r hru).trans (mul_le_mul_of_nonneg_left hr_dist hMφ_nn)
          simpa [Real.norm_eq_abs, Δ] using h1
        rw [abs_div, abs_pow, sq_abs]
        have hΔ_sq : |Δ| * |Δ| ≤ K_Δ ^ 2 * t ^ 2 := by
          have h1 := hΔ_bound X hX t ht_cc
          calc |Δ| * |Δ| ≤ (K_Δ * |t|) * (K_Δ * |t|) := mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
            _ = K_Δ ^ 2 * |t| ^ 2 := by ring
            _ = K_Δ ^ 2 * t ^ 2 := by rw [sq_abs]
        rw [div_le_iff₀ (sq_pos_of_ne_zero ht_ne)]
        calc |∫ r in (1 : ℝ)..(radialRoot h η X t), (φ r - φ0)|
            ≤ Mφ * (|Δ| * |Δ|) := by linarith
          _ ≤ Mφ * (K_Δ ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_left hΔ_sq hMφ_nn
          _ = Mφ * K_Δ ^ 2 * t ^ 2 := by ring
      have hQ_eq : Q_fn t X = φ0 * (Δ + t * h X) / t ^ 2 +
          (∫ r in (1 : ℝ)..(radialRoot h η X t), (φ r - φ0)) / t ^ 2 := by
        dsimp only [Q_fn]; rw [hsplit]; ring
      rw [Real.norm_eq_abs, hQ_eq]
      have htri := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      have hB_ge : Bw * M_g + Mφ * K_Δ ^ 2 ≤ B_bound := by
        dsimp only [B_bound]
        have hdB : 0 ≤ (d : ℝ) * Bw := mul_nonneg (Nat.cast_nonneg d) hBw_pos.le
        nlinarith [hdB, hBw_pos, hMφ_nn, sq_nonneg K_Δ]
      exact htri.trans hB_ge
    · filter_upwards [ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)] with X hX
      exact piece1_pointwise_tendsto ha0 ha hε0 hε E hCne hcone hmSmooth hmPos j D hK_nn hX
        (hΔ_bound X hX)
  have hL_eq : (∫ X in sphericalCap o a, L_fn X ∂(sphereMeasure d)) =
      (1 / 2 : ℝ) * ∫ X in sphericalCap o a,
        (((d : ℝ) * regWeight E C m j X + drRegWeight E C m ε₀ j X) * (h X) ^ 2 -
          regWeight E C m j X * (‖sphericalGrad h X‖ ^ 2 + η)) ∂(sphereMeasure d) := by
    dsimp only [L_fn]; rw [integral_const_mul]
  rw [hL_eq] at hdom
  refine hdom.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr D.hδ_pos) D.hδ_pos),
    self_mem_nhdsWithin] with t ht _ht_ne
  have ht_cc : t ∈ Icc (-D.δ) D.δ := ⟨ht.1.le, ht.2.le⟩
  dsimp only [Q_fn]
  rw [integral_div]
  congr 1
  have hint1 : IntegrableOn (fun X => ∫ r in (1 : ℝ)..(radialRoot h η X t), regWeight E C m j (r • X) * r ^ d)
      (sphericalCap o a) (sphereMeasure d) := by
    have hc := continuousOn_radialIntegral ha0 ha hε0 hε.le E C hmSmooth hmPos j hh D ht_cc
    obtain ⟨B1, hB1⟩ := exists_norm_bound_on_compact hS_comp hc
    refine Integrable.mono' (integrable_const B1) ?_ ?_
    · have hm := hc.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => hB1 X hX
  have hint2 : IntegrableOn (fun X => t * (regWeight E C m j X * h X)) (sphericalCap o a) (sphereMeasure d) := by
    refine Integrable.const_mul ?_ t
    have hc := hw_cont_S.mul hh.continuous.continuousOn
    obtain ⟨B2, hB2⟩ := exists_norm_bound_on_compact hS_comp hc
    refine Integrable.mono' (integrable_const B2) ?_ ?_
    · have hm := hc.aestronglyMeasurable (μ := sphereMeasure d) Metric.isClosed_sphere.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitSphere_sphereMeasure_bbl d)] at hm
      exact hm.mono_measure Measure.restrict_le_self
    · exact (ae_restrict_of_ae (ae_mem_unitSphere_sphereMeasure_bbl d)).mono fun X hX => hB2 X hX
  rw [integral_add hint1 hint2, integral_const_mul, hmean, mul_zero, add_zero]

end BezdekCap
