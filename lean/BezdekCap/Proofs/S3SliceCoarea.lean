/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Defs.Measure
public import BezdekCap.Proofs.SphereMeasure
public import BezdekCap.Proofs.HigherDProj
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory Filter BigOperators
open scoped InnerProductSpace ENNReal Topology

/-! ### Orthonormal frame on `ℝ^4` adapted to a 2-plane `E` -/

/-- Angle `θ(X) ∈ (-π, π]` in the 2-plane `E = span(e₁, e₂)`. -/
def angleInPlane (e₁ e₂ X : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Complex.arg (⟨⟪X, e₁⟫_ℝ, ⟪X, e₂⟫_ℝ⟩ : ℂ)

lemma angleInPlane_measurable (e₁ e₂ : EuclideanSpace ℝ (Fin 4)) :
    Measurable (angleInPlane e₁ e₂) := by
  unfold angleInPlane
  have h1 : Measurable (fun X : EuclideanSpace ℝ (Fin 4) => (⟨⟪X, e₁⟫_ℝ, ⟪X, e₂⟫_ℝ⟩ : ℂ)) := by
    have hc : Continuous (fun X : EuclideanSpace ℝ (Fin 4) =>
        (⟪X, e₁⟫_ℝ : ℂ) + (⟪X, e₂⟫_ℝ : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).add
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
    convert hc.measurable using 1
    funext X
    apply Complex.ext <;> simp
  exact Complex.measurable_arg.comp h1

/-- The unit vector `v(θ) = cos θ • e₁ + sin θ • e₂` in `E`. -/
def planeV (e₁ e₂ : EuclideanSpace ℝ (Fin 4)) (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  Real.cos θ • e₁ + Real.sin θ • e₂

/-- The rotated unit vector `u(θ) = -sin θ • e₁ + cos θ • e₂` in `E` (orthogonal to `v(θ)`). -/
def planeU (e₁ e₂ : EuclideanSpace ℝ (Fin 4)) (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (-Real.sin θ) • e₁ + Real.cos θ • e₂

lemma planeV_norm {e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0) (θ : ℝ) :
    ‖planeV e₁ e₂ θ‖ = 1 := by
  have hsq : ‖planeV e₁ e₂ θ‖ ^ 2 = 1 := by
    unfold planeV
    rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
      inner_smul_left, inner_smul_right, h12]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (planeV e₁ e₂ θ)]

lemma planeU_norm {e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0) (θ : ℝ) :
    ‖planeU e₁ e₂ θ‖ = 1 := by
  have hsq : ‖planeU e₁ e₂ θ‖ ^ 2 = 1 := by
    unfold planeU
    rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
      inner_smul_left, inner_smul_right, h12]
    simp [Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (planeU e₁ e₂ θ)]

lemma planeV_inner_planeU {e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0) (θ : ℝ) :
    ⟪planeV e₁ e₂ θ, planeU e₁ e₂ θ⟫_ℝ = 0 := by
  unfold planeV planeU
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂,
    real_inner_comm e₁ e₂, h12]
  simp only [RCLike.conj_to_real]
  ring

/-- Given an orthonormal pair `(e₁, e₂)` spanning a 2-plane `E ⊂ ℝ^4`, pick an orthonormal
    basis `Fin 4 → ℝ^4` extending `(e₁, e₂)` with `2, 3` spanning `E^⊥`. -/
def planeFrame {E : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} (hE : Module.finrank ℝ E = 2)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 4))
    (he₁E : e₁ ∈ E) (he₂E : e₂ ∈ E)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0) :
    OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := by
  have hrank_orth : Module.finrank ℝ Eᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal E
    rw [hE, finrank_euclideanSpace_fin] at hsum
    omega
  let bO : OrthonormalBasis (Fin 2) ℝ Eᗮ :=
    (stdOrthonormalBasis ℝ Eᗮ).reindex (Fintype.equivFinOfCardEq (by simp [hrank_orth]))
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![e₁, e₂, (bO 0 : EuclideanSpace ℝ (Fin 4)), (bO 1 : EuclideanSpace ℝ (Fin 4))]
  have h02 : ⟪e₁, (bO 0 : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal E _).mp (bO 0).2 e₁ he₁E
  have h03 : ⟪e₁, (bO 1 : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal E _).mp (bO 1).2 e₁ he₁E
  have h12' : ⟪e₂, (bO 0 : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal E _).mp (bO 0).2 e₂ he₂E
  have h13 : ⟪e₂, (bO 1 : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal E _).mp (bO 1).2 e₂ he₂E
  have h23 : ⟪(bO 0 : EuclideanSpace ℝ (Fin 4)), (bO 1 : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 :=
    bO.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have h2n : ‖(bO 0 : EuclideanSpace ℝ (Fin 4))‖ = 1 := bO.orthonormal.1 0
  have h3n : ‖(bO 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := bO.orthonormal.1 1
  have horth : Orthonormal ℝ v := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact he₁
      · exact he₂
      · exact h2n
      · exact h3n
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h12
      · exact h02
      · exact h03
      · rw [real_inner_comm]; exact h12
      · exact absurd rfl hij
      · exact h12'
      · exact h13
      · rw [real_inner_comm]; exact h02
      · rw [real_inner_comm]; exact h12'
      · exact absurd rfl hij
      · exact h23
      · rw [real_inner_comm]; exact h03
      · rw [real_inner_comm]; exact h13
      · rw [real_inner_comm]; exact h23
      · exact absurd rfl hij
  refine OrthonormalBasis.mkOfOrthogonalEqBot horth ?_
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  have hx0 : ⟪e₁, x⟫_ℝ = 0 := hx e₁ (Submodule.subset_span ⟨0, rfl⟩)
  have hx1 : ⟪e₂, x⟫_ℝ = 0 := hx e₂ (Submodule.subset_span ⟨1, rfl⟩)
  have hx2 : ⟪(bO 0 : EuclideanSpace ℝ (Fin 4)), x⟫_ℝ = 0 := hx _ (Submodule.subset_span ⟨2, rfl⟩)
  have hx3 : ⟪(bO 1 : EuclideanSpace ℝ (Fin 4)), x⟫_ℝ = 0 := hx _ (Submodule.subset_span ⟨3, rfl⟩)
  -- `e₁, e₂` span `E` (since `finrank E = 2` and `e₁ ⊥ e₂` unit), so `x ∈ E^⊥`
  have hEspan : Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin 4))) = E := by
    have hle : Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin 4))) ≤ E := by
      rw [Submodule.span_le]; intro y hy
      rcases hy with rfl | rfl <;> assumption
    have hli : LinearIndependent ℝ ![e₁, e₂] := by
      have ho2 : Orthonormal ℝ ![e₁, e₂] := ⟨fun i => by fin_cases i <;> assumption,
        fun i j hij => by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact h12
          · rw [real_inner_comm]; exact h12
          · exact absurd rfl hij⟩
      exact ho2.linearIndependent
    have hfr : Module.finrank ℝ (Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin 4)))) = 2 := by
      have hrg : Set.range ![e₁, e₂] = ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin 4))) := by
        ext y; simp; tauto
      rw [← hrg, finrank_span_eq_card hli, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, hE])
  have hxO : x ∈ Eᗮ := by
    rw [← hEspan, Submodule.mem_orthogonal]
    intro y hy
    rw [Submodule.mem_span_pair] at hy
    rcases hy with ⟨c₁, c₂, rfl⟩
    rw [inner_add_left, inner_smul_left, inner_smul_left, hx0, hx1]
    simp
  have hx_sub : (⟨x, hxO⟩ : Eᗮ) = 0 := by
    apply bO.repr.injective
    ext i
    rw [bO.repr_apply_apply, map_zero, PiLp.zero_apply]
    fin_cases i
    · exact hx2
    · exact hx3
  exact congrArg Subtype.val hx_sub

/-! ### Toric-polar coordinate formula on `ℝ^4` and `S^3` -/

/-- Exact toric-polar lintegral formula on `ℝ^4` relative to any orthonormal basis `b : Fin 4 → ℝ^4`:
    writing `v(θ) = cos θ • b 0 + sin θ • b 1`, `w(φ) = cos φ • b 2 + sin φ • b 3`,
    `∫⁻ z, F z = ∫⁻ θ ∈ (-π, π), ∫⁻ φ ∈ (-π, π), ∫⁻ r > 0, ∫⁻ β ∈ (0, π/2),
      ofReal (r³ cos β sin β) * F (r • (cos β • v(θ) + sin β • w(φ)))`. -/
theorem lintegral_r4_toric_polar
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    {F : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂volume =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ∫⁻ r in Ioi (0 : ℝ),
            ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
              ENNReal.ofReal (r ^ 3 * Real.cos β * Real.sin β) *
                F (r • (Real.cos β • planeV (b 0) (b 1) θ +
                  Real.sin β • planeV (b 2) (b 3) φ))
              ∂volume ∂volume ∂volume ∂volume := by
  -- Step 1: Map `((x₁, x₂), (x₃, x₄)) : (ℝ × ℝ) × (ℝ × ℝ)` to `ℝ^4` via `b`.
  let e4 : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 4) := by
    let eA : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (Fin 4 → ℝ) :=
      { toFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
        invFun := fun f => ((f 0, f 1), (f 2, f 3))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl
        measurable_toFun := by
          refine measurable_pi_iff.mpr fun i => ?_
          fin_cases i <;> dsimp <;> fun_prop
        measurable_invFun :=
          (((measurable_pi_apply (0 : Fin 4)).prodMk (measurable_pi_apply (1 : Fin 4))).prodMk
            ((measurable_pi_apply (2 : Fin 4)).prodMk (measurable_pi_apply (3 : Fin 4)))) }
    exact (eA.trans (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))).trans b.measurableEquiv.symm
  -- Verify `e4` preserves `volume` via `volume_preserving_piFinSuccAbove` (repeated 3 times)
  have he4_apply : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      e4 p = p.1.1 • b 0 + p.1.2 • b 1 + p.2.1 • b 2 + p.2.2 • b 3 := by
    intro p
    apply b.repr.injective
    ext i
    have h1 : b.repr (e4 p) = WithLp.toLp 2 ![p.1.1, p.1.2, p.2.1, p.2.2] := by
      change b.repr (b.repr.symm (WithLp.toLp 2 ![p.1.1, p.1.2, p.2.1, p.2.2])) = _
      exact b.repr.apply_symm_apply _
    rw [h1, OrthonormalBasis.repr_apply_apply]
    have hb := orthonormal_iff_ite.mp b.orthonormal
    fin_cases i <;>
      simp [inner_add_right, inner_smul_right, hb, add_assoc]
  have he4_mp : MeasurePreserving e4 volume volume := by
    -- Build `eA` from `volume_preserving_piFinSuccAbove` + `volume_preserving_funUnique`
    -- Equivalently: `eA` is a linear equiv with det 1, or compute on `volume.prod volume` directly!
    have hmpA : MeasurePreserving
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (![p.1.1, p.1.2, p.2.1, p.2.2] : Fin 4 → ℝ))
        volume volume := by
      let m1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
      let m2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      let m3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
      let m4 := (volume_preserving_funUnique (Fin 1) ℝ).symm
      have h1234 : MeasurePreserving
          (fun q : ℝ × ℝ × ℝ × ℝ =>
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
              (q.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
                (q.2.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
                  (q.2.2.1, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm q.2.2.2))))
          (volume.prod (volume.prod (volume.prod volume))) volume :=
        m1.comp ((MeasurePreserving.id volume).prod
          (m2.comp ((MeasurePreserving.id volume).prod
            (m3.comp ((MeasurePreserving.id volume).prod m4)))))
      have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ × ℝ))
          ((volume.prod volume).prod (volume.prod volume))
          (volume.prod (volume.prod (volume.prod volume))) :=
        MeasureTheory.measurePreserving_prodAssoc volume volume (volume.prod volume)
      have hcomp := h1234.comp hassoc
      have hfun : (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
            (p.1.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
              (p.1.2, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
                (p.2.1, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm p.2.2)))) =
          fun p : (ℝ × ℝ) × (ℝ × ℝ) => (![p.1.1, p.1.2, p.2.1, p.2.2] : Fin 4 → ℝ) := by
        ext ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ i
        fin_cases i <;> rfl
      have hcomp' : MeasurePreserving
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (![p.1.1, p.1.2, p.2.1, p.2.2] : Fin 4 → ℝ))
          ((volume.prod volume).prod (volume.prod volume)) volume := by
        rw [← hfun]
        exact hcomp
      simpa only [← Measure.volume_eq_prod] using hcomp'
    have hmp_all := (b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin 4))).comp hmpA
    exact hmp_all
  -- Rewrite `∫⁻ z, F z` over `(ℝ × ℝ) × (ℝ × ℝ)`
  rw [← he4_mp.lintegral_comp_emb e4.measurableEmbedding]
  simp_rw [he4_apply]
  have hF4 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      F (p.1.1 • b 0 + p.1.2 • b 1 + p.2.1 • b 2 + p.2.2 • b 3)) := by
    refine hF.comp ?_
    have hc : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        p.1.1 • b 0 + p.1.2 • b 1 + p.2.1 • b 2 + p.2.2 • b 3) := by fun_prop
    exact hc.measurable
  rw [Measure.volume_eq_prod, lintegral_prod _ hF4.aemeasurable]
  -- Apply 2D `polarCoord` to the outer `ℝ × ℝ` (`(r₁, θ)`)
  rw [← lintegral_comp_polarCoord_symm]
  simp only [polarCoord_target, polarCoord_symm_apply]
  -- For each `(r₁, θ)`, apply 2D `polarCoord` to the inner `ℝ × ℝ` (`(r₂, φ)`)
  have hinner_polar : ∀ p₁ : ℝ × ℝ,
      ENNReal.ofReal p₁.1 •
        ∫⁻ p₂ : ℝ × ℝ, F ((p₁.1 * Real.cos p₁.2) • b 0 + (p₁.1 * Real.sin p₁.2) • b 1 +
          p₂.1 • b 2 + p₂.2 • b 3) ∂volume =
      ∫⁻ r₂ in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p₁.1 * ENNReal.ofReal r₂ *
          F (p₁.1 • planeV (b 0) (b 1) p₁.2 + r₂ • planeV (b 2) (b 3) φ) ∂volume ∂volume := by
    intro p₁
    rw [← lintegral_comp_polarCoord_symm]
    simp only [polarCoord_target, polarCoord_symm_apply]
    have hm2 : Measurable (fun p₂ : ℝ × ℝ =>
        ENNReal.ofReal p₂.1 • F ((p₁.1 * Real.cos p₁.2) • b 0 + (p₁.1 * Real.sin p₁.2) • b 1 +
          (p₂.1 * Real.cos p₂.2) • b 2 + (p₂.1 * Real.sin p₂.2) • b 3)) := by
      refine (measurable_fst.ennreal_ofReal).mul (hF.comp ?_)
      have hc : Continuous (fun p₂ : ℝ × ℝ =>
          (p₁.1 * Real.cos p₁.2) • b 0 + (p₁.1 * Real.sin p₁.2) • b 1 +
          (p₂.1 * Real.cos p₂.2) • b 2 + (p₂.1 * Real.sin p₂.2) • b 3) := by fun_prop
      exact hc.measurable
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm2.aemeasurable,
      smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r₂ _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    simp only [smul_eq_mul, ← mul_assoc, planeV, smul_add, smul_smul, add_assoc]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p₁ _ => hinner_polar p₁]
  -- Split outer `(r₁, θ)` and swap to `∫⁻ θ, ∫⁻ φ, ∫⁻ r₁ > 0, ∫⁻ r₂ > 0`
  have hm_outer : Measurable (fun p₁ : ℝ × ℝ =>
      ∫⁻ r₂ in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p₁.1 * ENNReal.ofReal r₂ *
          F (p₁.1 • planeV (b 0) (b 1) p₁.2 + r₂ • planeV (b 2) (b 3) φ) ∂volume ∂volume) := by
    have hm_all : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        ENNReal.ofReal q.1.1 * ENNReal.ofReal q.2.1 *
          F (q.1.1 • planeV (b 0) (b 1) q.1.2 + q.2.1 • planeV (b 2) (b 3) q.2.2)) := by
      refine (((measurable_fst.comp measurable_fst).ennreal_ofReal).mul
        ((measurable_fst.comp measurable_snd).ennreal_ofReal)).mul (hF.comp ?_)
      have hc : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          q.1.1 • planeV (b 0) (b 1) q.1.2 + q.2.1 • planeV (b 2) (b 3) q.2.2) := by
        unfold planeV; fun_prop
      exact hc.measurable
    have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal q.1.1 * ENNReal.ofReal q.2 *
            F (q.1.1 • planeV (b 0) (b 1) q.1.2 + q.2 • planeV (b 2) (b 3) φ) ∂volume) :=
      Measurable.lintegral_prod_right'
        (f := fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
          ENNReal.ofReal p.1.1.1 * ENNReal.ofReal p.1.2 *
            F (p.1.1.1 • planeV (b 0) (b 1) p.1.1.2 + p.1.2 • planeV (b 2) (b 3) p.2))
        (by
          refine (((measurable_fst.comp (measurable_fst.comp measurable_fst)).ennreal_ofReal).mul
            ((measurable_snd.comp measurable_fst).ennreal_ofReal)).mul (hF.comp ?_)
          have hc : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
              p.1.1.1 • planeV (b 0) (b 1) p.1.1.2 + p.1.2 • planeV (b 2) (b 3) p.2) := by
            unfold planeV; fun_prop
          exact hc.measurable)
    exact Measurable.lintegral_prod_right' hm1
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm_outer.aemeasurable,
    lintegral_lintegral_swap hm_outer.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  -- Swap `∫⁻ r₁ in Ioi 0` with `∫⁻ φ in Ioo (-π) π`!
  have hswap1 :
      ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ r₂ in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r₁ * ENNReal.ofReal r₂ *
          F (r₁ • planeV (b 0) (b 1) θ + r₂ • planeV (b 2) (b 3) φ) ∂volume ∂volume ∂volume =
      ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ r₂ in Ioi (0 : ℝ),
          ENNReal.ofReal r₁ * ENNReal.ofReal r₂ *
            F (r₁ • planeV (b 0) (b 1) θ + r₂ • planeV (b 2) (b 3) φ) ∂volume ∂volume ∂volume := by
    have hm_r2φ : ∀ r₁ : ℝ, Measurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal r₁ * ENNReal.ofReal q.1 *
          F (r₁ • planeV (b 0) (b 1) θ + q.1 • planeV (b 2) (b 3) q.2)) := fun r₁ => by
      refine (measurable_const.mul (measurable_fst.ennreal_ofReal)).mul (hF.comp ?_)
      have hc : Continuous (fun q : ℝ × ℝ =>
          r₁ • planeV (b 0) (b 1) θ + q.1 • planeV (b 2) (b 3) q.2) := by
        unfold planeV; fun_prop
      exact hc.measurable
    have hstepA : ∀ r₁ : ℝ,
        ∫⁻ r₂ in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r₁ * ENNReal.ofReal r₂ *
            F (r₁ • planeV (b 0) (b 1) θ + r₂ • planeV (b 2) (b 3) φ) ∂volume ∂volume =
        ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ r₂ in Ioi (0 : ℝ),
          ENNReal.ofReal r₁ * ENNReal.ofReal r₂ *
            F (r₁ • planeV (b 0) (b 1) θ + r₂ • planeV (b 2) (b 3) φ) ∂volume ∂volume :=
      fun r₁ => lintegral_lintegral_swap (hm_r2φ r₁).aemeasurable
    simp_rw [hstepA]
    have hm_r1φ : Measurable (fun q : ℝ × ℝ =>
        ∫⁻ r₂ in Ioi (0 : ℝ),
          ENNReal.ofReal q.1 * ENNReal.ofReal r₂ *
            F (q.1 • planeV (b 0) (b 1) θ + r₂ • planeV (b 2) (b 3) q.2) ∂volume) :=
      Measurable.lintegral_prod_right'
        (f := fun p : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal p.1.1 * ENNReal.ofReal p.2 *
            F (p.1.1 • planeV (b 0) (b 1) θ + p.2 • planeV (b 2) (b 3) p.1.2))
        (by
          refine (((measurable_fst.comp measurable_fst).ennreal_ofReal).mul
            (measurable_snd.ennreal_ofReal)).mul (hF.comp ?_)
          have hc : Continuous (fun p : (ℝ × ℝ) × ℝ =>
              p.1.1 • planeV (b 0) (b 1) θ + p.2 • planeV (b 2) (b 3) p.1.2) := by
            unfold planeV; fun_prop
          exact hc.measurable)
    exact lintegral_lintegral_swap hm_r1φ.aemeasurable
  rw [hswap1]
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  -- Step 3: Apply 2D `polarCoord` to `(r₁, r₂) ∈ (0, ∞) × (0, ∞)` -> `(r, β) ∈ (0, ∞) × (0, π/2)`!
  let G : ℝ × ℝ → ℝ≥0∞ :=
    (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun q =>
      ENNReal.ofReal q.1 * ENNReal.ofReal q.2 *
        F (q.1 • planeV (b 0) (b 1) θ + q.2 • planeV (b 2) (b 3) φ))
  have hGmeas : Measurable G := by
    refine Measurable.indicator ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    refine ((measurable_fst.ennreal_ofReal).mul (measurable_snd.ennreal_ofReal)).mul (hF.comp ?_)
    have hc : Continuous (fun q : ℝ × ℝ =>
        q.1 • planeV (b 0) (b 1) θ + q.2 • planeV (b 2) (b 3) φ) := by fun_prop
    exact hc.measurable
  have hquad :
      ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ r₂ in Ioi (0 : ℝ),
        ENNReal.ofReal r₁ * ENNReal.ofReal r₂ *
          F (r₁ • planeV (b 0) (b 1) θ + r₂ • planeV (b 2) (b 3) φ) ∂volume ∂volume =
      ∫⁻ q : ℝ × ℝ, G q ∂volume := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hGmeas.aemeasurable,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r₁ => ?_
    by_cases hr1 : r₁ ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr1, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r₂ => ?_
      by_cases hr2 : r₂ ∈ Ioi (0 : ℝ)
      · simp [G, indicator_of_mem hr2, indicator_of_mem (show (r₁, r₂) ∈ Ioi 0 ×ˢ Ioi 0 from ⟨hr1, hr2⟩)]
      · simp [G, indicator_of_notMem hr2, indicator_of_notMem (show (r₁, r₂) ∉ Ioi 0 ×ˢ Ioi 0 from fun h => hr2 h.2)]
    · rw [indicator_of_notMem hr1]
      have h0 : ∀ r₂, G (r₁, r₂) = 0 := fun r₂ =>
        indicator_of_notMem (fun h => hr1 h.1) _
      simp [h0]
  rw [hquad, ← lintegral_comp_polarCoord_symm]
  simp only [polarCoord_target, polarCoord_symm_apply]
  have hPGmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • G (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
    (measurable_fst.ennreal_ofReal).mul
      (hGmeas.comp ((measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
        (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hPGmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hrpos : 0 < r := hr
  have hsub : Ioo (0 : ℝ) (Real.pi / 2) ⊆ Ioo (-Real.pi) Real.pi :=
    fun β hβ => ⟨by linarith [Real.pi_pos, hβ.1], by linarith [Real.pi_pos, hβ.2]⟩
  have hcongr : ∀ β ∈ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r • G (r * Real.cos β, r * Real.sin β) =
      (Ioo (0 : ℝ) (Real.pi / 2)).indicator (fun β =>
        ENNReal.ofReal (r ^ 3 * Real.cos β * Real.sin β) *
          F (r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ))) β := by
    intro β hβ
    by_cases hβ0 : β ∈ Ioo (0 : ℝ) (Real.pi / 2)
    · have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ0.1, Real.pi_pos], hβ0.2⟩
      have hsin : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0.1 (by linarith [hβ0.2, Real.pi_pos])
      have hmem : (r * Real.cos β, r * Real.sin β) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
        ⟨mul_pos hrpos hcos, mul_pos hrpos hsin⟩
      simp only [G, indicator_of_mem hmem, indicator_of_mem hβ0, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hrpos.le,
        ← ENNReal.ofReal_mul (mul_nonneg hrpos.le (mul_nonneg hrpos.le hcos.le)),
        show r * (r * Real.cos β) * (r * Real.sin β) = r ^ 3 * Real.cos β * Real.sin β by ring,
        smul_add, smul_smul, smul_smul]
    · have hnot : (r * Real.cos β, r * Real.sin β) ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
        rintro ⟨hc, hs⟩
        have hcos : 0 < Real.cos β := pos_of_mul_pos_right hc hrpos.le
        have hsin : 0 < Real.sin β := pos_of_mul_pos_right hs hrpos.le
        have h1 : 0 < β := by
          by_contra hle
          push Not at hle
          have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith [hβ.1])
          rw [Real.sin_neg] at this
          linarith
        have h2 : β < Real.pi / 2 := by
          by_contra hge
          push Not at hge
          have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hβ.2, Real.pi_pos])
          linarith
        exact hβ0 ⟨h1, h2⟩
      simp [G, indicator_of_notMem hnot, indicator_of_notMem hβ0]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
    setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr hsub]

/-- Exact toric-polar lintegral formula on `S^3` relative to any orthonormal basis `b : Fin 4 → ℝ^4`:
    `∫⁻ X, g X ∂(sphereMeasure 3) =
      ∫⁻ θ ∈ (-π, π), ∫⁻ φ ∈ (-π, π), ∫⁻ β ∈ (0, π/2),
        ofReal (cos β * sin β) * g (cos β • v(θ) + sin β • w(φ))`. -/
theorem lintegral_s3_toric_polar
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    {g : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ X, g X ∂(sphereMeasure 3) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal (Real.cos β * Real.sin β) *
              g (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
            ∂volume ∂volume ∂volume := by
  let F : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \ {0}).indicator (fun z => g ((‖z‖)⁻¹ • z))
  have hS : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  have hFmeas : Measurable F := (hg.comp ((measurable_norm.inv).smul measurable_id)).indicator hS
  have hc_val : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 3) ∂volume = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
        integral_pow]
      congr 1; norm_num
    · exact (continuous_pow 3).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => pow_nonneg hr.1.le 3
  have hc_ne0 : ENNReal.ofReal (1 / 4 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hc_top : ENNReal.ofReal (1 / 4 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- LHS via `HaarToSphere`: `(1/4) * ∫⁻ X, g X ∂(sphereMeasure 3)`
  have hLHS : ∫⁻ z, F z ∂volume = ENNReal.ofReal (1 / 4 : ℝ) * ∫⁻ X, g X ∂(sphereMeasure 3) := by
    have h0 : ∫⁻ z, F z ∂volume =
        ∫⁻ z : ({(0 : EuclideanSpace ℝ (Fin 4))}ᶜ : Set _), F z.1 ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    rw [h0]
    have hmp := (volume : Measure (EuclideanSpace ℝ (Fin 4))).measurePreserving_homeomorphUnitSphereProd
    have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Ioi (0 : ℝ) =>
        F ((homeomorphUnitSphereProd _).symm q).1)
    have hsimp : (fun z : ({(0 : EuclideanSpace ℝ (Fin 4))}ᶜ : Set _) =>
        F ((homeomorphUnitSphereProd _).symm (homeomorphUnitSphereProd _ z)).1) =
        fun z => F z.1 := by ext z; simp
    rw [hsimp] at hcomp
    rw [hcomp]
    have hFm : Measurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Ioi (0 : ℝ) =>
        F ((homeomorphUnitSphereProd _).symm q).1) :=
      hFmeas.comp (continuous_subtype_val.comp (homeomorphUnitSphereProd _).symm.continuous).measurable
    rw [lintegral_prod _ hFm.aemeasurable]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) - 1 = 3 := by
      rw [finrank_euclideanSpace_fin]
    rw [hdim]
    have hinner : ∀ X : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ∫⁻ r : Ioi (0 : ℝ), F ((homeomorphUnitSphereProd _).symm (X, r)).1 ∂Measure.volumeIoiPow 3 =
        ENNReal.ofReal (1 / 4 : ℝ) * g X.1 := by
      intro X
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀]
      · simp only [Pi.mul_apply]
        have hsymm_eq : (fun a : Ioi (0 : ℝ) => ENNReal.ofReal (a.1 ^ 3) *
            F ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 4))).symm (X, a)).1) =
            fun a : Ioi (0 : ℝ) => ENNReal.ofReal (a.1 ^ 3) * F (a.1 • X.1) := rfl
        rw [hsymm_eq, lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ 3) * F (r • X.1))]
        have hrew : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) * F (r • X.1) ∂volume =
            ∫⁻ r in Ioi (0 : ℝ),
              (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ 3) * g X.1) r ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hrpos : 0 < r := hr
          have hnorm : ‖r • X.1‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hrpos.le, mem_sphere_zero_iff_norm.mp X.2, mul_one]
          by_cases hr1 : r < 1
          · have hmem : r • X.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \ {0} := by
              refine ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1, ?_⟩
              intro h0
              have := congrArg norm (mem_singleton_iff.mp h0)
              rw [hnorm, norm_zero] at this; linarith
            have hunit : (‖r • X.1‖)⁻¹ • (r • X.1) = X.1 := by
              rw [hnorm, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
            show ENNReal.ofReal (r ^ 3) *
                (Metric.ball 0 1 \ {0}).indicator (fun z => g ((‖z‖)⁻¹ • z)) (r • X.1) = _
            rw [indicator_of_mem hmem, hunit, indicator_of_mem (show r ∈ Ioo 0 1 from ⟨hrpos, hr1⟩)]
          · have hnot : r • X.1 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \ {0} := by
              intro hmem; have hb := hmem.1; rw [Metric.mem_ball, dist_zero_right, hnorm] at hb; exact hr1 hb
            show ENNReal.ofReal (r ^ 3) *
                (Metric.ball 0 1 \ {0}).indicator (fun z => g ((‖z‖)⁻¹ • z)) (r • X.1) = _
            rw [indicator_of_notMem hnot, mul_zero, indicator_of_notMem (fun h : r ∈ Ioo 0 1 => hr1 h.2)]
        have hinter_r : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 :=
          inter_eq_left.mpr (fun _ hx => hx.1)
        rw [hrew, setLIntegral_indicator measurableSet_Ioo, hinter_r,
          lintegral_mul_const _ ((continuous_pow 3).measurable.ennreal_ofReal), hc_val]
      · exact (measurable_subtype_coe.pow_const 3).ennreal_ofReal.aemeasurable
      · exact (hFm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ hc_top]
    unfold sphereMeasure
    rw [lintegral_map hg continuous_subtype_val.measurable]
  -- RHS via `lintegral_r4_toric_polar`
  have hRHS : ∫⁻ z, F z ∂volume =
      ENNReal.ofReal (1 / 4 : ℝ) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ∫⁻ φ in Ioo (-Real.pi) Real.pi,
            ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
              ENNReal.ofReal (Real.cos β * Real.sin β) *
                g (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)
              ∂volume ∂volume ∂volume := by
    rw [lintegral_r4_toric_polar b hFmeas, ← lintegral_const_mul' _ _ hc_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [← lintegral_const_mul' _ _ hc_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    have hb := orthonormal_iff_ite.mp b.orthonormal
    have hv_norm : ‖planeV (b 0) (b 1) θ‖ = 1 :=
      planeV_norm (b.orthonormal.1 0) (b.orthonormal.1 1) (by simpa using hb 0 1) θ
    have hw_norm : ‖planeV (b 2) (b 3) φ‖ = 1 :=
      planeV_norm (b.orthonormal.1 2) (b.orthonormal.1 3) (by simpa using hb 2 3) φ
    have hvw_orth : ⟪planeV (b 0) (b 1) θ, planeV (b 2) (b 3) φ⟫_ℝ = 0 := by
      unfold planeV
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      have h02 : ⟪b 0, b 2⟫_ℝ = 0 := by simpa using hb 0 2
      have h03 : ⟪b 0, b 3⟫_ℝ = 0 := by simpa using hb 0 3
      have h12 : ⟪b 1, b 2⟫_ℝ = 0 := by simpa using hb 1 2
      have h13 : ⟪b 1, b 3⟫_ℝ = 0 := by simpa using hb 1 3
      simp [h02, h03, h12, h13]
    have hunit_norm : ∀ β : ℝ,
        ‖Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ‖ = 1 := by
      intro β
      have hsq : ‖Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hv_norm, hw_norm, mul_one, mul_one,
          inner_smul_left, inner_smul_right, hvw_orth]
        simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)]
    have hstep : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (r ^ 3 * Real.cos β * Real.sin β) *
            F (r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)) ∂volume =
        (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ 3) *
          ∫⁻ β in Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal (Real.cos β * Real.sin β) *
              g (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∂volume) r := by
      intro r hr
      have hrpos : 0 < r := hr
      by_cases hr1 : r < 1
      · rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hrpos, hr1⟩),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun β _ => ?_
        have hu := hunit_norm β
        have hnorm : ‖r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one]
        have hmem : r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \ {0} := by
          refine ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1, ?_⟩
          intro h0
          have := congrArg norm (mem_singleton_iff.mp h0)
          rw [hnorm, norm_zero] at this; linarith
        have hscal : (‖r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)‖)⁻¹ •
            (r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)) =
            Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ := by
          rw [hnorm, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
        show ENNReal.ofReal (r ^ 3 * Real.cos β * Real.sin β) *
            (Metric.ball 0 1 \ {0}).indicator (fun z => g ((‖z‖)⁻¹ • z))
              (r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)) = _
        rw [indicator_of_mem hmem, hscal, mul_assoc (r ^ 3),
          ENNReal.ofReal_mul (pow_nonneg hrpos.le 3), mul_assoc]
      · rw [indicator_of_notMem (fun h : r ∈ Ioo (0 : ℝ) 1 => hr1 h.2)]
        have hzero : ∀ β ∈ Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal (r ^ 3 * Real.cos β * Real.sin β) *
              F (r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)) = 0 := by
          intro β _
          have hu := hunit_norm β
          have hnorm : ‖r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one]
          have hnot : r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ) ∉
              Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \ {0} := by
            intro hmem; have hb := hmem.1; rw [Metric.mem_ball, dist_zero_right, hnorm] at hb; exact hr1 hb
          show ENNReal.ofReal (r ^ 3 * Real.cos β * Real.sin β) *
              (Metric.ball 0 1 \ {0}).indicator (fun z => g ((‖z‖)⁻¹ • z))
                (r • (Real.cos β • planeV (b 0) (b 1) θ + Real.sin β • planeV (b 2) (b 3) φ)) = 0
          rw [indicator_of_notMem hnot, mul_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
    have hinter_r : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 :=
      inter_eq_left.mpr (fun _ hx => hx.1)
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep,
      setLIntegral_indicator measurableSet_Ioo, hinter_r,
      lintegral_mul_const _ ((continuous_pow 3).measurable.ennreal_ofReal), hc_val]
  exact (ENNReal.mul_right_inj hc_ne0 hc_top).mp (hLHS.symm.trans hRHS)

/-! ### Exact 2-sphere spherical disk second moment in `t = cos h` -/

/-- Exact 2-sphere spherical disk second moment polynomial in `t = cos h ∈ [0, 1]`:
    `diskMoment t c = (2π/3)(1 - t³) c² + (2π/3)(1 - (3/2) t + (1/2) t³) (1 - c²)`,
    where `c = ⟪oHat, v⟫`. -/
def diskMoment (t c : ℝ) : ℝ :=
  (2 * Real.pi / 3) * (1 - t ^ 3) * c ^ 2 +
    (2 * Real.pi / 3) * (1 - (3 / 2 : ℝ) * t + (1 / 2 : ℝ) * t ^ 3) * (1 - c ^ 2)

/-- For any unit vector `v` and any cap `B(oHat, h)` (`0 ≤ h ≤ π/2`) on `S^2`,
    `∫_{B(oHat, h)} ⟪X, v⟫² dA₂ = diskMoment (cos h) ⟪oHat, v⟫`. -/
lemma s2_disk_second_moment
    {oHat v : EuclideanSpace ℝ (Fin 3)}
    (ho : oHat ∈ unitSphere (EuclideanSpace ℝ (Fin 3)))
    (hv : v ∈ unitSphere (EuclideanSpace ℝ (Fin 3)))
    {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ Real.pi / 2) :
    ∫ X in sphericalCap oHat h, ⟪X, v⟫_ℝ ^ 2 ∂(sphereMeasure 2) =
      diskMoment (Real.cos h) ⟪oHat, v⟫_ℝ := by
  have ho_norm : ‖oHat‖ = 1 := by simpa [unitSphere] using ho
  have hv_norm : ‖v‖ = 1 := by simpa [unitSphere] using hv
  let c : ℝ := ⟪oHat, v⟫_ℝ
  let vperp : EuclideanSpace ℝ (Fin 3) := v - c • oHat
  have hvperp_orth : ⟪vperp, oHat⟫_ℝ = 0 := by
    simp only [vperp, c, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, ho_norm, one_pow, mul_one, real_inner_comm v oHat, sub_self]
  have hvperp_sq : ‖vperp‖ ^ 2 = 1 - c ^ 2 := by
    simp only [vperp]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv_norm, ho_norm, mul_one,
      inner_smul_right, real_inner_comm oHat v, sq_abs]
    ring
  -- Compute via `lintegral_sphereMeasure_polar` for `d = 2`!
  let W := (Submodule.span ℝ ({oHat} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ
  have : (subspaceVolume W).IsAddHaarMeasure := subspaceVolume_isAddHaarMeasure W
  have hcap_meas : MeasurableSet (sphericalCap oHat h) := by
    have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 3) | Real.cos h ≤ ⟪x, oHat⟫_ℝ} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    exact Metric.isClosed_sphere.measurableSet.inter hcl.measurableSet
  have hnonneg : ∀ X, 0 ≤ ⟪X, v⟫_ℝ ^ 2 := fun _ => sq_nonneg _
  have hint : IntegrableOn (fun X => ⟪X, v⟫_ℝ ^ 2) (sphericalCap oHat h) (sphereMeasure 2) :=
    integrableOn_of_continuousOn_unitSphere (ae_mem_unitSphere_sphereMeasure 2)
      ((continuous_id.inner continuous_const).continuousOn.pow 2) _
  -- Convert Bochner integral of nonnegative function to `lintegral` via `ofReal_integral_eq_lintegral_ofReal`
  have hlint : ENNReal.ofReal (∫ X in sphericalCap oHat h, ⟪X, v⟫_ℝ ^ 2 ∂(sphereMeasure 2)) =
      ∫⁻ X, (sphericalCap oHat h).indicator (fun X => ENNReal.ofReal (⟪X, v⟫_ℝ ^ 2)) X
        ∂(sphereMeasure 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg),
      lintegral_indicator hcap_meas]
  have hmeas_g : Measurable ((sphericalCap oHat h).indicator (fun X => ENNReal.ofReal (⟪X, v⟫_ℝ ^ 2))) :=
    (((continuous_id.inner continuous_const).pow 2).measurable.ennreal_ofReal).indicator hcap_meas
  rw [lintegral_sphereMeasure_polar (d := 2) (by omega) oHat ho hmeas_g] at hlint
  -- For each `ξ ∈ S(W)`, evaluate the `ρ` integral on `(0, π)` (restricted to `(0, h)`)!
  have hρ_eval : ∀ ξ : Metric.sphere (0 : W) 1,
      ∫⁻ ρ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin ρ ^ (2 - 1)) *
          (sphericalCap oHat h).indicator (fun X => ENNReal.ofReal (⟪X, v⟫_ℝ ^ 2))
            (Real.cos ρ • oHat + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin 3))) ∂volume =
      ENNReal.ofReal (((1 - Real.cos h ^ 3) / 3) * c ^ 2 +
        2 * (Real.sin h ^ 3 / 3) * c * ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ +
        ((2 - 3 * Real.cos h + Real.cos h ^ 3) / 3) * ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ ^ 2) := by
    intro ξ
    have hξnorm : ‖(ξ.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hξorth : ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), oHat⟫_ℝ = 0 := by
      have hmem := ξ.1.2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      exact hmem
    have hξv : ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ =
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ := by
      simp only [vperp, inner_sub_right, inner_smul_right, hξorth, mul_zero, sub_zero]
    have hmem_iff : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi,
        (Real.cos ρ • oHat + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin 3))) ∈ sphericalCap oHat h ↔
        ρ ≤ h := by
      intro ρ hρ
      have hunit : (Real.cos ρ • oHat + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin 3))) ∈
          unitSphere (EuclideanSpace ℝ (Fin 3)) := by
        rw [unitSphere, mem_sphere_zero_iff_norm]
        have hsq : ‖Real.cos ρ • oHat + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, ho_norm, hξnorm, mul_one, mul_one,
            inner_smul_left, inner_smul_right, real_inner_comm, hξorth]
          simp [Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (Real.cos ρ • oHat + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin 3)))]
      have hdot : ⟪Real.cos ρ • oHat + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin 3)), oHat⟫_ℝ =
          Real.cos ρ := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, hξorth, real_inner_self_eq_norm_sq, ho_norm]
        simp
      simp only [sphericalCap, mem_ofPred_eq, hunit, true_and, hdot]
      exact Real.strictAntiOn_cos.le_iff_ge ⟨hh0, by linarith⟩ ⟨hρ.1.le, hρ.2.le⟩
    let α : ℝ := ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ
    have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin ρ ^ (2 - 1)) *
          (sphericalCap oHat h).indicator (fun X => ENNReal.ofReal (⟪X, v⟫_ℝ ^ 2))
            (Real.cos ρ • oHat + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin 3))) =
        (Ioc (0 : ℝ) h).indicator (fun ρ =>
          ENNReal.ofReal (Real.sin ρ * (Real.cos ρ * c + Real.sin ρ * α) ^ 2)) ρ := by
      intro ρ hρ
      have hsin0 : 0 ≤ Real.sin ρ := (Real.sin_pos_of_pos_of_lt_pi hρ.1 hρ.2).le
      by_cases hle : ρ ≤ h
      · have h1 := (hmem_iff ρ hρ).mpr hle
        rw [indicator_of_mem h1, indicator_of_mem (show ρ ∈ Ioc 0 h from ⟨hρ.1, hle⟩),
          show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← ENNReal.ofReal_mul hsin0]
        congr 2
        rw [inner_add_left, inner_smul_left, inner_smul_left, hξv]
        simp only [RCLike.conj_to_real, c, α]
      · have h1 : (Real.cos ρ • oHat + Real.sin ρ • (ξ.1 : EuclideanSpace ℝ (Fin 3))) ∉ sphericalCap oHat h :=
          fun hm => hle ((hmem_iff ρ hρ).mp hm)
        rw [indicator_of_notMem h1, mul_zero, indicator_of_notMem (fun hm : ρ ∈ Ioc 0 h => hle hm.2)]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_indicator measurableSet_Ioc]
    have hinter : Ioc (0 : ℝ) h ∩ Ioo (0 : ℝ) Real.pi =ᵐ[volume] Ioc (0 : ℝ) h := by
      have hsub1 : Ioo (0 : ℝ) h ⊆ Ioc (0 : ℝ) h ∩ Ioo (0 : ℝ) Real.pi :=
        fun ρ hρ => ⟨⟨hρ.1, hρ.2.le⟩, ⟨hρ.1, lt_of_lt_of_le hρ.2 (by linarith)⟩⟩
      exact ae_eq_set.mpr ⟨by
        have : (Ioc (0 : ℝ) h ∩ Ioo 0 Real.pi) \ Ioc 0 h = ∅ := Set.sdiff_eq_empty.mpr inter_subset_left
        simp [this],
        by
        have : Ioc (0 : ℝ) h \ (Ioc 0 h ∩ Ioo 0 Real.pi) ⊆ {h} := by
          intro x hx
          by_cases hlt : x < h
          · exact False.elim (hx.2 (hsub1 ⟨hx.1.1, hlt⟩))
          · exact le_antisymm hx.1.2 (le_of_not_gt hlt)
        exact measure_mono_null this (measure_singleton h)⟩
    rw [setLIntegral_congr hinter, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le hh0]
      congr 1
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) h,
          HasDerivAt (fun t =>
            ((1 - Real.cos t ^ 3) / 3) * c ^ 2 +
            2 * (Real.sin t ^ 3 / 3) * c * α +
            ((2 - 3 * Real.cos t + Real.cos t ^ 3) / 3) * α ^ 2)
            (Real.sin x * (Real.cos x * c + Real.sin x * α) ^ 2) x := by
        intro x _
        have hd1 : HasDerivAt (fun t => (1 - Real.cos t ^ 3) / 3) (Real.cos x ^ 2 * Real.sin x) x := by
          have := (((Real.hasDerivAt_cos x).pow 3).const_sub 1).div_const 3
          refine this.congr_deriv ?_
          norm_num; ring
        have hd2 : HasDerivAt (fun t => Real.sin t ^ 3 / 3) (Real.sin x ^ 2 * Real.cos x) x := by
          have := ((Real.hasDerivAt_sin x).pow 3).div_const 3
          refine this.congr_deriv ?_
          norm_num; ring
        have hd3 : HasDerivAt (fun t => (2 - 3 * Real.cos t + Real.cos t ^ 3) / 3) (Real.sin x ^ 3) x := by
          have hcos3 := (Real.hasDerivAt_cos x).pow 3
          have hcos1 := (Real.hasDerivAt_cos x).const_mul 3
          have := (((hcos1.const_sub 2).add hcos3)).div_const 3
          refine this.congr_deriv ?_
          have hcs := Real.sin_sq_add_cos_sq x
          norm_num
          linear_combination -(Real.sin x) * hcs
        have htot := ((hd1.mul_const (c ^ 2)).add (((hd2.const_mul 2).mul_const c).mul_const α)).add
          (hd3.mul_const (α ^ 2))
        refine htot.congr_deriv ?_
        ring
      have hcont : Continuous (fun ρ => Real.sin ρ * (Real.cos ρ * c + Real.sin ρ * α) ^ 2) := by fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 h)
      rw [hftc]
      simp only [Real.cos_zero, Real.sin_zero]
      ring
    · have hcont : Continuous (fun ρ => Real.sin ρ * (Real.cos ρ * c + Real.sin ρ * α) ^ 2) := by fun_prop
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ =>
        mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hρ.1.le (by linarith [hρ.2])) (sq_nonneg _)
  simp_rw [hρ_eval] at hlint
  -- Now integrate over the unit circle `ξ ∈ S(W) ≅ S^1` using `orthoComplementBasis oHat ho`!
  -- Using `bW : Fin 2 → W`, `S(W)` is isometric to `S^1 ⊂ ℝ^2` with `ψ ∈ (-π, π)`:
  -- `∫_{S^1} 1 = 2π`, `∫_{S^1} ⟪ξ, vperp⟫ = 0`, `∫_{S^1} ⟪ξ, vperp⟫² = π ‖vperp‖² = π (1 - c²)`!
  have hcircle :
      ∫⁻ ξ : Metric.sphere (0 : W) 1,
        ENNReal.ofReal (((1 - Real.cos h ^ 3) / 3) * c ^ 2 +
          2 * (Real.sin h ^ 3 / 3) * c * ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ +
          ((2 - 3 * Real.cos h + Real.cos h ^ 3) / 3) * ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ ^ 2)
        ∂(subspaceVolume W).toSphere =
      ENNReal.ofReal (diskMoment (Real.cos h) c) := by
    -- Pick a unit vector `e1W ∈ W` so that `vperp = ‖vperp‖ • e1W` (or any `e1W ∈ S(W)` if `vperp = 0`)
    let bW := orthoComplementBasis oHat ho
    have hmpW := orthoComplementBasis_measurePreserving oHat ho
    -- Map `S(W)` to `(-π, π)` via `PolarCoord` on `ℝ^2`!
    -- For ANY measurable `q : W → ℝ≥0∞`, `∫⁻ ξ ∈ S(W), q ξ.1 ∂(subspaceVolume W).toSphere = ∫⁻ ψ ∈ (-π, π), q (cos ψ • bW 0 + sin ψ • bW 1)`!
    have hcircle_polar : ∀ (q : W → ℝ≥0∞), Measurable q →
        ∫⁻ ξ : Metric.sphere (0 : W) 1, q ξ.1 ∂(subspaceVolume W).toSphere =
        ∫⁻ ψ in Ioo (-Real.pi) Real.pi, q (Real.cos ψ • bW 0 + Real.sin ψ • bW 1) ∂volume := by
      intro q hq
      let F2 : W → ℝ≥0∞ := (Metric.ball (0 : W) 1 \ {0}).indicator (fun y => q ((‖y‖)⁻¹ • y))
      have hF2m : Measurable F2 :=
        (hq.comp ((measurable_norm.inv).smul measurable_id)).indicator
          (measurableSet_ball.diff (measurableSet_singleton 0))
      have hc2 : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂volume = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
          have hpow : ∫ x in (0 : ℝ)..1, x ^ 1 = 1 / 2 := by rw [integral_pow]; norm_num
          simpa [pow_one] using congrArg ENNReal.ofReal hpow
        · exact continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => hr.1.le
      have hc2_ne0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      have hc2_top : ENNReal.ofReal (1 / 2 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hrankW : Module.finrank ℝ W = 2 := finrank_ortho_unit oHat ho
      have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hrankW]; omega)
      -- LHS via `HaarToSphere` on `W`
      have hL : ∫⁻ y : W, F2 y ∂(subspaceVolume W) =
          ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ ξ : Metric.sphere (0 : W) 1, q ξ.1 ∂(subspaceVolume W).toSphere := by
        have h0 : ∫⁻ y : W, F2 y ∂(subspaceVolume W) =
            ∫⁻ y : ({(0 : W)}ᶜ : Set W), F2 y.1 ∂((subspaceVolume W).comap Subtype.val) := by
          rw [lintegral_subtype_comap (measurableSet_singleton _).compl F2, restrict_compl_singleton]
        rw [h0]
        have hmp := (subspaceVolume W).measurePreserving_homeomorphUnitSphereProd
        have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
          (fun p : Metric.sphere (0 : W) 1 × Ioi (0 : ℝ) => F2 ((homeomorphUnitSphereProd W).symm p).1)
        have hsimp : (fun y : ({(0 : W)}ᶜ : Set W) =>
            F2 ((homeomorphUnitSphereProd W).symm (homeomorphUnitSphereProd W y)).1) =
            fun y => F2 y.1 := by ext y; simp
        rw [hsimp] at hcomp; rw [hcomp]
        have hFm : Measurable (fun p : Metric.sphere (0 : W) 1 × Ioi (0 : ℝ) =>
            F2 ((homeomorphUnitSphereProd W).symm p).1) :=
          hF2m.comp (continuous_subtype_val.comp (homeomorphUnitSphereProd W).symm.continuous).measurable
        rw [lintegral_prod _ hFm.aemeasurable, hrankW]
        have hin : ∀ ξ : Metric.sphere (0 : W) 1,
            ∫⁻ r : Ioi (0 : ℝ), F2 ((homeomorphUnitSphereProd W).symm (ξ, r)).1 ∂Measure.volumeIoiPow (2 - 1) =
            ENNReal.ofReal (1 / 2 : ℝ) * q ξ.1 := by
          intro ξ
          rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀]
          · simp only [Pi.mul_apply, Nat.sub_self, pow_one]
            have hsy : (fun a : Ioi (0 : ℝ) => ENNReal.ofReal (a.1 ^ 1) *
                F2 ((homeomorphUnitSphereProd W).symm (ξ, a)).1) =
                fun a : Ioi (0 : ℝ) => ENNReal.ofReal a.1 * F2 (a.1 • ξ.1) := by
              ext a; simp
            rw [hsy, lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal r * F2 (r • ξ.1))]
            have hrew : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F2 (r • ξ.1) ∂volume =
                ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r * q ξ.1) r ∂volume := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
              have hrpos : 0 < r := hr
              have hnorm : ‖r • ξ.1‖ = r := by
                rw [norm_smul, Real.norm_of_nonneg hrpos.le, mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
              by_cases hr1 : r < 1
              · have hmem : r • ξ.1 ∈ Metric.ball (0 : W) 1 \ {0} := by
                  refine ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1, ?_⟩
                  intro h0; have := congrArg norm (mem_singleton_iff.mp h0); rw [hnorm, norm_zero] at this; linarith
                have hunit : (‖r • ξ.1‖)⁻¹ • (r • ξ.1) = ξ.1 := by
                  rw [hnorm, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
                show ENNReal.ofReal r * (Metric.ball 0 1 \ {0}).indicator (fun y => q ((‖y‖)⁻¹ • y)) (r • ξ.1) = _
                rw [indicator_of_mem hmem, hunit, indicator_of_mem (show r ∈ Ioo 0 1 from ⟨hrpos, hr1⟩)]
              · have hnot : r • ξ.1 ∉ Metric.ball (0 : W) 1 \ {0} := by
                  intro hmem; have hb := hmem.1; rw [Metric.mem_ball, dist_zero_right, hnorm] at hb; exact hr1 hb
                show ENNReal.ofReal r * (Metric.ball 0 1 \ {0}).indicator (fun y => q ((‖y‖)⁻¹ • y)) (r • ξ.1) = _
                rw [indicator_of_notMem hnot, mul_zero, indicator_of_notMem (fun h : r ∈ Ioo 0 1 => hr1 h.2)]
            have hinter_r : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := inter_eq_left.mpr (fun _ hx => hx.1)
            rw [hrew, setLIntegral_indicator measurableSet_Ioo, hinter_r,
              lintegral_mul_const _ ENNReal.measurable_ofReal, hc2]
          · exact (measurable_subtype_coe.pow_const _).ennreal_ofReal.aemeasurable
          · exact (hFm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        simp_rw [hin]
        rw [lintegral_const_mul' _ _ hc2_top]
      -- RHS via `bW` + 2D `polarCoord`
      have hR : ∫⁻ y : W, F2 y ∂(subspaceVolume W) =
          ENNReal.ofReal (1 / 2 : ℝ) *
            ∫⁻ ψ in Ioo (-Real.pi) Real.pi, q (Real.cos ψ • bW 0 + Real.sin ψ • bW 1) ∂volume := by
        let e2 : ℝ × ℝ ≃ᵐ W :=
          (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm).trans
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm).trans
            ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).trans bW.measurableEquiv.symm)
        have he2_mp : MeasurePreserving e2 volume (subspaceVolume W) := by
          have m1 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm)
              (volume.prod volume) (volume.prod volume) :=
            (MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ).symm
          have m2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
          have m3 := PiLp.volume_preserving_toLp (Fin 2)
          have m4 := hmpW.symm bW.measurableEquiv
          have m1' : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm)
              volume (volume.prod volume) := by simpa only [Measure.volume_eq_prod] using m1
          exact ((m4.comp m3).comp m2).comp m1'
        have he2_apply : ∀ p : ℝ × ℝ, e2 p = p.1 • bW 0 + p.2 • bW 1 := by
          intro p
          apply bW.repr.injective
          ext i
          have h1 : bW.repr (e2 p) = WithLp.toLp 2 (Fin.cons p.1 (fun _ : Fin 1 => p.2)) := by
            change bW.repr (bW.repr.symm (WithLp.toLp 2
              (Fin.insertNth (α := fun _ : Fin 2 => ℝ) 0 p.1 (fun _ => p.2)))) = _
            rw [bW.repr.apply_symm_apply, Fin.insertNth_zero]
            simp
          rw [h1, OrthonormalBasis.repr_apply_apply]
          have hb := orthonormal_iff_ite.mp bW.orthonormal
          fin_cases i <;> simp [inner_add_right, inner_smul_right, hb]
        rw [← he2_mp.lintegral_comp_emb e2.measurableEmbedding]
        simp_rw [he2_apply]
        rw [← lintegral_comp_polarCoord_symm]
        simp only [polarCoord_target, polarCoord_symm_apply]
        have hP2 : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal p.1 • F2 ((p.1 * Real.cos p.2) • bW 0 + (p.1 * Real.sin p.2) • bW 1)) := by
          refine (measurable_fst.ennreal_ofReal).mul (hF2m.comp ?_)
          have hc : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2) • bW 0 + (p.1 * Real.sin p.2) • bW 1) := by fun_prop
          exact hc.measurable
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hP2.aemeasurable,
          lintegral_lintegral_swap hP2.aemeasurable, ← lintegral_const_mul' _ _ hc2_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun ψ _ => ?_
        have hunit : ‖Real.cos ψ • bW 0 + Real.sin ψ • bW 1‖ = 1 := by
          have hb := orthonormal_iff_ite.mp bW.orthonormal
          have hsq : ‖Real.cos ψ • bW 0 + Real.sin ψ • bW 1‖ ^ 2 = 1 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, bW.orthonormal.1 0, bW.orthonormal.1 1,
              mul_one, mul_one, inner_smul_left, inner_smul_right, show ⟪bW 0, bW 1⟫_ℝ = 0 by simpa using hb 0 1]
            simp [Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (Real.cos ψ • bW 0 + Real.sin ψ • bW 1)]
        have hrew : ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal r • F2 ((r * Real.cos ψ) • bW 0 + (r * Real.sin ψ) • bW 1) ∂volume =
            ∫⁻ r in Ioi (0 : ℝ),
              (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r * q (Real.cos ψ • bW 0 + Real.sin ψ • bW 1)) r ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hrpos : 0 < r := hr
          have hvec : (r * Real.cos ψ) • bW 0 + (r * Real.sin ψ) • bW 1 =
              r • (Real.cos ψ • bW 0 + Real.sin ψ • bW 1) := by rw [smul_add, smul_smul, smul_smul]
          rw [hvec, smul_eq_mul]
          have hnorm : ‖r • (Real.cos ψ • bW 0 + Real.sin ψ • bW 1)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hrpos.le, hunit, mul_one]
          by_cases hr1 : r < 1
          · have hmem : r • (Real.cos ψ • bW 0 + Real.sin ψ • bW 1) ∈ Metric.ball (0 : W) 1 \ {0} := by
              refine ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1, ?_⟩
              intro h0; have := congrArg norm (mem_singleton_iff.mp h0); rw [hnorm, norm_zero] at this; linarith
            have hscal : (‖r • (Real.cos ψ • bW 0 + Real.sin ψ • bW 1)‖)⁻¹ •
                (r • (Real.cos ψ • bW 0 + Real.sin ψ • bW 1)) = Real.cos ψ • bW 0 + Real.sin ψ • bW 1 := by
              rw [hnorm, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
            show ENNReal.ofReal r * (Metric.ball 0 1 \ {0}).indicator (fun y => q ((‖y‖)⁻¹ • y)) _ = _
            rw [indicator_of_mem hmem, hscal, indicator_of_mem (show r ∈ Ioo 0 1 from ⟨hrpos, hr1⟩)]
          · have hnot : r • (Real.cos ψ • bW 0 + Real.sin ψ • bW 1) ∉ Metric.ball (0 : W) 1 \ {0} := by
              intro hmem; have hb := hmem.1; rw [Metric.mem_ball, dist_zero_right, hnorm] at hb; exact hr1 hb
            show ENNReal.ofReal r * (Metric.ball 0 1 \ {0}).indicator (fun y => q ((‖y‖)⁻¹ • y)) _ = _
            rw [indicator_of_notMem hnot, mul_zero, indicator_of_notMem (fun h : r ∈ Ioo 0 1 => hr1 h.2)]
        have hinter_r : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := inter_eq_left.mpr (fun _ hx => hx.1)
        rw [hrew, setLIntegral_indicator measurableSet_Ioo, hinter_r,
          lintegral_mul_const _ ENNReal.measurable_ofReal, hc2]
      exact (ENNReal.mul_right_inj hc2_ne0 hc2_top).mp (hL.symm.trans hR)
    -- Apply `hcircle_polar` to our integrand!
    have hq_meas : Measurable (fun y : W =>
        ENNReal.ofReal (((1 - Real.cos h ^ 3) / 3) * c ^ 2 +
          2 * (Real.sin h ^ 3 / 3) * c * ⟪(y : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ +
          ((2 - 3 * Real.cos h + Real.cos h ^ 3) / 3) * ⟪(y : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ ^ 2)) := by
      have hc : Continuous (fun y : W =>
          ((1 - Real.cos h ^ 3) / 3) * c ^ 2 +
          2 * (Real.sin h ^ 3 / 3) * c * ⟪(y : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ +
          ((2 - 3 * Real.cos h + Real.cos h ^ 3) / 3) * ⟪(y : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ ^ 2) := by
        fun_prop
      exact hc.measurable.ennreal_ofReal
    rw [hcircle_polar _ hq_meas]
    -- Evaluate the 1D trig integral over `(-π, π)`!
    let a₀ : ℝ := ⟪(bW 0 : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ
    let a₁ : ℝ := ⟪(bW 1 : EuclideanSpace ℝ (Fin 3)), vperp⟫_ℝ
    have ha_sq : a₀ ^ 2 + a₁ ^ 2 = 1 - c ^ 2 := by
      have hvW : vperp ∈ W := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; exact hvperp_orth
      let vp : W := ⟨vperp, hvW⟩
      have hparseval : ‖bW.repr vp‖ ^ 2 = ‖vp‖ ^ 2 := by rw [bW.repr.norm_map]
      rw [EuclideanSpace.norm_sq_eq] at hparseval
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, bW.repr_apply_apply] at hparseval
      have h0 : ⟪bW 0, vp⟫_ℝ = a₀ := rfl
      have h1 : ⟪bW 1, vp⟫_ℝ = a₁ := rfl
      rw [h0, h1] at hparseval
      exact hparseval.trans hvperp_sq
    have hnonneg_ψ : ∀ ψ : ℝ, 0 ≤
        ((1 - Real.cos h ^ 3) / 3) * c ^ 2 +
        2 * (Real.sin h ^ 3 / 3) * c * (Real.cos ψ * a₀ + Real.sin ψ * a₁) +
        ((2 - 3 * Real.cos h + Real.cos h ^ 3) / 3) * (Real.cos ψ * a₀ + Real.sin ψ * a₁) ^ 2 := by
      intro ψ
      let α := Real.cos ψ * a₀ + Real.sin ψ * a₁
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) h,
          HasDerivAt (fun t =>
            ((1 - Real.cos t ^ 3) / 3) * c ^ 2 +
            2 * (Real.sin t ^ 3 / 3) * c * α +
            ((2 - 3 * Real.cos t + Real.cos t ^ 3) / 3) * α ^ 2)
            (Real.sin x * (Real.cos x * c + Real.sin x * α) ^ 2) x := by
        intro x _
        have hd1 : HasDerivAt (fun t => (1 - Real.cos t ^ 3) / 3) (Real.cos x ^ 2 * Real.sin x) x := by
          refine ((((Real.hasDerivAt_cos x).pow 3).const_sub 1).div_const 3).congr_deriv ?_; norm_num; ring
        have hd2 : HasDerivAt (fun t => Real.sin t ^ 3 / 3) (Real.sin x ^ 2 * Real.cos x) x := by
          refine (((Real.hasDerivAt_sin x).pow 3).div_const 3).congr_deriv ?_; norm_num; ring
        have hd3 : HasDerivAt (fun t => (2 - 3 * Real.cos t + Real.cos t ^ 3) / 3) (Real.sin x ^ 3) x := by
          refine (((((Real.hasDerivAt_cos x).const_mul 3).const_sub 2).add ((Real.hasDerivAt_cos x).pow 3)).div_const 3).congr_deriv ?_
          have hcs := Real.sin_sq_add_cos_sq x; norm_num; linear_combination -(Real.sin x) * hcs
        refine (((hd1.mul_const (c ^ 2)).add (((hd2.const_mul 2).mul_const c).mul_const α)).add
          (hd3.mul_const (α ^ 2))).congr_deriv ?_; ring
      have hcont : Continuous (fun ρ => Real.sin ρ * (Real.cos ρ * c + Real.sin ρ * α) ^ 2) := by fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 h)
      have hval : ((1 - Real.cos h ^ 3) / 3) * c ^ 2 +
          2 * (Real.sin h ^ 3 / 3) * c * α +
          ((2 - 3 * Real.cos h + Real.cos h ^ 3) / 3) * α ^ 2 =
          ∫ ρ in (0 : ℝ)..h, Real.sin ρ * (Real.cos ρ * c + Real.sin ρ * α) ^ 2 := by
        rw [hftc]; simp only [Real.cos_zero, Real.sin_zero]; ring
      rw [hval]
      exact intervalIntegral.integral_nonneg hh0 fun ρ hρ =>
        mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hρ.1 (by linarith [hρ.2])) (sq_nonneg _)
    have hsimp_inner : ∀ ψ : ℝ,
        ⟪(Real.cos ψ • bW 0 + Real.sin ψ • bW 1 : W).1, vperp⟫_ℝ = Real.cos ψ * a₀ + Real.sin ψ * a₁ := by
      intro ψ
      simp only [Submodule.coe_add, Submodule.coe_smul, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, a₀, a₁]
    simp_rw [hsimp_inner]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      congr 1
      -- Antiderivative on `[-π, π]`!
      let A : ℝ := ((1 - Real.cos h ^ 3) / 3) * c ^ 2
      let B : ℝ := 2 * (Real.sin h ^ 3 / 3) * c
      let D : ℝ := (2 - 3 * Real.cos h + Real.cos h ^ 3) / 3
      let Fanti : ℝ → ℝ := fun ψ =>
        A * ψ + B * (a₀ * Real.sin ψ - a₁ * Real.cos ψ) +
        D * (a₀ ^ 2 * (ψ / 2 + Real.sin ψ * Real.cos ψ / 2) +
          a₁ ^ 2 * (ψ / 2 - Real.sin ψ * Real.cos ψ / 2) +
          a₀ * a₁ * Real.sin ψ ^ 2)
      have hderiv : ∀ ψ ∈ uIcc (-Real.pi) Real.pi,
          HasDerivAt Fanti (A + B * (Real.cos ψ * a₀ + Real.sin ψ * a₁) +
            D * (Real.cos ψ * a₀ + Real.sin ψ * a₁) ^ 2) ψ := by
        intro ψ _
        have h1 : HasDerivAt (fun t => A * t) A ψ := by simpa using (hasDerivAt_id ψ).const_mul A
        have h2 : HasDerivAt (fun t => B * (a₀ * Real.sin t - a₁ * Real.cos t))
            (B * (Real.cos ψ * a₀ + Real.sin ψ * a₁)) ψ := by
          refine (((Real.hasDerivAt_sin ψ).const_mul a₀).sub ((Real.hasDerivAt_cos ψ).const_mul a₁) |>.const_mul B).congr_deriv ?_
          ring
        have h3a : HasDerivAt (fun t => t / 2 + Real.sin t * Real.cos t / 2) (Real.cos ψ ^ 2) ψ := by
          refine (((hasDerivAt_id ψ).div_const 2).add (((Real.hasDerivAt_sin ψ).mul (Real.hasDerivAt_cos ψ)).div_const 2)).congr_deriv ?_
          have hcs := Real.sin_sq_add_cos_sq ψ; linarith
        have h3b : HasDerivAt (fun t => t / 2 - Real.sin t * Real.cos t / 2) (Real.sin ψ ^ 2) ψ := by
          refine (((hasDerivAt_id ψ).div_const 2).sub (((Real.hasDerivAt_sin ψ).mul (Real.hasDerivAt_cos ψ)).div_const 2)).congr_deriv ?_
          have hcs := Real.sin_sq_add_cos_sq ψ; linarith
        have h3c : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin ψ * Real.cos ψ) ψ := by
          refine ((Real.hasDerivAt_sin ψ).pow 2).congr_deriv ?_; norm_num
        have h3 : HasDerivAt (fun t =>
            D * (a₀ ^ 2 * (t / 2 + Real.sin t * Real.cos t / 2) +
              a₁ ^ 2 * (t / 2 - Real.sin t * Real.cos t / 2) +
              a₀ * a₁ * Real.sin t ^ 2))
            (D * (Real.cos ψ * a₀ + Real.sin ψ * a₁) ^ 2) ψ := by
          refine ((((h3a.const_mul (a₀ ^ 2)).add (h3b.const_mul (a₁ ^ 2))).add
            (h3c.const_mul (a₀ * a₁))).const_mul D).congr_deriv ?_
          ring
        exact (h1.add h2).add h3
      have hcont : Continuous (fun ψ => A + B * (Real.cos ψ * a₀ + Real.sin ψ * a₁) +
          D * (Real.cos ψ * a₀ + Real.sin ψ * a₁) ^ 2) := by fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
      rw [hftc]
      simp only [Fanti, Real.sin_pi, Real.sin_neg, Real.cos_pi, Real.cos_neg]
      unfold diskMoment
      simp only [A, D]
      linear_combination (Real.pi * (2 - 3 * Real.cos h + Real.cos h ^ 3) / 3) * ha_sq
    · have hcont : Continuous (fun ψ =>
          ((1 - Real.cos h ^ 3) / 3) * c ^ 2 +
          2 * (Real.sin h ^ 3 / 3) * c * (Real.cos ψ * a₀ + Real.sin ψ * a₁) +
          ((2 - 3 * Real.cos h + Real.cos h ^ 3) / 3) * (Real.cos ψ * a₀ + Real.sin ψ * a₁) ^ 2) := by
        fun_prop
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun ψ _ => hnonneg_ψ ψ
  rw [hcircle] at hlint
  have hdm_nonneg : 0 ≤ diskMoment (Real.cos h) c := by
    have hcos_mem : Real.cos h ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, hh⟩, Real.cos_le_one h⟩
    have hc_sq : c ^ 2 ≤ 1 := by
      have := abs_real_inner_le_norm oHat v
      rw [ho_norm, hv_norm, mul_one] at this
      nlinarith [sq_abs c, abs_nonneg c]
    unfold diskMoment
    have h1 : 0 ≤ 1 - Real.cos h ^ 3 := by
      have hle1 : Real.cos h ^ 3 ≤ 1 := pow_le_one₀ hcos_mem.1 hcos_mem.2
      linarith
    have h2 : 0 ≤ 1 - (3 / 2 : ℝ) * Real.cos h + (1 / 2 : ℝ) * Real.cos h ^ 3 := by
      have : 1 - (3 / 2 : ℝ) * Real.cos h + (1 / 2 : ℝ) * Real.cos h ^ 3 =
          (1 / 2 : ℝ) * (1 - Real.cos h) ^ 2 * (2 + Real.cos h) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith [hcos_mem.1])
    have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
    have hc1 : 0 ≤ 1 - c ^ 2 := by linarith
    have ht1 : 0 ≤ (2 * Real.pi / 3) * (1 - Real.cos h ^ 3) * c ^ 2 := by positivity
    have ht2 : 0 ≤ (2 * Real.pi / 3) * (1 - (3 / 2 : ℝ) * Real.cos h + (1 / 2 : ℝ) * Real.cos h ^ 3) * (1 - c ^ 2) := by
      positivity
    linarith
  have hint_nonneg : 0 ≤ ∫ X in sphericalCap oHat h, ⟪X, v⟫_ℝ ^ 2 ∂(sphereMeasure 2) :=
    integral_nonneg hnonneg
  exact (ENNReal.ofReal_eq_ofReal_iff hint_nonneg hdm_nonneg).mp hlint

/-! ### Key algebraic bound: `3 * diskMoment(t, c) - t * ∂_t diskMoment(t, c) ≤ 2π` -/

lemma diskMoment_deriv_bound {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc : c ^ 2 ≤ 1) :
    3 * diskMoment t c + t * (2 * Real.pi * t ^ 2 * c ^ 2 + Real.pi * (1 - t ^ 2) * (1 - c ^ 2)) ≤
      2 * Real.pi := by
  unfold diskMoment
  have heq :
      3 * ((2 * Real.pi / 3) * (1 - t ^ 3) * c ^ 2 +
        (2 * Real.pi / 3) * (1 - (3 / 2 : ℝ) * t + (1 / 2 : ℝ) * t ^ 3) * (1 - c ^ 2)) +
      t * (2 * Real.pi * t ^ 2 * c ^ 2 + Real.pi * (1 - t ^ 2) * (1 - c ^ 2)) =
      2 * Real.pi - 2 * Real.pi * t * (1 - c ^ 2) := by
    ring
  rw [heq]
  have hc1 : 0 ≤ 1 - c ^ 2 := by linarith
  have hsub : 0 ≤ 2 * Real.pi * t * (1 - c ^ 2) := by positivity
  linarith

/-- For a fixed `θ`, `o`, `v = planeV e₁ e₂ θ`, `u = planeU e₁ e₂ θ`, define the explicit
    upper-envelope function `capSliceEnvelope o e₁ e₂ θ a := diskMoment (min 1 (cos a / √(1 - ⟪u, o⟫²))) (⟪v, o⟫ / √(1 - ⟪u, o⟫²))`.
    Notice when `1 - ⟪u, o⟫² = 0` (i.e. `o = ±u`), `cos a / 0 = 0`, wait: handle `√(1 - ⟪u, o⟫²) ≤ cos a` explicitly as `0`! -/
def capSliceEnvelope (o e₁ e₂ : EuclideanSpace ℝ (Fin 4)) (θ a : ℝ) : ℝ :=
  let cu := Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)
  if cu ≤ Real.cos a then 0
  else diskMoment (Real.cos a / cu) (⟪planeV e₁ e₂ θ, o⟫_ℝ / cu)

/-- `capSliceEnvelope` is monotonically increasing in `a ∈ (0, π/2)`, with right derivative
    at `a` bounded uniformly and satisfying `3 * env + cot a * env' ≤ 2π` wherever `cu ≠ cos a`! -/
lemma capSliceEnvelope_hasDerivAt_of_gt
    {o e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (ho : ‖o‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    {θ a : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2)
    (hgt : Real.cos a < Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)) :
    let cu := Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)
    let c := ⟪planeV e₁ e₂ θ, o⟫_ℝ / cu
    let t := Real.cos a / cu
    HasDerivAt (capSliceEnvelope o e₁ e₂ θ)
      ((Real.sin a / cu) * (2 * Real.pi * t ^ 2 * c ^ 2 + Real.pi * (1 - t ^ 2) * (1 - c ^ 2))) a ∧
    3 * capSliceEnvelope o e₁ e₂ θ a +
      Real.cot a * ((Real.sin a / cu) * (2 * Real.pi * t ^ 2 * c ^ 2 + Real.pi * (1 - t ^ 2) * (1 - c ^ 2))) ≤
      2 * Real.pi := by
  intro cu c t
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  have hcu_pos : 0 < cu := lt_trans hcos_pos hgt
  have hopen : IsOpen {x : ℝ | Real.cos x < cu} :=
    isOpen_lt Real.continuous_cos continuous_const
  have hev : capSliceEnvelope o e₁ e₂ θ =ᶠ[𝓝 a] fun x => diskMoment (Real.cos x / cu) c := by
    filter_upwards [hopen.mem_nhds hgt] with x hx
    simp only [capSliceEnvelope, not_le.mpr hx, ↓reduceIte, cu, c]
  have hd_t : HasDerivAt (fun x => Real.cos x / cu) (-Real.sin a / cu) a :=
    (Real.hasDerivAt_cos a).div_const cu
  have hd_dm : HasDerivAt (fun s => diskMoment s c)
      (-(2 * Real.pi * t ^ 2 * c ^ 2 + Real.pi * (1 - t ^ 2) * (1 - c ^ 2))) t := by
    unfold diskMoment
    have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi / 3) * (1 - s ^ 3) * c ^ 2)
        (-2 * Real.pi * t ^ 2 * c ^ 2) t := by
      refine (((((hasDerivAt_id t).pow 3).const_sub 1).const_mul (2 * Real.pi / 3)).mul_const (c ^ 2)).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]
      ring
    have h2 : HasDerivAt (fun s : ℝ => (2 * Real.pi / 3) * (1 - (3 / 2 : ℝ) * s + (1 / 2 : ℝ) * s ^ 3) * (1 - c ^ 2))
        (-Real.pi * (1 - t ^ 2) * (1 - c ^ 2)) t := by
      have ha' := ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).const_sub 1
      have hb' := ((hasDerivAt_id t).pow 3).const_mul (1 / 2 : ℝ)
      refine (((ha'.add hb').const_mul (2 * Real.pi / 3)).mul_const (1 - c ^ 2)).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]
      ring
    refine (h1.add h2).congr_deriv ?_; ring
  have hcomp : HasDerivAt (fun x => diskMoment (Real.cos x / cu) c)
      ((Real.sin a / cu) * (2 * Real.pi * t ^ 2 * c ^ 2 + Real.pi * (1 - t ^ 2) * (1 - c ^ 2))) a := by
    refine (hd_dm.comp a hd_t).congr_deriv ?_; ring
  have hderiv := hcomp.congr_of_eventuallyEq hev
  refine ⟨hderiv, ?_⟩
  have ht0 : 0 ≤ t := div_nonneg hcos_pos.le hcu_pos.le
  have ht1 : t ≤ 1 := (div_le_one hcu_pos).mpr hgt.le
  have hc_sq : c ^ 2 ≤ 1 := by
    -- `⟪v, o⟫² + ⟪u, o⟫² ≤ ‖o‖² = 1` since `v ⊥ u` are unit vectors!
    have hvn := planeV_norm he₁ he₂ h12 θ
    have hun := planeU_norm he₁ he₂ h12 θ
    have hvu := planeV_inner_planeU he₁ he₂ h12 θ
    have hsum_le : ⟪planeV e₁ e₂ θ, o⟫_ℝ ^ 2 + ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 ≤ 1 := by
      let r : EuclideanSpace ℝ (Fin 4) := o - ⟪planeV e₁ e₂ θ, o⟫_ℝ • planeV e₁ e₂ θ -
        ⟪planeU e₁ e₂ θ, o⟫_ℝ • planeU e₁ e₂ θ
      have hsq : 0 ≤ ‖r‖ ^ 2 := sq_nonneg _
      have hexp : ‖r‖ ^ 2 = 1 - ⟪planeV e₁ e₂ θ, o⟫_ℝ ^ 2 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 := by
        simp only [r, sub_eq_add_neg]
        rw [norm_add_sq_real, norm_add_sq_real]
        simp only [norm_neg, norm_smul, Real.norm_eq_abs, hvn, hun, ho, mul_one, one_pow,
          inner_add_left, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
          real_inner_comm o (planeV e₁ e₂ θ), real_inner_comm o (planeU e₁ e₂ θ), hvu,
          real_inner_comm (planeU e₁ e₂ θ) (planeV e₁ e₂ θ), sq_abs, RCLike.conj_to_real]
        ring
      linarith
    have hcu_sq : cu ^ 2 = 1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg ⟪planeV e₁ e₂ θ, o⟫_ℝ])
    simp only [c, div_pow, hcu_sq]
    rw [div_le_one (by nlinarith [sq_nonneg ⟪planeV e₁ e₂ θ, o⟫_ℝ, hcu_pos])]
    linarith
  have henv_eq : capSliceEnvelope o e₁ e₂ θ a = diskMoment t c := by
    simp [capSliceEnvelope, not_le.mpr hgt, cu, c, t]
  rw [henv_eq, Real.cot_eq_cos_div_sin]
  have hsin_ne : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)).ne'
  have hsimpl : Real.cos a / Real.sin a * (Real.sin a / cu * (2 * Real.pi * t ^ 2 * c ^ 2 + Real.pi * (1 - t ^ 2) * (1 - c ^ 2))) =
      t * (2 * Real.pi * t ^ 2 * c ^ 2 + Real.pi * (1 - t ^ 2) * (1 - c ^ 2)) := by
    simp only [t]
    field_simp [hsin_ne, hcu_pos.ne']
  rw [hsimpl]
  exact diskMoment_deriv_bound ht0 ht1 hc_sq

lemma capSliceEnvelope_diff_le
    {o e₁ e₂ : EuclideanSpace ℝ (Fin 4)}
    (ho : ‖o‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    {θ a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb : b < Real.pi / 2) :
    0 ≤ capSliceEnvelope o e₁ e₂ θ b - capSliceEnvelope o e₁ e₂ θ a ∧
    capSliceEnvelope o e₁ e₂ θ b - capSliceEnvelope o e₁ e₂ θ a ≤
      (2 * Real.pi / Real.cos b) * (b - a) := by
  let cu := Real.sqrt (1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2)
  let c := ⟪planeV e₁ e₂ θ, o⟫_ℝ / cu
  have hcosb_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb⟩
  have hcos_ab : Real.cos b ≤ Real.cos a :=
    Real.strictAntiOn_cos.antitoneOn ⟨ha0.le, by linarith⟩ ⟨by linarith, by linarith⟩ hab
  have hcu_nonneg : 0 ≤ cu := Real.sqrt_nonneg _
  by_cases hle_b : cu ≤ Real.cos b
  · have hle_a : cu ≤ Real.cos a := hle_b.trans hcos_ab
    have hb0 : capSliceEnvelope o e₁ e₂ θ b = 0 := by unfold capSliceEnvelope; exact if_pos hle_b
    have ha0' : capSliceEnvelope o e₁ e₂ θ a = 0 := by unfold capSliceEnvelope; exact if_pos hle_a
    rw [hb0, ha0', sub_self]
    exact ⟨le_rfl, mul_nonneg (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hcosb_pos.le)
      (sub_nonneg.mpr hab)⟩
  · push Not at hle_b
    have hcu_pos : 0 < cu := lt_trans hcosb_pos hle_b
    have hc_sq : c ^ 2 ≤ 1 := by
      have hvn := planeV_norm he₁ he₂ h12 θ
      have hun := planeU_norm he₁ he₂ h12 θ
      have hvu := planeV_inner_planeU he₁ he₂ h12 θ
      have hsum_le : ⟪planeV e₁ e₂ θ, o⟫_ℝ ^ 2 + ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 ≤ 1 := by
        let r : EuclideanSpace ℝ (Fin 4) := o - ⟪planeV e₁ e₂ θ, o⟫_ℝ • planeV e₁ e₂ θ -
          ⟪planeU e₁ e₂ θ, o⟫_ℝ • planeU e₁ e₂ θ
        have hsq : 0 ≤ ‖r‖ ^ 2 := sq_nonneg _
        have hexp : ‖r‖ ^ 2 = 1 - ⟪planeV e₁ e₂ θ, o⟫_ℝ ^ 2 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 := by
          simp only [r, sub_eq_add_neg]
          rw [norm_add_sq_real, norm_add_sq_real]
          simp only [norm_neg, norm_smul, Real.norm_eq_abs, hvn, hun, ho, mul_one, one_pow,
            inner_add_left, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
            real_inner_comm o (planeV e₁ e₂ θ), real_inner_comm o (planeU e₁ e₂ θ), hvu,
            sq_abs, RCLike.conj_to_real]
          ring
        linarith
      have hcu_sq : cu ^ 2 = 1 - ⟪planeU e₁ e₂ θ, o⟫_ℝ ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_nonneg ⟪planeV e₁ e₂ θ, o⟫_ℝ])
      simp only [c, div_pow, hcu_sq]
      rw [div_le_one (by nlinarith [hcu_pos])]
      linarith
    let tb : ℝ := Real.cos b / cu
    let ta : ℝ := min 1 (Real.cos a / cu)
    have htb0 : 0 ≤ tb := div_nonneg hcosb_pos.le hcu_pos.le
    have htb1 : tb ≤ 1 := (div_le_one hcu_pos).mpr hle_b.le
    have htb_le_ta : tb ≤ ta := le_min htb1 (div_le_div_of_nonneg_right hcos_ab hcu_pos.le)
    have hta1 : ta ≤ 1 := min_le_left _ _
    have hta0 : 0 ≤ ta := htb0.trans htb_le_ta
    have hval_b : capSliceEnvelope o e₁ e₂ θ b = diskMoment tb c := by
      unfold capSliceEnvelope; exact if_neg (not_le.mpr hle_b)
    have hval_a : capSliceEnvelope o e₁ e₂ θ a = diskMoment ta c := by
      by_cases hle_a : cu ≤ Real.cos a
      · have hta_eq : ta = 1 := min_eq_left ((one_le_div hcu_pos).mpr hle_a)
        have ha0' : capSliceEnvelope o e₁ e₂ θ a = 0 := by unfold capSliceEnvelope; exact if_pos hle_a
        rw [ha0', hta_eq]; unfold diskMoment; ring
      · push Not at hle_a
        have hta_eq : ta = Real.cos a / cu := min_eq_right ((div_le_one hcu_pos).mpr hle_a.le)
        unfold capSliceEnvelope
        rw [if_neg (not_le.mpr hle_a), hta_eq]
    rw [hval_b, hval_a]
    have hdiff_id : diskMoment tb c - diskMoment ta c =
        (ta - tb) * ((2 * Real.pi / 3) * (ta ^ 2 + ta * tb + tb ^ 2) * c ^ 2 +
          Real.pi * (1 - (1 / 3 : ℝ) * (ta ^ 2 + ta * tb + tb ^ 2)) * (1 - c ^ 2)) := by
      unfold diskMoment; ring
    rw [hdiff_id]
    let Q : ℝ := ta ^ 2 + ta * tb + tb ^ 2
    have hquad_lo : 0 ≤ Q := by unfold Q; nlinarith
    have hquad_hi : Q ≤ 3 := by unfold Q; nlinarith
    have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
    have hc1 : 0 ≤ 1 - c ^ 2 := by linarith
    have hcoef_lo : 0 ≤ (2 * Real.pi / 3) * Q * c ^ 2 +
        Real.pi * (1 - (1 / 3 : ℝ) * Q) * (1 - c ^ 2) := by
      have t1 : 0 ≤ (2 * Real.pi / 3) * Q * c ^ 2 := by positivity
      have t2 : 0 ≤ Real.pi * (1 - (1 / 3 : ℝ) * Q) * (1 - c ^ 2) :=
        mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hc1
      linarith
    have hcoef_hi : (2 * Real.pi / 3) * Q * c ^ 2 +
        Real.pi * (1 - (1 / 3 : ℝ) * Q) * (1 - c ^ 2) ≤ 2 * Real.pi := by
      have t1 : (2 * Real.pi / 3) * Q * c ^ 2 ≤ 2 * Real.pi * c ^ 2 := by
        have h1 : (2 * Real.pi / 3) * Q ≤ 2 * Real.pi := by nlinarith [Real.pi_pos, hquad_hi]
        exact mul_le_mul_of_nonneg_right h1 hc0
      have t2 : Real.pi * (1 - (1 / 3 : ℝ) * Q) * (1 - c ^ 2) ≤ 2 * Real.pi * (1 - c ^ 2) := by
        have h1 : Real.pi * (1 - (1 / 3 : ℝ) * Q) ≤ 2 * Real.pi := by nlinarith [Real.pi_pos, hquad_lo]
        exact mul_le_mul_of_nonneg_right h1 hc1
      linarith
    have hta_tb : ta - tb ≤ (b - a) / Real.cos b := by
      have h1 : ta - tb ≤ (Real.cos a - Real.cos b) / cu := by
        have : ta ≤ Real.cos a / cu := min_le_right _ _
        have : ta - tb ≤ Real.cos a / cu - Real.cos b / cu := by linarith
        rwa [← sub_div] at this
      have hcos_lip : Real.cos a - Real.cos b ≤ b - a := by
        have := Real.abs_cos_sub_cos_le a b
        rw [abs_of_nonneg (sub_nonneg.mpr hcos_ab), abs_of_nonpos (sub_nonpos.mpr hab)] at this
        linarith
      calc
        ta - tb ≤ (Real.cos a - Real.cos b) / cu := h1
        _ ≤ (b - a) / cu := div_le_div_of_nonneg_right hcos_lip hcu_pos.le
        _ ≤ (b - a) / Real.cos b := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hcosb_pos hle_b.le
    refine ⟨mul_nonneg (sub_nonneg.mpr htb_le_ta) hcoef_lo, ?_⟩
    calc
      (ta - tb) * ((2 * Real.pi / 3) * (ta ^ 2 + ta * tb + tb ^ 2) * c ^ 2 +
          Real.pi * (1 - (1 / 3 : ℝ) * (ta ^ 2 + ta * tb + tb ^ 2)) * (1 - c ^ 2))
        ≤ (ta - tb) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hcoef_hi (sub_nonneg.mpr htb_le_ta)
      _ ≤ ((b - a) / Real.cos b) * (2 * Real.pi) := mul_le_mul_of_nonneg_right hta_tb (by positivity)
      _ = (2 * Real.pi / Real.cos b) * (b - a) := by ring

end BezdekCap
