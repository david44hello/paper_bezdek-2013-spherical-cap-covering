/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BezdekCap.Proofs.S3Ball
public import BezdekCap.Proofs.DimDescent

@[expose] public section

noncomputable section

namespace BezdekCap

open Set MeasureTheory BigOperators
open scoped InnerProductSpace

/-! ### Theorem 1.1: Sharp Spherical Cap Covering Inequality on `S^2` and `S^3` -/

/-- Sharp cap covering inequality on `S^3` (`d = 3`), parametrized over `BBLTraceStatement`. -/
theorem theorem_1_1_s3_of_trace
    (hTrace : BBLTraceStatement)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin 4)} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin 4)))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin 4)))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    a ≤ ∑ i, sphericalInradius (K i ∩ sphericalCap o a) := by
  have hclip := clipped_unclipped_equiv_proved ho ha0 ha K hK hcov
  let K' : Fin m → Set (EuclideanSpace ℝ (Fin 4)) := fun i => K i ∩ sphericalCap o a
  have hM_le_r : ∀ i : Fin m, MFunc o a (K' i) ≤ sphericalInradius (K' i) := by
    intro i
    by_cases hpos : 0 < MFunc o a (K' i)
    · exact (theorem_1_2_s3_ball_of_trace hTrace ha0 ha ho (hclip.1 i) inter_subset_right hpos).2.2.2.2
    · push Not at hpos
      exact hpos.trans (sphericalInradius_nonneg (K' i))
  calc
    a = MFunc o a (sphericalCap o a) := (MFunc_full_cap_proved ha0 ha ho).symm
    _ ≤ MFunc o a (⋃ i, K' i) := MFunc_mono ha0 ha hclip.2.1
    _ ≤ ∑ i, MFunc o a (K' i) := MFunc_finite_subadditive ha0 ha K'
    _ ≤ ∑ i, sphericalInradius (K' i) := Finset.sum_le_sum fun i _ => hM_le_r i

/-- Theorem 1.1 (Sharp cap covering on `S^2` and `S^3`), unified `d = 2 ∨ d = 3`,
    parametrized over `BBLTraceStatement`. -/
theorem theorem_1_1_s2s3_of_trace
    (hTrace : BBLTraceStatement)
    {d : ℕ} (hd : d = 2 ∨ d = 3)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi / 2)
    {o : EuclideanSpace ℝ (Fin (d + 1))} (ho : o ∈ unitSphere (EuclideanSpace ℝ (Fin (d + 1))))
    {m : ℕ} (K : Fin m → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hK : ∀ i, IsClosedSphericallyConvex (K i))
    (hcov : sphericalCap o a ⊆ ⋃ i, K i) :
    a ≤ ∑ i, sphericalInradius (K i ∩ sphericalCap o a) ∧
    ∑ i, sphericalInradius (K i ∩ sphericalCap o a) ≤ ∑ i, sphericalInradius (K i) := by
  refine ⟨?_, (clipped_unclipped_equiv_proved ho ha0 ha K hK hcov).2.2⟩
  rcases hd with rfl | rfl
  · exact remark_3_2_dimensional_descent_proved (d := 2) le_rfl ha0 ha
      (fun o' ho' m' K' hK' hcov' => theorem_1_1_s3_of_trace hTrace ha0 ha ho' K' hK' hcov')
      o ho m K hK hcov
  · exact theorem_1_1_s3_of_trace hTrace ha0 ha ho K hK hcov

end BezdekCap
