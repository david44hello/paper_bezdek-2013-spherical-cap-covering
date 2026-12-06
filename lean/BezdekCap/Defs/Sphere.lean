/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

noncomputable section

namespace BezdekCap

open Set
open scoped InnerProductSpace

/-- The unit sphere `S(H) = {x ∈ H | ‖x‖ = 1}` in a real inner product space `H`. -/
def unitSphere (H : Type*) [NormedAddCommGroup H] : Set H :=
  Metric.sphere (0 : H) 1

/-- The closed spherical cap `B(o, a) = {x ∈ S(H) | ⟪x, o⟫ ≥ cos a}`. -/
def sphericalCap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (o : H) (a : ℝ) : Set H :=
  {x ∈ unitSphere H | Real.cos a ≤ ⟪x, o⟫_ℝ}

/-- The rim `∂B(o, a) = {x ∈ S(H) | ⟪x, o⟫ = cos a}` of a closed spherical cap. -/
def sphericalCapRim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (o : H) (a : ℝ) : Set H :=
  {x ∈ unitSphere H | ⟪x, o⟫_ℝ = Real.cos a}

/-- A norm-closed convex cone in `H` (allowing `{0}` or `∅`). -/
def IsClosedConvexCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) : Prop :=
  IsClosed C ∧ Convex ℝ C ∧ ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C

/-- A closed spherically convex set in a closed hemisphere of `S(H)`:
    the intersection `C ∩ S(H)` of `S(H)` with a norm-closed convex cone `C`
    contained in some closed half-space `{x ∈ H | ⟪x, w⟫ ≥ 0}` with `w ∈ S(H)`. -/
def IsClosedSphericallyConvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) : Prop :=
  ∃ (C : Set H) (w : H),
    IsClosedConvexCone C ∧
    w ∈ unitSphere H ∧
    (∀ x ∈ C, (0 : ℝ) ≤ ⟪x, w⟫_ℝ) ∧
    K = C ∩ unitSphere H

/-- The spherical inradius `r(K)`: the supremum of angular radii `r ∈ [0, π]`
    of spherical balls `B(q, r)` contained in `K`, with `r(∅) = 0`. -/
def sphericalInradius {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ r ≤ Real.pi ∧ ∃ q ∈ unitSphere H, sphericalCap q r ⊆ K}

/-- A closed hemisphere `{x ∈ S(H) | ⟪x, w⟫ ≥ 0}` with inward unit normal `w`. -/
def closedHemisphere {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : H) : Set H :=
  {x ∈ unitSphere H | (0 : ℝ) ≤ ⟪x, w⟫_ℝ}

/-- A spherical lune: the intersection of two closed hemispheres with inward unit normals
    `w₁, w₂ ∈ S(H)`. -/
def sphericalLune {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w₁ w₂ : H) : Set H :=
  closedHemisphere w₁ ∩ closedHemisphere w₂

/-- The normalized contact weight `h(r) = sin r / (cos r + sin r)`, which equals
    `tan r / (1 + tan r)` on `[0, π/2)` and `1` at `r = π/2`. -/
def contactWeight (r : ℝ) : ℝ :=
  Real.sin r / (Real.cos r + Real.sin r)

/-- The dimension-free lower bound function `B(a) = 2 / (2 + cot(a/2))`. -/
def dimFreeBound (a : ℝ) : ℝ :=
  2 / (2 + Real.cot (a / 2))

/-- Steinhagen's Euclidean inradius-to-half-width factor `c_d`:
    `√d` for odd `d` and `(d + 1) / √(d + 2)` for even `d`. -/
def steinhagenFactor (d : ℕ) : ℝ :=
  if Odd d then Real.sqrt (d : ℝ) else ((d : ℝ) + 1) / Real.sqrt ((d : ℝ) + 2)

end BezdekCap
