module

public import Bost.KK.Bott11.Osc.Graph
public import Bost.KK.Bott11.Osc.Generic

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology
open ContinuousLinearMap MeasureTheory Filter Bost.Amenable

namespace Bost.KK.Bott11.Osc

attribute [local irreducible] resolvent resolventD clifford coreGraph

theorem resolvent_positive (a : ℝ) (ha : 0 < a) :
    (clifford * resolventD a ha + resolventD a ha * clifford +
      (4 : ℝ) • resolvent a ha).IsPositive := by
  have h₁ (x : HZ) : -4 * ‖resolvent a ha x‖ ^ 2 ≤
      2 * ⟪resolventD a ha x, clifford (resolvent a ha x)⟫_ℝ :=
    weak_closure (z := (resolvent a ha x, resolventD a ha x)) (resolvent_mem a ha x)
  have h₂ (x : HZ) : -4 * ‖resolventD a ha x‖ ^ 2 ≤
      2 * ⟪x - (a ^ 2) • resolvent a ha x, clifford (resolventD a ha x)⟫_ℝ :=
    weak_closure (z := (resolventD a ha x, x - (a ^ 2) • resolvent a ha x))
      (resolventD_mem a ha x)
  exact positive_of_resolvent (H := HZ) clifford (resolvent a ha) (resolventD a ha) (a ^ 2)
    (sq_nonneg a) clifford_star (resolvent_star a ha) (resolventD_star a ha)
    (resolvent_square a ha) h₁ h₂

end Bost.KK.Bott11.Osc
