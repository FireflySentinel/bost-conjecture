module

public import Bost.KK.Orbit.Representation

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Filter

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
  (T : Type) [TopologicalSpace T] [DiscreteTopology T] [Countable T]
  [MulAction G T] [ContinuousSMul G T] (X : Obj.{u} 𝕜 G)

variable [Fact (IsCStar 𝕜 X.alg.carrier)]

local notation "A" => GAlgebra.carrier (Obj.alg X)
local notation "C" => C₀(T, A)
local notation "D" => selfEquivariantModule X.alg.action
local notation "M" => fun _ : T => EquivariantHilbertModule.hilbert D
local notation "H" => Coproduct.moduleSum M
local notation "W" => onSum T D

open CategoryTheory

def cycle : (obj T X).Cycle X where
  E := W
  countablyGenerated := Coproduct.countablyGenerated M (fun _ =>
    (selfHomCycle (EquivHom.id X)).countablyGenerated)
  grading := 1
  grading_star := by simp
  grading_square := mul_one _
  grading_equivariant g := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact (W).act_inv g x
  representation := rep T X
  representation_star := rep_star T X
  representation_bound := rep_bound T X
  representation_even f := by
    change 1 * rep T X f = rep T X f * 1
    rw [one_mul, mul_one]
  representation_equivariant := rep_equivariant T X
  operator := 0
  operator_odd := by simp
  compact_commutator a := by
    change ((0 : (H).V →L[𝕜] (H).V) * rep T X a - rep T X a * 0) ∈ _
    rw [zero_mul, mul_zero, sub_zero]
    exact (H).compactOperators.zero_mem
  compact_square a := by
    change ((0 : (H).V →L[𝕜] (H).V) * 0 - 1) * rep T X a ∈ _
    rw [zero_mul, zero_sub, neg_mul, one_mul]
    exact Submodule.neg_mem _ (rep_compact T X a)
  compact_adjoint a := by
    rw [star_zero]
    change ((0 : (H).V →L[𝕜] (H).V) - 0) * rep T X a ∈ _
    rw [sub_zero, zero_mul]
    exact (H).compactOperators.zero_mem
  compact_equivariance g a := by
    change ((W).translateMap g 0 - 0) * rep T X a ∈ _
    rw [map_zero, sub_zero, zero_mul]
    exact (H).compactOperators.zero_mem
  continuous_domain := (obj T X).continuous
  continuous_codomain := X.continuous
  continuous_module := by
    let : (D).StronglyContinuous := (selfHomCycle (EquivHom.id X)).continuous_module
    exact Orbit.stronglyContinuous T D
  continuous_equivariance_defect a := by
    change Continuous fun g : G => ((W).translateMap g 0 - 0) * rep T X a
    simp only [map_zero, sub_zero, zero_mul]
    exact continuous_const

variable [T2Space G] [SecondCountableTopology G]

def counit : obj T X ⟶ X := cls (cycle T X)

end Bost.KK.Orbit
