module

public import Bost.KK.Existence.TensorConnectionEquivariance

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap Bost.KK.Uniqueness Filter MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (M : HilbertModule 𝕜 B)


variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} (d : KasparovCycle α β)

local notation "M'" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "T" => c.tensorHilbert (M')
local notation "ET" => c.tensorEquivariant d.E
local notation "col" => c.generalTensorCreation (M')
local notation "amp" => c.tensorAmpHom (M')


omit [CStarRing A] in
theorem generalTensorConnection_of_compact_difference [SeparableSpace (M').V]
    (F R : (T).adjointable) (hR : c.GeneralTensorConnection d R)
    (hComp : ∀ K : (M').adjointable, K.val ∈ (M').compactOperators →
      ((F-R)*(amp) K).val ∈ (T).compactOperators) :
    c.GeneralTensorConnection d F := by
  intro x
  have h := c.tensorMixedCompact_creation_of_amplifiedCompacts (M') (F-R).val hComp x
  let X := (col) x
  let Y := (col) (d.grading.val x)
  change F.val.comp X-Y.comp c.operator.val ∈ (N).mixedCompactOperators (T)
  rw [show F.val.comp X-Y.comp c.operator.val=(F-R).val.comp X+(R.val.comp X-Y.comp c.operator.val) by
      change _ = (F.val-R.val).comp X+(_ -_)
      rw [ContinuousLinearMap.sub_comp]
      abel]
  exact ((N).mixedCompactOperators (T)).add_mem h (hR x)

end Bost.Analytic.KasparovCycle
