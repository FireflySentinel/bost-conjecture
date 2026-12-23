module

public import Bost.KK.InductionTensorCoefficientScale
public import Bost.Criterion.Haar.CompactInducedData
public import Bost.LocallyCompact.CompactInducedAveraging
public import Mathlib.Topology.PartitionOfUnity

@[expose] public noncomputable section

open Bost.Analytic Bost.Lafforgue.Dirac Bost.Criterion.Haar
open OAI.WeakPureInfiniteness Set Filter Topology TopologicalSpace
open MeasureTheory
open scoped BoundedContinuousFunction

namespace Bost.KK.External

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [IsClosed (K : Set G)]
  {P Q : Type (max u v)} [NonUnitalCStarAlgebra P] [NonUnitalCStarAlgebra Q]
  (α : IsometricAction ℂ G P) (β : IsometricAction ℂ K Q)
  [α.PreservesStar] [β.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous]

attribute [local instance] inducedCoefficientCStar inducedTensorRestrictPreservesStar
attribute [local irreducible] spatialAmbientCStar

local notation "D" => Induced (C := Q) K β

local notation "S" => MinimalTensor P D
local notation "M" => MinimalTensor P Q

variable {R : Type w} [NonUnitalCStarAlgebra R] (j : MinimalTensor P Q →⋆ₙₐ[ℂ] R)
  (γ : IsometricAction ℂ K R) [γ.PreservesStar]
  (hj : ∀ k z, j (minimalAction (α.restrict K.subtype) β k z) = γ k (j z))

local notation "J" => Induced K γ
local notation "T" => inducedTensorRawHom K α β j γ hj

variable [MeasurableSpace K] [BorelSpace K] (hK : IsCompact (K : Set G))

omit [IsClosed (K : Set G)] in
include hK in
theorem inducedEvaluation_surjective (g : G) : Function.Surjective (inducedEvaluation K β g) := by
  intro b
  obtain ⟨f,hf⟩ := compactInducedFiberEval_surjective_of_compact β hK b
  let F := compactToInduced K hK β f
  refine ⟨inducedAction K β g F,?_⟩
  change F.val (g⁻¹*g) = b
  rw [inv_mul_cancel]
  exact hf

omit [α.StronglyContinuous] [IsClosed (K : Set G)] in
include hK in
theorem inducedTensorFiber_surjective (g : G) :
    Function.Surjective fun z : S => inducedTensorFiber K α β g z := by
  let L := inducedTensorFiber K α β g
  have hc := nonUnitalStarHom_isClosed_range L
  let t : S →ₗ[ℂ] M := (L : S →ₗ[ℂ] M)
  have hs : Submodule.span ℂ (Set.range fun p : P × Q => minimalElementary p.1 p.2) ≤
      LinearMap.range t := by
    rw [Submodule.span_le]
    rintro w ⟨⟨a,b⟩,rfl⟩
    obtain ⟨f,hf⟩ := inducedEvaluation_surjective K β hK g b
    refine ⟨minimalElementary (α g a) f,?_⟩
    change inducedTensorFiber K α β g (minimalElementary (α g a) f) = _
    rw [inducedTensorFiber_elementary,← α.mul_apply,inv_mul_cancel,α.one_apply]
    change f.val g = b at hf
    rw [hf]
  exact fun x => closure_minimal (t := Set.range L) hs hc (dense_minimalElementary x)

omit [α.StronglyContinuous] [IsClosed (K : Set G)] in
include hK in
theorem inducedTensorEval_surjective (hj_surj : Function.Surjective j) (g : G) :
    Function.Surjective fun z : S => inducedTensorEval K α β j g z :=
  hj_surj.comp (inducedTensorFiber_surjective K α β hK g)

end Bost.KK.External
