module

public import Bost.Almost.InducedClasses
public import Bost.KK.Homomorphism

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open scoped unitInterval BoundedContinuousFunction
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
    [MeasurableSpace K] [BorelSpace K] {B : Type (max u v)} [NonUnitalCStarAlgebra B] [TopologicalSpace.SeparableSpace B]
    {β : IsometricAction ℂ K B} [β.PreservesStar] [β.StronglyContinuous]
    (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G)) (P : InducedCutoffPartition K μ hK)


def inducedSelfModuleMap : InducedSections K (selfEquivariantModule β) →L[ℂ] Induced K β :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨x.val,x.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 (fun x => by rw [one_mul]; exact le_rfl)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace K] [BorelSpace K] [TopologicalSpace.SeparableSpace B] [β.StronglyContinuous] in
theorem inducedSelfModuleMap_surjective : Function.Surjective (inducedSelfModuleMap (β := β) K) :=
  fun x => ⟨⟨x.val,x.property⟩,rfl⟩

variable (hB : ∀ b : B, b ∈ closure (Submodule.span ℂ (Set.range fun p : B × B => p.1 * star p.2) : Set B))

local notation "I₀" => continuousSelfHomomorphismCycle (α := β) β (NonUnitalStarAlgHom.id ℂ B) (fun _ => le_rfl) (fun _ _ => rfl) hB

local notation "C₀" => inducedNormalizedCycle K μ hK P I₀

local instance : (I₀).localSelfAdjointCycle.E.StronglyContinuous := (I₀).localSelfAdjointCycle.continuous_module

theorem inducedNormalizedIdentity_homomorphism : KasparovCycle.IsHomomorphismCycle (NonUnitalStarAlgHom.id ℂ (Induced K β)) (C₀).toKasparovCycle := by
  refine ⟨inducedSelfModuleMap (β := β) K,inducedSelfModuleMap_surjective (β := β) K,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
  · apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    rfl
  · apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    change inducedAverageCLM K (I₀).localSelfAdjointCycle.E μ hK P (I₀).localSelfAdjointCycle.operator.val g (x.val g) = 0
    have hz := (I₀).localSelfAdjointCycle_operator_val_zero rfl
    rw [hz]
    exact inducedAverageCLM_zero K (I₀).localSelfAdjointCycle.E μ hK P g (x.val g)

end Bost.Lafforgue.Dirac
