module

public import Bost.Criterion.Simplicial.ToTop

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest Criterion.Haar

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local instance] Top.group

local instance inducedBijectiveClassSuspension :
    (KK.suspension : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G).IsEquivalence := {}

local instance inducedBijectiveClassModel : ProperSMul G (S × E.Space) := properSMul_prod

variable (B : Obj.{u} ℂ G) (Φ : CellType G V)
  (hd : ∀ s ∈ Φ.set, ∀ t : Finset V, t ⊆ s → t.Nonempty → t ∈ Φ.set)

omit [ProperSMul G S] in
theorem levelClass_eq_stage (X : Total E (S := S)) (z : (system E (S := S) Φ).obj X ⟶ coefficient B 0) :
    levelClass E B Φ hd X z =
      Top.stage (G := G) (skeletonPart E Φ hd X) B (ofHom (toSkeletonPart E Φ hd X) ≫
        stab.preimage (z ≫ (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj B))) :=
  rfl

end Bost.Simplicial
