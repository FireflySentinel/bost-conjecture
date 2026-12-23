module

public import Bost.Criterion.Simplicial.InducedBijectiveShift

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction Criterion.Haar

universe u v

attribute [local instance] Top.group

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

attribute [local instance] inducedBijectiveLocallyCompact inducedBijectiveSecondCountable
  inducedBijectiveVertices inducedBijectiveSpace inducedBijectiveModel inducedBijectiveSuspension inducedBijectiveSuspensionSubgroup

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
  (B : Obj.{max u v} ℂ H)

omit hc in
theorem indStab_preimage {P : Obj.{max u v} ℂ H} {Q : Obj.{max u v} ℂ G}
    (p : EquivHom Q (P.ind H)) (x : stab.obj P ⟶ coefficient B 0) :
    stab.preimage ((stab.map (ofHom p) ≫ (indStab.{u,v} H μ).map x) ≫
        (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj (B.ind.{u,v} H))) =
      ofHom p ≫ (ClosedInduction.indFunctor H μ).map
        (stab.preimage (x ≫ (shiftFunctorZero (Stabilized (G := H)) ℤ).hom.app (stab.obj B))) := by
  apply stab.map_injective
  refine (stab.map_preimage _).trans (Eq.symm ?_)
  refine (stab.map_comp _ _).trans ?_
  refine (congrArg (_ ≫ ·) (indStab_stab H μ _).symm).trans ?_
  refine (congrArg (fun t => _ ≫ (indStab.{u,v} H μ).map t) (stab.map_preimage _)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact ((indStab.{u,v} H μ).map_comp _ _).trans
    (congrArg (_ ≫ ·) (indStab_shiftFunctorZero H μ B))

theorem stage_inducedTop_of {T : Type (max u v)} [TopologicalSpace T] [T2Space T]
    [LocallyCompactSpace T] [SecondCountableTopology T] [MulAction G T] [ContinuousSMul G T]
    [ProperSMul G T] [ContinuousSMul H T]
    (X : CocompactSubspace H T) (Z : CocompactSubspace G T)
    (h : ∀ (g : G) (y : X), g • (y : T) ∈ Z) {P : Obj.{max u v} ℂ H} {Q : Obj.{max u v} ℂ G}
    (x' : P ⟶ B) (q : EquivHom (spaceObj (G := H) ℂ X) P)
    (r : EquivHom (spaceObj (G := G) ℂ Z) Q) (p : EquivHom Q (P.ind H))
    (l : r.comp p = (inducedPull H X Z h).comp (ClosedInduction.indHom H q))
    (y : Q ⟶ B.ind.{u,v} H) (k : y = ofHom p ≫ (ClosedInduction.indFunctor H μ).map x') :
    Top.stage Z (B.ind.{u,v} H) (ofHom r ≫ y) =
      inducedTop H μ B (S := T) (Top.stage X B (ofHom q ≫ x')) := by
  rw [inducedTop_stage H μ B (S := T) X Z h]
  refine congrArg (Top.stage Z (B.ind.{u,v} H)) ?_
  refine (congrArg (_ ≫ ·) k).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ (ClosedInduction.indFunctor H μ).map x')
    ((ofHom_comp _ _).symm.trans ((congrArg ofHom l).trans (ofHom_comp _ _)))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact ((congrArg (· ≫ (ClosedInduction.indFunctor H μ).map x')
    (ClosedInduction.indFunctor_ofHom H μ _).symm).trans
      ((ClosedInduction.indFunctor H μ).map_comp _ _).symm)

end Bost.Simplicial
