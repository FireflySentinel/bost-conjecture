module

public import Bost.Criterion.Simplicial.InducedBijectiveStage
public import Bost.Criterion.Simplicial.InducedBijectiveSquare
public import Bost.Criterion.Simplicial.InducedBijectiveClass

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

omit [ProperSMul G S] hc [MeasurableSpace H] [BorelSpace H] in
theorem stage_restrict_model [CompactSpace H] (X : CocompactSubspace H (S × (E.restrict H).Space))
    (y : spaceObj (G := H) ℂ X ⟶ B) :
    (show Top.space (G := H) (S × E.Space) B from Top.stage (G := H) X B y) =
      Top.stage (G := H) (show CocompactSubspace H (S × E.Space) from X) B y :=
  rfl

omit [ProperSMul G S] hc [MeasurableSpace H] [BorelSpace H] in
theorem cellToTop_restrict_model [CompactSpace H] (K : Complex G V)
    (X : Total (G := H) (E.restrict H) (S := S))
    (x : (system (E.restrict H) (S := S) ((faceType K).restrict H)).obj X ⟶ coefficient B 0) :
    (show Top.space (G := H) (S × E.Space) B from
      cellToTop (E.restrict H) B ((faceType K).restrict H) K.down (AddCommGroup.DirectLimit.of
        (fun l => ((system (E.restrict H) (S := S) ((faceType K).restrict H)).obj l ⟶
          coefficient B 0))
        ((system (E.restrict H) ((faceType K).restrict H)).precompose (coefficient B 0)) X x)) =
      Top.stage (G := H) (show CocompactSubspace H (S × E.Space) from
          skeletonPart (E.restrict H) ((faceType K).restrict H) K.down X) B
        (ofHom (toSkeletonPart (E.restrict H) ((faceType K).restrict H) K.down X) ≫
          stab.preimage (x ≫ (shiftFunctorZero (Stabilized (G := H)) ℤ).hom.app (stab.obj B))) :=
  ((cellToTop_of (E.restrict H) B ((faceType K).restrict H) K.down X x).trans
    (levelClass_eq_stage (E.restrict H) B ((faceType K).restrict H) K.down X x)).trans
    (stage_restrict_model H E B _ _)

theorem toTop_levelMap_stage (K : Complex G V) (X : Total (G := H) (E.restrict H) (S := S))
    (x : (system (E.restrict H) (S := S) ((faceType K).restrict H)).obj X ⟶ coefficient B 0) :
    toTop.{max u v,v} E (B.ind.{u,v} H) K (levelMap H E μ (Φ := (faceType K).restrict H)
        (Ψ := faceType K) (fun _ => Iff.rfl) (coefficient B 0) (AddCommGroup.DirectLimit.of
          (fun l => ((system (E.restrict H) (S := S) ((faceType K).restrict H)).obj l ⟶
            coefficient B 0))
          ((system (E.restrict H) ((faceType K).restrict H)).precompose (coefficient B 0)) X x)) =
      Top.stage (G := G) (skeletonPart E (faceType K) K.down (saturation H E X)) (B.ind.{u,v} H)
        (ofHom (toSkeletonPart E (faceType K) K.down (saturation H E X)) ≫
          stab.preimage ((stab.map (ofHom (piecePull E H ((faceType K).restrict H) (faceType K)
              (fun _ => Iff.rfl) X (saturation H E X) (saturation_spec H E X))) ≫
            (indStab.{u,v} H μ).map x) ≫
            (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj (B.ind.{u,v} H)))) :=
  (congrArg (toTop.{max u v,v} E (B.ind.{u,v} H) K) (levelMap_of H E μ (Φ := (faceType K).restrict H)
    (Ψ := faceType K) (fun _ => Iff.rfl) (coefficient B 0) X x)).trans
    ((cellToTop_of.{max u v,v} E (B.ind.{u,v} H) (faceType K) K.down (saturation H E X) _).trans
      (levelClass_eq_stage.{max u v,v} E (B.ind.{u,v} H) (faceType K) K.down (saturation H E X) _))

end Bost.Simplicial
