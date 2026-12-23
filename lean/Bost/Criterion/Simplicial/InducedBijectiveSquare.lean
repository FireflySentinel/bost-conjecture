module

public import Bost.Criterion.Simplicial.InducedBijectiveStage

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

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hH [Countable V]
  [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace H] [BorelSpace H] in
theorem saturation_skeletonPart (K : Complex G V)
    (X : Total (G := H) (E.restrict H) (S := S)) (g : G)
    (y : skeletonPart (E.restrict H) ((faceType K).restrict H) K.down X) :
    g • ((y.val.1,y.val.2) : S × E.Space) ∈ skeletonPart E (faceType K) K.down (saturation H E X) :=
  ⟨saturation_spec H E X g y.val y.prop.1,by
    change support E (g • (show E.Space from y.val.2)) ∈ K.faces
    rw [support_smul]
    exact K.smul_face g _ y.prop.2⟩

omit [MeasurableSpace H] [BorelSpace H] in
theorem toSkeletonPart_piecePull (K : Complex G V)
    (X : Total (G := H) (E.restrict H) (S := S)) :
    (toSkeletonPart E (faceType K) K.down (saturation H E X)).comp
        (piecePull E H ((faceType K).restrict H) (faceType K) (fun _ => Iff.rfl) X
          (saturation H E X) (saturation_spec H E X)) =
      (inducedPull H
        (show CocompactSubspace H (S × E.Space) from
          skeletonPart (E.restrict H) ((faceType K).restrict H) K.down X)
        (skeletonPart E (faceType K) K.down (saturation H E X))
        (saturation_skeletonPart H E K X)).comp
        (ClosedInduction.indHom H
          (toSkeletonPart (E.restrict H) ((faceType K).restrict H) K.down X)) :=
  EquivHom.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
    value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))

end Bost.Simplicial
