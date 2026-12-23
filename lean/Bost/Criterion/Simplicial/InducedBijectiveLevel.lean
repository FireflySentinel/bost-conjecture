module

public import Bost.Criterion.Simplicial.InducedBijectiveStage
public import Bost.Criterion.Simplicial.InducedBijectiveSquare
public import Bost.Criterion.Simplicial.InducedBijectiveClass
public import Bost.Criterion.Simplicial.InducedBijectiveModel

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction Criterion.Haar

universe u v

theorem directLimit_apply_eq_comp {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)] {f : ∀ i j, i ≤ j → A i →+ A j}
    {β γ : Type*} (φ : AddCommGroup.DirectLimit A f → β) (τ : γ → β)
    (ψ : AddCommGroup.DirectLimit A f → γ)
    (h : ∀ i x, φ (AddCommGroup.DirectLimit.of A f i x) = τ (ψ (AddCommGroup.DirectLimit.of A f i x)))
    (z : AddCommGroup.DirectLimit A f) : φ z = τ (ψ z) :=
  AddCommGroup.DirectLimit.induction_on (C := fun z => φ z = τ (ψ z)) z h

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

theorem toTop_levelMap_single (K : Complex G V) (X : Total (G := H) (E.restrict H) (S := S))
    (x : (system.{max u v,v} (E.restrict H) (S := S) ((faceType.{v} K).restrict H)).obj X ⟶
      coefficient.{max u v,v} B 0) :
    toTop.{max u v,v} E (B.ind.{u,v} H) K (levelMap.{u,v} H E μ (Φ := (faceType.{v} K).restrict H)
        (Ψ := faceType.{v} K) (fun _ => Iff.rfl) (coefficient.{max u v,v} B 0)
        (AddCommGroup.DirectLimit.of
          (fun l => ((system.{max u v,v} (E.restrict H) (S := S) ((faceType.{v} K).restrict H)).obj l ⟶
            coefficient.{max u v,v} B 0))
          ((system.{max u v,v} (E.restrict H) ((faceType.{v} K).restrict H)).precompose
            (coefficient.{max u v,v} B 0)) X x)) =
      inducedTop.{u,v} H μ B (S := S × E.Space)
        (cellToTop.{max u v,v} (E.restrict H) B ((faceType.{v} K).restrict H) K.down
          (AddCommGroup.DirectLimit.of
          (fun l => ((system.{max u v,v} (E.restrict H) (S := S) ((faceType.{v} K).restrict H)).obj l ⟶
            coefficient.{max u v,v} B 0))
          ((system.{max u v,v} (E.restrict H) ((faceType.{v} K).restrict H)).precompose
            (coefficient.{max u v,v} B 0)) X x)) :=
  (toTop_levelMap_stage.{u,v} H E μ B K X x).trans
    ((stage_inducedTop_of.{u,v} H μ B (T := S × E.Space)
      (show CocompactSubspace H (S × E.Space) from
        skeletonPart.{max u v,v} (E.restrict H) ((faceType.{v} K).restrict H) K.down X)
      (skeletonPart.{max u v,v} E (faceType.{v} K) K.down (saturation.{u,v} H E X))
      (saturation_skeletonPart.{u,v} H E K X) _
      (toSkeletonPart.{max u v,v} (E.restrict H) ((faceType.{v} K).restrict H) K.down X)
      (toSkeletonPart.{max u v,v} E (faceType.{v} K) K.down (saturation.{u,v} H E X))
      (piecePull.{u,v} E H ((faceType.{v} K).restrict H) (faceType.{v} K) (fun _ => Iff.rfl) X
        (saturation.{u,v} H E X) (saturation_spec.{u,v} H E X))
      (toSkeletonPart_piecePull.{u,v} H E K X) _ (indStab_preimage.{u,v} H μ B _ x)).trans
      (congrArg (inducedTop.{u,v} H μ B (S := S × E.Space))
        (cellToTop_restrict_model.{u,v} H E B K X x).symm))

theorem toTop_levelMap (K : Complex G V)
    (z : (system.{max u v,v} (E.restrict H) (S := S) ((faceType.{v} K).restrict H)).Colim
      (coefficient.{max u v,v} B 0)) :
    toTop.{max u v,v} E (B.ind.{u,v} H) K (levelMap.{u,v} H E μ (Φ := (faceType.{v} K).restrict H)
        (Ψ := faceType.{v} K) (fun _ => Iff.rfl) (coefficient.{max u v,v} B 0) z) =
      inducedTop.{u,v} H μ B (S := S × E.Space)
        (cellToTop.{max u v,v} (E.restrict H) B ((faceType.{v} K).restrict H) K.down z) :=
  directLimit_apply_eq_comp
    (fun z => toTop.{max u v,v} E (B.ind.{u,v} H) K (levelMap.{u,v} H E μ (Φ := (faceType.{v} K).restrict H)
        (Ψ := faceType.{v} K) (fun _ => Iff.rfl) (coefficient.{max u v,v} B 0) z))
    (inducedTop.{u,v} H μ B (S := S × E.Space))
    (cellToTop.{max u v,v} (E.restrict H) B ((faceType.{v} K).restrict H) K.down)
    (fun X x => toTop_levelMap_single.{u,v} H E μ B K X x) z

end Bost.Simplicial
