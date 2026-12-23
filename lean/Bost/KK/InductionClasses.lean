module

public import Bost.KK.InductionNull
public import Bost.MeyerNest.ClosedInductionHom
public import Bost.Criterion.Haar.Pullback

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped BoundedContinuousFunction

namespace Bost.KK

open Statement Analytic Lafforgue.Dirac MeyerNest.ClosedInduction

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [hK : IsClosed (K : Set G)]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

local instance : SecondCountableTopology K :=
  TopologicalSpace.Subtype.secondCountableTopology (K : Set G)

local notation "P" => inducedCutoffPartition K μ hK

variable {X Y Z : Obj.{max u v} ℂ K}

abbrev inducedObjCycle (c : X.Cycle Y) : (X.ind K).Cycle (Y.ind K) :=
  inducedNormalizedCycle K μ hK P c

def inducedClassMap (x : X ⟶ Y) : X.ind K ⟶ Y.ind K :=
  inducedClass K μ hK P x

@[simp] theorem inducedClassMap_cls (c : X.Cycle Y) :
    inducedClassMap K μ (cls c) = cls (inducedObjCycle K μ c) := rfl

private theorem inducedSelfHomCycle_isHomomorphism (f : EquivHom X Y) :
    KasparovCycle.IsHomomorphismCycle (indHom K f).toHom
      (inducedObjCycle K μ (selfCycle f)).toKasparovCycle := by
  let c := selfCycle f
  refine ⟨inducedSelfModuleMap (β := Y.alg.action) K,
    inducedSelfModuleMap_surjective (β := Y.alg.action) K,fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  · intro a x
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    change f.toHom (a.val g) * (show Y.alg.carrier from x.val g) =
      ((indHom K f).toHom a).val g * (show Y.alg.carrier from x.val g)
    rfl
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
    let : c.localSelfAdjointCycle.E.StronglyContinuous := c.localSelfAdjointCycle.continuous_module
    change inducedAverageCLM K c.localSelfAdjointCycle.E μ hK P c.localSelfAdjointCycle.operator.val g
      (x.val g) = 0
    have h0 := c.localSelfAdjointCycle_operator_val_zero rfl
    rw [h0]
    exact inducedAverageCLM_zero K c.localSelfAdjointCycle.E μ hK P g (x.val g)

theorem inducedClassMap_ofHom (f : EquivHom X Y) :
    inducedClassMap K μ (ofHom f) = ofHom (indHom K f) := by
  rw [ofHom_eq_cls_selfCycle f, inducedClassMap_cls,
    ofHom_eq_of_isHomomorphismCycle (indHom K f) _
      (inducedSelfHomCycle_isHomomorphism K μ f)]

theorem inducedClassMap_id (X : Obj.{max u v} ℂ K) :
    inducedClassMap K μ (𝟙 X) = 𝟙 (X.ind K) := by
  rw [← ofHom_id,inducedClassMap_ofHom,indHom_id,ofHom_id]

theorem inducedClassMap_zero (X Y : Obj.{max u v} ℂ K) :
    inducedClassMap K μ (0 : X ⟶ Y) = 0 := by
  rw [← ofHom_zero X Y,inducedClassMap_ofHom]
  have hz : indHom K (EquivHom.zero X Y) = EquivHom.zero (X.ind K) (Y.ind K) :=
    EquivHom.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
  rw [hz,ofHom_zero]

theorem inducedObjCycle_homPullback (f : EquivHom X Y) (c : Y.Cycle Z) :
    inducedObjCycle K μ (c.homPullback f.toHom f.norm_le f.equivariant) =
      (inducedObjCycle K μ c).homPullback (indHom K f).toHom
        (indHom K f).norm_le (indHom K f).equivariant := rfl

theorem inducedClassMap_left (f : EquivHom X Y) (x : Y ⟶ Z) :
    inducedClassMap K μ (ofHom f ≫ x) = ofHom (indHom K f) ≫ inducedClassMap K μ x := by
  obtain ⟨c,rfl⟩ := cls_surjective x
  rw [Criterion.Haar.pullback_class f c,inducedClassMap_cls,inducedObjCycle_homPullback,
    inducedClassMap_cls,Criterion.Haar.pullback_class]

end Bost.KK
