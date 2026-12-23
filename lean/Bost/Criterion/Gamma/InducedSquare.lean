module

public import Bost.Criterion.Simplicial.Induce
public import Bost.Criterion.Gamma.Assembly
public import Bost.Criterion.Haar.Assembly
public import Bost.MeyerNest.ClosedInductionFunctor

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Haar.point Bost.Analytic.NonUnitalK Bost.Analytic.BanachAlgebraObject.kFunctor

attribute [-instance] CompactSpace.sigmaCompact

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest Criterion.Haar Criterion.Gamma

universe u v

attribute [local instance] Top.group

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] [hc : CompactSpace H]

local instance inducedAssemblyStageLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedAssemblyStageSecondCountable : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set G)

variable {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

local instance inducedAssemblyStageSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

omit [ν.InnerRegular] [IsProbabilityMeasure ν] in
theorem inducedSquare_assemble
    (g : ∀ B : Obj.{max u v} ℂ H, (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj B →+
      (reducedLift.{max u v, v} μ 0).obj (B.ind.{u,v} H))
    (gnat : ∀ {X Y : Obj.{max u v} ℂ H} (x : X ⟶ Y)
      (z : (lift.{max u v, v} (𝕜 := ℂ) ν 0).obj X),
      g Y ((lift.{max u v, v} (𝕜 := ℂ) ν 0).map x z) =
        (reducedLift.{max u v, v} μ 0).map ((ClosedInduction.indFunctor.{u,v} H ν).map x) (g X z))
    (gpoint : ∀ (X : CocompactSubspace H S) (Z : CocompactSubspace G S)
      (h : ∀ (k : G) (x : X), k • (x : S) ∈ Z),
      g (spaceObj.{max u v, v} (G := H) ℂ X) (point.{max u v, v} ν ℂ X) =
        (reducedLift.{max u v, v} μ 0).map (ofHom (inducedPull.{u,v} H X Z h))
          ((reducedComparisonNat.{max u v, v} μ 0).app (spaceObj.{max u v, v} ℂ Z)
            (point.{max u v, v} μ ℂ Z)))
    (B : Obj.{max u v} ℂ H) (a : Top.space (G := H) S B) :
    g B ((family.{max u v, v} ν S).assemble B a) =
      (reducedFamily.{u,v} μ S).assemble (B.ind.{u,v} H) (inducedTop.{u,v} H ν B a) := by
  refine Top.induction (P := fun z => g B ((family.{max u v, v} ν S).assemble B z) =
    (reducedFamily.{u,v} μ S).assemble (B.ind.{u,v} H) (inducedTop.{u,v} H ν B z)) ?_ a
  intro X x
  obtain ⟨Z, h⟩ := exists_orbitStage (G := G) H X
  refine Eq.trans ?_ (congrArg ((reducedFamily.{u,v} μ S).assemble (B.ind.{u,v} H))
    (inducedTop_stage.{u,v} H ν B X Z h x)).symm
  exact (congrArg (g B) ((family.{max u v, v} ν S).assemble_stage (Y := X) x)).trans
    ((gnat x (point.{max u v, v} ν ℂ X)).trans
      ((congrArg ((reducedLift.{max u v, v} μ 0).map
          ((ClosedInduction.indFunctor.{u,v} H ν).map x)) (gpoint X Z h)).trans
        ((ConcreteCategory.congr_hom ((reducedLift.{max u v, v} μ 0).map_comp
            (ofHom (inducedPull.{u,v} H X Z h)) ((ClosedInduction.indFunctor.{u,v} H ν).map x))
          ((reducedComparisonNat.{max u v, v} μ 0).app (spaceObj.{max u v, v} ℂ Z)
            (point.{max u v, v} μ ℂ Z))).symm.trans
          ((reducedFamily.{u,v} μ S).assemble_stage (Y := Z) _).symm)))

end Bost.Simplicial
