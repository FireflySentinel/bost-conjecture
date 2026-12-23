module

public import Bost.Criterion.Gamma.CompactPointGamma

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement LocallyCompact MeyerNest Criterion.Haar Criterion.Gamma

universe u v

attribute [local instance] Top.group

variable {L : Type v} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [SecondCountableTopology L] [CompactSpace L]

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsHaarMeasure ν] [InnerRegular ν]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  (S : Type (max u v)) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction L S] [ContinuousSMul L S] [ProperSMul L S]

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Haar.point Bost.Analytic.NonUnitalK Bost.Analytic.BanachAlgebraObject.kFunctor

attribute [local irreducible] HomotopyGroup.commGroup reducedFamily in
theorem compactReducedFamily_bijective_of_descent
    (α : ProperDescent ν S (pointGamma.{u,v} L).eta) (B : Obj.{max u v} ℂ L) :
    Function.Bijective ((reducedFamily.{u,v} ν S).assemble B) := by
  have hγ : ∀ Y : CocompactSubspace L S,
      gammaClass.{max u v,v} (pointGamma.{u,v} L).eta (pointGamma.{u,v} L).dirac
          (spaceObj.{max u v,v} ℂ Y) = 𝟙 (spaceObj.{max u v,v} ℂ Y) :=
    fun Y => (pointGamma.{u,v} L).gammaClass_eq_id S Y
  exact α.assemble_bijective_of_gamma (pointGamma.{u,v} L).dirac hγ B fun z => ⟨z,
    (congrArg (fun m => (reducedLift.{max u v,v} ν 0).map m z) (gammaClass_unit.{u,v} L B)).trans
      (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        ((reducedLift.{max u v,v} ν 0).map_id B)) z)⟩

theorem compactFamily_bijective_of_descent [IsProbabilityMeasure ν]
    (α : ProperDescent ν S (pointGamma.{u,v} L).eta) (B : Obj.{max u v} ℂ L) :
    Function.Bijective ((family.{max u v,v} ν S).assemble B) := by
  have hcomparison : Function.Bijective
      ((reducedComparisonNat.{max u v,v} ν 0).app B) :=
    compactComparison_bijective.{max u v,v} ν B 0
  have hfactor (a : Top.space S B) :
      (reducedComparisonNat.{max u v,v} ν 0).app B ((family.{max u v,v} ν S).assemble B a) =
        (reducedFamily.{u,v} ν S).assemble B a :=
    (family.{max u v,v} ν S).factor_apply (reducedComparisonNat.{max u v,v} ν 0) a
  have h : Function.Bijective (fun a =>
      (reducedComparisonNat.{max u v,v} ν 0).app B ((family.{max u v,v} ν S).assemble B a)) := by
    rw [funext hfactor]
    exact compactReducedFamily_bijective_of_descent.{u,v} ν S α B
  exact (Function.Bijective.of_comp_iff' hcomparison _).mp h

end Bost.Simplicial
