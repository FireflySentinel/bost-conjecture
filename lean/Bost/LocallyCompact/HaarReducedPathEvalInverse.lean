module

public import Bost.LocallyCompact.HaarReducedPathEquiv

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped unitInterval Bost.LocallyCompact

namespace Bost.LocallyCompact

open Analytic

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] (β : IsometricAction ℂ G B) [β.StronglyContinuous] [β.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : PartialOrder C(I,B) := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing C(I,B) := CStarAlgebra.spectralOrderedRing _
local notation "βI" => sectionAction (J := I) β
local notation "Aᵣ" => UniversalReducedHaarCrossedProduct (βI) μ
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ

attribute [local instance] evaluationPathCStar evaluationFiberCStar
  evaluationPathNormedRing evaluationFiberNormedRing evaluationPathNormedSpace evaluationFiberNormedSpace
  evaluationPathSemiring evaluationFiberSemiring evaluationPathAction evaluationFiberAction
  pathEquivPathNormedAddCommGroup pathEquivFiberNormedAddCommGroup pathEquivFiberContinuousStar

theorem reducedHaarPathEquiv_symm_apply (x : C(I,↥(Bᵣ))) (t : I) :
    universalReducedHaarMap (α := βI) (β := β) μ (sectionEvaluationStarHom (𝕜 := ℂ) (B := B) t)
      (sectionEvaluationStarHom_equivariant β t) ((reducedHaarPathEquiv β μ).toLinearIsometryEquiv.symm x)=x t := by
  let e : ↥(Aᵣ) ≃ₗᵢ[ℂ] C(I, ↥(Bᵣ)) := (reducedHaarPathEquiv β μ).toLinearIsometryEquiv
  calc
    _ = (e (e.symm x)) t := (reducedHaarPathEquiv_apply β μ (e.symm x) t).symm
    _ = _ := congrArg (fun z : C(I,↥(Bᵣ)) => z t) (e.apply_symm_apply x)

end Bost.LocallyCompact
