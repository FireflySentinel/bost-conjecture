module

public import Bost.Criterion.GammaLift.PointVector
public import Bost.Criterion.Gamma.CornerCutoff
public import Bost.Criterion.Gamma.CutoffIntegrated

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Haar TopSide Criterion.Haar Criterion.Gamma
  Criterion.Gamma.Regular

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {L : CocompactSubspace G S} (c : Cutoff μ L)

local notation "D" => spaceObj (G := G) ℂ L

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar
  Bost.LocallyCompact.faithfulCoefficientRepresentation

def pointProjection : reducedCarrier μ (spaceObj (G := G) ℂ L) :=
  universalRegularHaarComparison (spaceObj (G := G) ℂ L).alg.action μ (c.projection ℂ (-1/2))

theorem pointProjection_idempotent :
    pointProjection μ c * pointProjection μ c = pointProjection μ c := by
  refine (map_mul (universalRegularHaarComparison (D).alg.action μ) _ _).symm.trans ?_
  exact congrArg _ (c.projection_idempotent ℂ (-1/2))

theorem pointProjection_selfAdjoint :
    star (pointProjection μ c) = pointProjection μ c := by
  refine (map_star (universalRegularHaarComparison (D).alg.action μ) _).symm.trans ?_
  exact congrArg _ (c.projection_selfAdjoint ℂ)

theorem val_pointProjection :
    (pointProjection μ c).val =
      (cutoffIsometry c (pointRep (G := G) (L := L))).comp
        (adjoint (cutoffIsometry c (pointRep (G := G) (L := L)))) := by
  have h := integratedHaar_eq_cutoffIsometry c (pointRep (G := G) (L := L)) (D).alg.action
    (faithfulCoefficientRepresentation (D).alg.carrier).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (faithfulCoefficientRepresentation (D).alg.carrier))
    (1 : faithfulCoefficientHilbert (D).alg.carrier →L[ℂ]
      faithfulCoefficientHilbert (D).alg.carrier)
    (fun f => Commute.one_right _) (c.projection ℂ (-1/2)) ?_
  · refine Eq.trans ?_ (h.trans (congrArg (fun T => (cutoffIsometry c
      (pointRep (G := G) (L := L))).comp T)
      (ContinuousLinearMap.id_comp _)))
    rfl
  · have he : (c.projection ℂ (-1/2) : G → C₀(L, ℂ)) =ᵐ[μ] c.coefficient ℂ (-1/2) :=
      HaarCrossedProduct.coe_ofIntegrable _ _
    filter_upwards [he] with g hg
    intro x
    refine Eq.trans ?_ ((congrArg (fun T => (modularWeight g : ℂ) • T) (mul_one _)).symm)
    refine Eq.trans ?_ (map_smul (pointRep (G := G) (L := L)) (modularWeight g : ℂ)
      (cutoffRootAt c x * cutoffRootAt c (g⁻¹ * x)))
    exact congrArg (pointRep (G := G) (L := L))
      ((congrArg (zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := L) (A := ℂ) x⁻¹) hg).trans
        (action_cutoffCoefficient c x g))

end Bost.Criterion.GammaLift
