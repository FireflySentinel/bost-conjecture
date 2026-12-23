module

public import Bost.Criterion.Haar.GreenPartialIsometry
public import Bost.Criterion.Gamma.InducedModule
public import Bost.Criterion.Gamma.InducedAssemblyLeft
public import Bost.Criterion.Gamma.InducedAssemblyPoint

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact Lafforgue.Dirac MeyerNest TopSide Criterion.Haar
  Criterion.Haar.Green Criterion.Gamma

universe u v

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Haar.point Bost.Analytic.NonUnitalK Bost.Analytic.BanachAlgebraObject.kFunctor
  Bost.LocallyCompact.faithfulCoefficientHilbert Bost.LocallyCompact.faithfulCoefficientRepresentation
  Bost.Criterion.Haar.Green.greenEquiv

attribute [local instance] Top.group

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] [hc : CompactSpace H]

local instance inducedAssemblyLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedAssemblySecondCountable : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set G)

variable {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

local instance inducedAssemblySpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
  [InnerRegular ν] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem greenIdem_greenEquiv (B : Obj.{max u v} ℂ H) :
    GreenIdem.{u,v} H μ ν B (greenEquiv.{u,v} μ H ν B) :=
  fun x q hq hx g hg hp y hy hs hr =>
    greenEquiv_idempotent_of_vector.{u,v} μ H ν B x q hq hx g hg hp y hy hs hr

theorem greenEquiv_point_cutoff (X : CocompactSubspace H S) (Z : CocompactSubspace G S)
    (h : ∀ (g : G) (x : X), g • (x : S) ∈ Z) (c : Cutoff μ Z) :
    greenEquiv.{u,v} μ H ν (spaceObj.{max u v, v} (G := H) ℂ X) (point.{max u v, v} ν ℂ X) =
      (reducedLift.{max u v, v} μ 0).map (ofHom (inducedPull.{u,v} H X Z h))
        ((reducedComparisonNat.{max u v, v} μ 0).app (spaceObj.{max u v, v} ℂ Z)
          (point.{max u v, v} μ ℂ Z)) := by
  have hq : universalRegularHaarComparison (spaceObj.{max u v, v} (G := H) ℂ X).alg.action ν
          ((unitCutoff H ν X).projection ℂ (-1/2)) *
        universalRegularHaarComparison (spaceObj.{max u v, v} (G := H) ℂ X).alg.action ν
          ((unitCutoff H ν X).projection ℂ (-1/2)) =
      universalRegularHaarComparison (spaceObj.{max u v, v} (G := H) ℂ X).alg.action ν
        ((unitCutoff H ν X).projection ℂ (-1/2)) :=
    (map_mul (universalRegularHaarComparison
        (spaceObj.{max u v, v} (G := H) ℂ X).alg.action ν) _ _).symm.trans
      (congrArg (universalRegularHaarComparison
          (spaceObj.{max u v, v} (G := H) ℂ X).alg.action ν)
        ((unitCutoff H ν X).projection_idempotent ℂ (-1/2)))
  exact inducedPoint_eq_of.{u,v} H μ ν Z c (spaceObj.{max u v, v} (G := H) ℂ X)
    (inducedPull.{u,v} H X Z h) (greenEquiv.{u,v} μ H ν (spaceObj.{max u v, v} (G := H) ℂ X))
    (greenIdem_greenEquiv.{u,v} H μ ν (spaceObj.{max u v, v} (G := H) ℂ X))
    (point.{max u v, v} ν ℂ X) _ hq (point_eq_reducedIdemClass.{u,v} ν X (unitCutoff H ν X) hq)
    (creation μ H ν (spaceObj.{max u v, v} (G := H) ℂ X).alg.action
      (faithfulCoefficientRepresentation (spaceObj.{max u v, v} (G := H) ℂ X).alg.carrier)
      (moduleVector H μ X Z h c))
    (creation_mem μ H ν (spaceObj.{max u v, v} (G := H) ℂ X).alg.action
      (faithfulCoefficientRepresentation (spaceObj.{max u v, v} (G := H) ℂ X).alg.carrier)
      (moduleVector H μ X Z h c))
    (adjoint_creation_comp_creation_moduleVector H μ ν X Z h c
      (faithfulCoefficientRepresentation (spaceObj.{max u v, v} (G := H) ℂ X).alg.carrier))
    (creation_comp_adjoint_creation_moduleVector H μ ν X Z h c
      (faithfulCoefficientRepresentation (spaceObj.{max u v, v} (G := H) ℂ X).alg.carrier))

theorem greenEquiv_point (X : CocompactSubspace H S) (Z : CocompactSubspace G S)
    (h : ∀ (g : G) (x : X), g • (x : S) ∈ Z) :
    greenEquiv.{u,v} μ H ν (spaceObj.{max u v, v} (G := H) ℂ X) (point.{max u v, v} ν ℂ X) =
      (reducedLift.{max u v, v} μ 0).map (ofHom (inducedPull.{u,v} H X Z h))
        ((reducedComparisonNat.{max u v, v} μ 0).app (spaceObj.{max u v, v} ℂ Z)
          (point.{max u v, v} μ ℂ Z)) :=
  Nonempty.elim (Z.exists_cutoff μ) fun c => greenEquiv_point_cutoff.{u,v} H μ ν X Z h c

end Bost.Simplicial
