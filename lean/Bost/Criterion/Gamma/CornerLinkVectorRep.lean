module

public import Bost.Criterion.Gamma.CornerLinkRep
public import Bost.Criterion.Gamma.CornerLinkVectorGeneric
public import Bost.Criterion.Gamma.CornerContinuity
public import Bost.Criterion.Gamma.CornerCentral
public import Bost.Criterion.Gamma.CornerOperators
public import Bost.Criterion.Gamma.CrossedTensor
public import Bost.Analytic.HilbertModuleApproximateUnit

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.Group KK.External Haar Criterion.Haar

universe u v

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

local instance linkVectorRepOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _

local instance linkVectorRepStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance linkVectorRepFact : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] [ProperSMul G S] in
theorem cornerOperator_vectorColumn (ζ : Lp D.alg.carrier 2 μ) (w : cornerHilbert.{u,v} μ D)
    (T : (ModuleRep.total (Regular.coeffModule μ D)).adjointable)
    (hT : ∀ z, T.val z = ModuleRep.first (Regular.coeffModule μ D)
      ((Regular.coeffModule μ D).right (show D.alg.carrier from z.2) (moduleColumn μ D ζ))) :
    cornerOperator.{u,v} μ D T w =
      cornerFirst.{u,v} μ D (columnValue μ D (adjoint (cornerSecond.{u,v} μ D) w) ζ) :=
  (congrArg (cornerOperator.{u,v} μ D T) (corner_complete.{u,v} μ D w)).symm.trans
    ((map_add (cornerOperator.{u,v} μ D T) _ _).trans
      ((congrArg₂ (· + ·) (vector_first.{max u v,v} μ D ζ T hT _) (vector_second.{max u v,v} μ D ζ T hT _)).trans
        (zero_add _)))

theorem linkRep_linkVector (ζ : Lp D.alg.carrier 2 μ) (w : cornerHilbert.{u,v} μ D) :
    linkRep.{u,v} μ D Y θ (linkVector.{u,v} μ D Y θ (Regular.columnIn μ D ζ)) w =
      cornerFirst.{u,v} μ D (columnValue μ D (adjoint (cornerSecond.{u,v} μ D) w) ζ) :=
  cornerOperator_vectorColumn.{u,v} μ D ζ w
    (vectorColumnAdjointable (Regular.coeffModule μ D) (Regular.columnIn μ D ζ)) (fun _ => rfl)

end Bost.Criterion.Gamma
