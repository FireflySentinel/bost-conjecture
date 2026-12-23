module

public import Bost.Criterion.Gamma.ColumnRepSecond

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

variable (D : Obj.{max u v} ℂ G)

local notation "H" => essentialHilbert D

local notation "ρ" => essentialCoefficient D

local notation "K₀" => ModuleRep.space (Regular.coeffModule μ D) (essentialHilbert D)
  (essentialCoefficient D)

def cornerHilbert : ComplexHilbert.{max u v} where
  Carrier := K₀
  normedAddCommGroup := (ModuleRep.induced (Regular.coeffModule μ D) (essentialHilbert D)
    (essentialCoefficient D)).normedGroup
  innerProductSpace := ModuleRep.innerSpace (Regular.coeffModule μ D) (essentialHilbert D)
    (essentialCoefficient D)
  completeSpace := (ModuleRep.induced (Regular.coeffModule μ D) (essentialHilbert D)
    (essentialCoefficient D)).complete

def cornerSecond : H →L[ℂ] cornerHilbert μ D := secondIsometry μ D

def cornerOperator : (ModuleRep.total (Regular.coeffModule μ D)).adjointable →⋆ₙₐ[ℂ]
    (cornerHilbert μ D →L[ℂ] cornerHilbert μ D) :=
  ModuleRep.operator (Regular.coeffModule μ D) (essentialHilbert D) (essentialCoefficient D)

end Bost.Criterion.Gamma
