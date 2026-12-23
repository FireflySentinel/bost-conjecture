module

public import Bost.Criterion.Gamma.CornerSpace
public import Bost.Criterion.Gamma.ColumnRepComplete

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

def cornerFirst : Lp H 2 μ →L[ℂ] cornerHilbert μ D := firstIsometry μ D

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem corner_complete (w : cornerHilbert μ D) :
    cornerFirst μ D (adjoint (cornerFirst μ D) w) +
      cornerSecond μ D (adjoint (cornerSecond μ D) w) = w :=
  isometry_complete μ D w

end Bost.Criterion.Gamma
