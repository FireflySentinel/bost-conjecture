module

public import Bost.Criterion.Gamma.CornerAssemblyDefs
public import Bost.Criterion.Gamma.CornerFirstEssential

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace Pointwise CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.TopSide

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation Bost.Criterion.Gamma.cornerHilbert

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem adjoint_sourceIsometry_sourceIsometry (z : Lp (essentialHilbert D) 2 μ) :
    adjoint (sourceIsometry.{max u v,v} μ D) (sourceIsometry.{max u v,v} μ D z) = z := by
  rw [adjoint_sourceIsometry]
  exact sourceCoisometry_isometry μ D z

theorem adjoint_cornerTargetIsometry_cornerTargetIsometry {S : Type (max u v)} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S]
    [ContinuousSMul G S] [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y)
    (c : Cutoff μ Y) (z : Lp (essentialHilbert D) 2 μ) :
    adjoint (cornerTargetIsometry.{u,v} μ D Y θ c) (cornerTargetIsometry.{u,v} μ D Y θ c z) = z := by
  rw [adjoint_cornerTargetIsometry]
  exact (congrArg (adjoint (cornerFirst.{max u v,v} μ D)) (cornerFirst_essential μ D θ c z)).trans
    (adjoint_cornerFirst_cornerFirst μ D z)

theorem adjoint_cornerTargetIsometry_sourceIsometry {S : Type (max u v)} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S]
    [ContinuousSMul G S] [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y)
    (c : Cutoff μ Y) (z : Lp (essentialHilbert D) 2 μ) :
    adjoint (cornerTargetIsometry.{u,v} μ D Y θ c) (sourceIsometry.{max u v,v} μ D z) = 0 := by
  rw [adjoint_cornerTargetIsometry]
  exact (congrArg (adjoint (cornerFirst.{max u v,v} μ D)) (adjoint_cutoff_source μ D θ c z)).trans
    (map_zero _)

end Bost.Criterion.Gamma
