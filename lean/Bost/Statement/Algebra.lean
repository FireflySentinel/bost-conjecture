module

public import Definitions.Statement.Algebra

public import Bost.LocallyCompact.KasparovHomotopyClasses
public import Bost.LocallyCompact.HaarFunctoriality
public import Bost.Analytic.NonUnitalComparison
public import Bost.Analytic.CrossedInvolution

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter
open scoped ZeroAtInfty Topology

namespace Bost.Statement

universe u v

section Suspension

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]
  {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

theorem suspensionOn_norm_le (α : IsometricAction 𝕜 G A) (m : ℕ) (g : G) (f : Susp m A) :
    ‖suspensionOn α m g f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x =>
    (α.norm_apply g (f x)).trans_le (f.toBCF.norm_coe_le_norm _)

end Suspension

namespace GAlgebra

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]

theorem starModule_real (B : GAlgebra.{u} 𝕜 G) : StarModule ℝ B.carrier := inferInstance

end GAlgebra

end Bost.Statement
