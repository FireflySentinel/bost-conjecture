module

public import Bost.Amenable.HigsonKasparovBasicSection
public import Bost.Amenable.HigsonKasparovClosedSum

@[expose] public noncomputable section

open Set Filter Topology OAI.WeakPureInfiniteness
open scoped ZeroAtInfty BoundedContinuousFunction TensorProduct

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField Bost.Analytic

local instance denseAlgebraOrder (m : ℕ) : PartialOrder (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrder _
local instance denseAlgebraStarOrder (m : ℕ) : StarOrderedRing (DeformationAlgebra (RealVec m)) :=
  CStarAlgebra.spectralOrderedRing _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H)

omit [TopologicalSpace.SeparableSpace H] in
theorem continuous_basicSection (P : FiniteAffineStage H) : Continuous (basicSection h P) := by
  let _ : NonUnitalCStarAlgebra (stageCore P) :=
    NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (stageCore P)
      (h_closed := isClosed_closedKernel _)
  exact nonUnitalStarHom_continuous (basicSection h P)

omit [TopologicalSpace.SeparableSpace H] in
theorem add_mem_basicRange (Q : FiniteAffineStage H)
    {z w : Sections (HilbertAlgebra H) (C₀(ℝ,Fock H →L[ℂ] Fock H))}
    (hz : ∃ y : stageCore Q,basicSection h Q y-z ∈ nullSections _ _)
    (hw : ∃ y : stageCore Q,basicSection h Q y-w ∈ nullSections _ _) :
    ∃ y : stageCore Q,basicSection h Q y-(z+w) ∈ nullSections _ _ := by
  obtain ⟨y,hy⟩ := hz
  obtain ⟨y',hy'⟩ := hw
  refine ⟨y+y',?_⟩
  rw [map_add,add_sub_add_comm]
  exact add_mem hy hy'

omit [TopologicalSpace.SeparableSpace H] in
theorem isClosed_basicRange (Q : FiniteAffineStage H) :
    IsClosed {z : Sections (HilbertAlgebra H) (C₀(ℝ,Fock H →L[ℂ] Fock H)) |
      ∃ y : stageCore Q,basicSection h Q y-z ∈ nullSections _ _} := by
  let _ : NonUnitalCStarAlgebra (stageCore Q) :=
    NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (stageCore Q)
      (h_closed := isClosed_closedKernel _)
  exact isClosed_setOfPred_range_add_ideal (F:=stageCore Q) (basicSection h Q)
    (nullSections _ _) isClosed_nullSections
    (fun a n hn => mul_mem_nullSections_left a hn) (fun a n hn => mul_mem_nullSections_right a hn)

end Bost.Amenable.HigsonKasparov
