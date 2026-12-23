module

public import Bost.Amenable.HigsonKasparovStageEmbedding

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap Metric
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H) (P : FiniteAffineStage H)

omit [TopologicalSpace.SeparableSpace H] in
theorem compact_elementaryOperator (g : C₀(ℝ,ℂ)) (T : SpinSpace P →L[ℂ] SpinSpace P)
    (hT : IsCompactOperator T) (a : Ioi (0:ℝ)) (x : ℝ) :
    IsCompactOperator (elementaryOperator h P g T a x) :=
  compact_tensorOp_of_eigen ((normalData h P a).eigenBasis x) (spinRep P a)
    ((normalData h P a).eigenValue x) (tendsto_normalData h P a x) g T
    (compact_conjStarAlgEquiv (fiberUnitary P a) T hT) _
    ((normalData h P a).fieldHom_eigenBasis x g)

end Bost.Amenable.HigsonKasparov
