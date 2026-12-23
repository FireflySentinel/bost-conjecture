module

public import Bost.Almost.GradedExteriorGrading

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness
open ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External.GradedExterior

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G]
    {B N : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
    {β : IsometricAction ℂ G B} [β.PreservesStar]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] {κ : CoefficientGrading β}
    {E : EquivariantHilbertModule.{u} β} (j : GradedModuleData κ E)

local instance : TopologicalSpace GradingGroup := ⊥

local notation "link" => Linking.embedding (N := N) E.hilbert
local notation "W" => TensorModel.vectors link
local notation "H" => TensorModel.hilb link
local notation "ν₀" => (IsometricAction.trivial : IsometricAction ℂ GradingGroup N)
local instance : (ν₀).PreservesStar := ⟨fun _ _ => rfl⟩
local notation "R" => MinimalTensor (Linking.Alg (EquivariantHilbertModule.hilbert E)) N

omit [TopologicalSpace G] [β.PreservesStar] in
theorem vectorGrading_tmul (x : E.hilbert.V) (n : N) :
    vectorGrading (N := N) j (TensorModel.tmul link x n) = TensorModel.tmul link (j.grading x) n :=
  vectorGradingOn_tmul (e := link) j (gradingEmbedding j) x n

omit [TopologicalSpace G] [β.PreservesStar] in
theorem vectorGrading_square (x : W) : vectorGrading (N := N) j (vectorGrading (N := N) j x) = x :=
  vectorGradingOn_square (e := link) j (gradingEmbedding j) x

omit [TopologicalSpace G] [β.PreservesStar] in
theorem vectorGrading_right (x : W) (b : MinimalTensor B N) :
    vectorGrading (N := N) j ((H).right b x) =
      (H).right (leftTensorGrade (N := N) (κ := κ) b) (vectorGrading (N := N) j x) :=
  vectorGradingOn_right (e := link) j (gradingEmbedding j) x b

omit [TopologicalSpace G] [β.PreservesStar] in
theorem vectorGrading_inner (x y : W) :
    (H).inner (vectorGrading (N := N) j x) (vectorGrading (N := N) j y) =
      leftTensorGrade (N := N) (κ := κ) ((H).inner x y) :=
  vectorGradingOn_inner (e := link) j (gradingEmbedding j) x y

omit [TopologicalSpace G] in
theorem vectorGrading_equivariant (g : G) (x : W) :
    vectorGrading (N := N) j (TensorModel.act ν (Linking.equivariantEmbedding (N := N) E) g x) =
      TensorModel.act ν (Linking.equivariantEmbedding (N := N) E) g (vectorGrading (N := N) j x) :=
  vectorGradingOn_equivariant ν (e := link) j (gradingEmbedding j)
    (Linking.equivariantEmbedding (N := N) E) g x

end Bost.KK.External.GradedExterior
