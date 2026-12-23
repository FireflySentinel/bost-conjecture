module

public import Bost.Almost.GradedExteriorEmbedding

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness
open ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External.GradedExterior

universe u v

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
theorem gradingEmbedding : TensorModel.EquivariantEmbedding (E := j.groupModule) (link)
    (Linking.algebraAction j.groupModule) :=
  Linking.equivariantEmbedding (N := N) j.groupModule

def vectorGrading : W →ₗᵢ[ℂ] W :=
  vectorGradingOn (e := link) j (gradingEmbedding j)

end Bost.KK.External.GradedExterior
