module

public import Bost.KK.External.GeneralCycle
public import Bost.KK.External.UnitCycleModel

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Statement OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap CategoryTheory

namespace Bost.KK.External

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] (D : Obj.{u} ℂ G)
  {α β : IsometricAction ℂ G ℂ} (c : ContinuousKasparovCycle.{v,0,0,0,u} α β)

local notation "unitModule" => KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle (Obj.unitCycle c))
local notation "o" => Linking.operatorEmbedding (N := D.alg.carrier) (EquivariantHilbertModule.hilbert (unitModule))
local notation "a" => Linking.equivariantEmbedding (N := D.alg.carrier) (unitModule)

abbrev compareUnitCycle := TensorModel.compareUnitCycle D c (o) (a)

abbrev unitTensorClass := TensorModel.unitTensorClass D c (o) (a)

end Bost.KK.External
