module

public import Bost.KK.External.ExteriorHomotopy
public import Bost.KK.External.PathTransport
public import Bost.KK.External.TensorCycleModel
public import Bost.LocallyCompact.KasparovHomotopyClasses

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] {A B N : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
    [SeparableSpace A] [SeparableSpace B] [SeparableSpace N]
    {α : IsometricAction ℂ G A} [α.PreservesStar] [α.StronglyContinuous]
    {β : IsometricAction ℂ G B} [β.PreservesStar]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

local notation "hC" => shrinkCoefficientEquiv_equivariant (β := β) ν
local notation "hA" => shrinkDown_equivariant (α := α) ν

abbrev tensorCycle (c : ContinuousKasparovCycle.{v,0,u,u,u} α β) :
    ContinuousKasparovCycle.{v,0,u,u,u} (tensorAction α ν) (tensorAction β ν) :=
  TensorModel.smallExterior c (Linking.operatorEmbedding (N := N) c.E.hilbert) ν
    (Linking.equivariantEmbedding (N := N) c.E)

def tensorHomotopy {c d : ContinuousKasparovCycle.{v,0,u,u,u} α β} (h : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (tensorCycle ν c) (tensorCycle ν d) :=
  smallHomotopy (transportHomotopy shrinkCoefficientEquiv.{u} (hC) shrinkDown (hA) (exteriorHomotopy ν h))

def tensorClasses : ContinuousKasparovHomotopyClasses.{0,v,u,u,u} α β →
    ContinuousKasparovHomotopyClasses.{0,v,u,u,u} (tensorAction α ν) (tensorAction β ν) :=
  Quotient.map (tensorCycle ν) fun _ _ h => by
    induction h with
    | rel c d h => exact Relation.EqvGen.rel _ _ ⟨tensorHomotopy ν h.some⟩
    | refl c => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Bost.KK.External
