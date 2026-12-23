module

public import Bost.KK.External.TensorCoefficient
public import Bost.KK.External.ExteriorCycle
public import Bost.KK.External.TransportLaws

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.TensorModel

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] {A B N L₀ : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
    [NonUnitalCStarAlgebra L₀]
    [SeparableSpace A] [SeparableSpace B] [SeparableSpace N]
    {α : IsometricAction ℂ G A} [α.PreservesStar] [α.StronglyContinuous]
    {β : IsometricAction ℂ G B} [β.PreservesStar]
    (c : ContinuousKasparovCycle.{v,0,u,u,u} α β)
    {emb : ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : OperatorEmbedding emb)
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : EquivariantEmbedding emb δ)

local notation "p" => exterior c o ν equiv
abbrev tensorCoefficientIso : IsometricStarAlgebraEquiv ℂ (MinimalTensor B N) (Tensor B N) := shrinkCoefficientEquiv.{u}

local notation "e" => tensorCoefficientIso (B := B) (N := N)
local notation "he" => shrinkCoefficientEquiv_equivariant (β := β) ν
local notation "hφ" => shrinkDown_equivariant (α := α) ν

abbrev smallExterior : ContinuousKasparovCycle.{v,0,u,u,u} (tensorAction α ν) (tensorAction β ν) :=
  smallTransportCycle (p) (e) (he) shrinkDown (hφ)

local notation "Q" => smallExterior c o ν equiv

abbrev tensorModuleIso : (Q).E.hilbert.V ≃ₗᵢ[ℂ] (p).E.hilbert.V :=
  smallTransportIso (p) (e) (he) shrinkDown (hφ)

def tensorTmul (x : c.E.hilbert.V) (n : N) : (Q).E.hilbert.V :=
  (tensorModuleIso c o ν equiv).symm (tmul emb x n)

theorem tensorTmul_dense : Dense (Submodule.span ℂ (Set.range fun t : c.E.hilbert.V × N => tensorTmul c o ν equiv t.1 t.2) :
    Set (Q).E.hilbert.V) := by
  let L := (tensorModuleIso c o ν equiv).symm.toLinearIsometry.toContinuousLinearMap
  let J : c.E.hilbert.V × N → (p).E.hilbert.V := fun t => tmul emb t.1 t.2
  let S : Submodule ℂ (p).E.hilbert.V := Submodule.span ℂ (Set.range J)
  have hS : Dense (S : Set (p).E.hilbert.V) := dense_tmul_span emb
  have hD := (tensorModuleIso c o ν equiv).symm.surjective.denseRange.dense_image L.continuous hS
  change Dense ((S.map L.toLinearMap : Submodule ℂ (Q).E.hilbert.V) : Set (Q).E.hilbert.V) at hD
  have hh : (L : (p).E.hilbert.V → (Q).E.hilbert.V) '' Set.range J =
      Set.range (fun t : c.E.hilbert.V × N => tensorTmul c o ν equiv t.1 t.2) :=
    (Set.range_comp (L : (p).E.hilbert.V → (Q).E.hilbert.V) J).symm
  have hmap : S.map L.toLinearMap = Submodule.span ℂ (Set.range fun t : c.E.hilbert.V × N => tensorTmul c o ν equiv t.1 t.2) :=
    (Submodule.map_span L.toLinearMap (Set.range J)).trans (congrArg (Submodule.span ℂ) hh)
  exact hmap ▸ hD

theorem tensorCycle_rep_tmul (a : A) (d n : N) (x : c.E.hilbert.V) :
    (Q).representation (shrinkUp (minimalElementary a d)) (tensorTmul c o ν equiv x n) =
      tensorTmul c o ν equiv (c.representation a x) (d*n) := by
  have h := smallTransport_rep (p) (e) (he) shrinkDown (hφ) (shrinkUp (minimalElementary a d))
    (tmul emb x n)
  have hh : shrinkDown (shrinkUp (minimalElementary a d : MinimalTensor A N) : Tensor A N) = minimalElementary a d :=
    shrinkEquiv.apply_symm_apply _
  exact h.trans (congrArg (tensorModuleIso c o ν equiv).symm ((congrArg (fun b => (p).representation b (tmul emb x n)) hh).trans
    (exteriorRep_tmul c o a d n x)))

theorem tensorCycle_inner_tmul (x y : c.E.hilbert.V) (n m : N) :
    (Q).E.hilbert.inner (tensorTmul c o ν equiv x n) (tensorTmul c o ν equiv y m) =
      shrinkUp (minimalElementary (c.E.hilbert.inner x y) (star n*m)) :=
  (smallTransport_inner (p) (e) (he) shrinkDown (hφ) (tmul emb x n) (tmul emb y m)).trans
    (congrArg (e).toLinearIsometryEquiv (inner_tmul emb x y n m))

theorem tensorCycle_action_tmul (g : G) (x : c.E.hilbert.V) (n : N) :
    (Q).E.act g (tensorTmul c o ν equiv x n) = tensorTmul c o ν equiv (c.E.act g x) (ν g n) :=
  (smallTransport_action (p) (e) (he) shrinkDown (hφ) g (tmul emb x n)).trans
    (congrArg (tensorModuleIso c o ν equiv).symm (act_tmul ν equiv g x n))

theorem tensorCycle_grading_tmul (x : c.E.hilbert.V) (n : N) :
    (Q).grading.val (tensorTmul c o ν equiv x n) = tensorTmul c o ν equiv (c.grading.val x) n :=
  (smallTransport_grading (p) (e) (he) shrinkDown (hφ) (tmul emb x n)).trans
    (congrArg (tensorModuleIso c o ν equiv).symm (amp_tmul o c.grading x n))

theorem tensorCycle_operator_tmul (x : c.E.hilbert.V) (n : N) :
    (Q).operator.val (tensorTmul c o ν equiv x n) = tensorTmul c o ν equiv (c.operator.val x) n :=
  (smallTransport_operator (p) (e) (he) shrinkDown (hφ) (tmul emb x n)).trans
    (congrArg (tensorModuleIso c o ν equiv).symm (amp_tmul o c.operator x n))

theorem tensorCycle_star_operator (hc : star c.operator = c.operator) :
    star (Q).operator = (Q).operator :=
  smallTransport_star_operator (p) (e) (he) shrinkDown (hφ)
    ((map_star (amp o) c.operator).symm.trans (congrArg (amp o) hc))

end Bost.KK.External.TensorModel
