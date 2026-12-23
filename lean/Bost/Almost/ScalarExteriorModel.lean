module

public import Bost.KK.External.GeneralCycle
public import Bost.KK.External.HomotopyTransport

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External Bost.KK.External.TensorModel
open OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.Almost

universe u v

section Exterior

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N L₀ : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L₀]
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar]
  (c : ContinuousKasparovCycle.{v,0,u,u,u} α β)
  {e : ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : OperatorEmbedding e)
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : EquivariantEmbedding e δ)

def exteriorElem (v : c.E.hilbert.V) (n : N) : (exterior c o ν equiv).E.hilbert.V := tmul e v n

theorem exteriorElem_dense :
    Dense (Submodule.span ℂ (Set.range fun p : c.E.hilbert.V × N => exteriorElem c o ν equiv p.1 p.2) :
      Set (exterior c o ν equiv).E.hilbert.V) :=
  dense_tmul_span e

theorem exteriorElem_inner (v w : c.E.hilbert.V) (n m : N) :
    (exterior c o ν equiv).E.hilbert.inner (exteriorElem c o ν equiv v n) (exteriorElem c o ν equiv w m) =
      minimalElementary (c.E.hilbert.inner v w) (star n*m) :=
  inner_tmul e v w n m

theorem exteriorElem_act (g : G) (v : c.E.hilbert.V) (n : N) :
    (exterior c o ν equiv).E.act g (exteriorElem c o ν equiv v n) =
      exteriorElem c o ν equiv (c.E.act g v) (ν g n) :=
  act_tmul ν equiv g v n

theorem exteriorElem_representation (a : A) (d n : N) (v : c.E.hilbert.V) :
    (exterior c o ν equiv).representation (minimalElementary a d) (exteriorElem c o ν equiv v n) =
      exteriorElem c o ν equiv (c.representation a v) (d*n) :=
  exteriorRep_tmul c o a d n v

theorem exteriorElem_grading (v : c.E.hilbert.V) (n : N) :
    (exterior c o ν equiv).grading.val (exteriorElem c o ν equiv v n) =
      exteriorElem c o ν equiv (c.grading.val v) n :=
  amp_tmul o c.grading v n

theorem exteriorElem_operator (v : c.E.hilbert.V) (n : N) :
    (exterior c o ν equiv).operator.val (exteriorElem c o ν equiv v n) =
      exteriorElem c o ν equiv (c.operator.val v) n :=
  amp_tmul o c.operator v n

end Exterior

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G] {A B C D : Type*}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {δ : IsometricAction ℂ G D} [δ.StronglyContinuous]
  (c : ContinuousKasparovCycle α β) (e : IsometricStarAlgebraEquiv ℂ B C)
  (he : ∀ g b, e.toLinearIsometryEquiv (β g b) = γ g (e.toLinearIsometryEquiv b))
  (φ : D →⋆ₙₐ[ℂ] A) (hφ : ∀ g a, φ (δ g a) = α g (φ a))

def transportElem (x : c.E.hilbert.V) : (transportCycle c e he φ hφ).E.hilbert.V := x

theorem transportElem_dense {ι : Type*} (u : ι → c.E.hilbert.V)
    (h : Dense (Submodule.span ℂ (Set.range u) : Set c.E.hilbert.V)) :
    Dense (Submodule.span ℂ (Set.range fun i => transportElem c e he φ hφ (u i)) :
      Set (transportCycle c e he φ hφ).E.hilbert.V) :=
  h

theorem transportElem_inner (x y : c.E.hilbert.V) :
    (transportCycle c e he φ hφ).E.hilbert.inner (transportElem c e he φ hφ x) (transportElem c e he φ hφ y) =
      e.toLinearIsometryEquiv (c.E.hilbert.inner x y) :=
  rfl

theorem transportElem_act (g : G) (x : c.E.hilbert.V) :
    (transportCycle c e he φ hφ).E.act g (transportElem c e he φ hφ x) =
      transportElem c e he φ hφ (c.E.act g x) :=
  rfl

theorem transportElem_representation (d : D) (x : c.E.hilbert.V) :
    (transportCycle c e he φ hφ).representation d (transportElem c e he φ hφ x) =
      transportElem c e he φ hφ (c.representation (φ d) x) :=
  rfl

theorem transportElem_grading (x : c.E.hilbert.V) :
    (transportCycle c e he φ hφ).grading.val (transportElem c e he φ hφ x) =
      transportElem c e he φ hφ (c.grading.val x) :=
  rfl

theorem transportElem_operator (x : c.E.hilbert.V) :
    (transportCycle c e he φ hφ).operator.val (transportElem c e he φ hφ x) =
      transportElem c e he φ hφ (c.operator.val x) :=
  rfl

end Transport

end Bost.Almost
