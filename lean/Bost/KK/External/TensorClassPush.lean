module

public import Bost.KK.External.TensorCycleModel
public import Bost.KK.External.ExteriorPushCycle
public import Bost.KK.External.TransportPush
public import Bost.KK.Descent.Factorization.PushProduct

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace

namespace Bost.KK.External.TensorModel

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] {A B C N L L' : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra N]
  [NonUnitalCStarAlgebra L] [NonUnitalCStarAlgebra L'] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace N]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [α.StronglyContinuous]
  {β : IsometricAction ℂ G B} [β.PreservesStar] {γ : IsometricAction ℂ G C} [γ.PreservesStar]
  (p : ContinuousKasparovCycle.{v,0,u,u,u} α β) (z : ContinuousKasparovCycle.{v,0,u,u,u} α γ)
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  {e : ModuleEmbedding (N := N) (L₀ := L) p.E.hilbert} {e' : ModuleEmbedding (N := N) (L₀ := L') z.E.hilbert}
  (o : OperatorEmbedding e) (o' : OperatorEmbedding e')
  {δ : IsometricAction ℂ G L} [δ.PreservesStar] {δ' : IsometricAction ℂ G L'} [δ'.PreservesStar]
  (s : EquivariantEmbedding e δ) (s' : EquivariantEmbedding e' δ')
  (q : B →⋆ₙₐ[ℂ] C) (h : KasparovCycle.PushWitness p.toKasparovCycle q z.toKasparovCycle)

def smallExteriorPushWitness : KasparovCycle.PushWitness (smallExterior p o ν s).toKasparovCycle
    (tensorMap q (NonUnitalStarAlgHom.id ℂ N)) (smallExterior z o' ν s').toKasparovCycle := by
  let qBig := minimalMapBoth q (NonUnitalStarAlgHom.id ℂ N)
  let qSmall := tensorMap q (NonUnitalStarAlgHom.id ℂ N)
  let eB := shrinkCoefficientEquiv.{u} (X := MinimalTensor B N)
  let eC := shrinkCoefficientEquiv.{u} (X := MinimalTensor C N)
  have hq : ∀ b, eC.toLinearIsometryEquiv (qBig b) = qSmall (eB.toLinearIsometryEquiv b) := by
    intro b
    change shrinkEquiv.symm (qBig b) = shrinkEquiv.symm (qBig (shrinkEquiv (shrinkEquiv.symm b : Tensor B N)))
    rw [Equiv.apply_symm_apply]
  let x := exterior p o ν s
  let y := exterior z o' ν s'
  let hα := shrinkDown_equivariant (α := α) ν
  let hβ := shrinkCoefficientEquiv_equivariant (β := β) ν
  let hγ := shrinkCoefficientEquiv_equivariant (β := γ) ν
  have hbig : KasparovCycle.PushWitness x.toKasparovCycle qBig y.toKasparovCycle :=
    exteriorPushWitness p z ν o o' s s' q h
  have htr := transportPushWitness x y shrinkDown hα qBig qSmall eB eC hβ hγ hq hbig
  exact smallPushWitness.{u} qSmall _ _ htr

variable (hq : ∀ g b, q (β g b) = γ g (q b))
  (hC : ∀ c : Tensor C N, c ∈ closure
    (Submodule.span ℂ (Set.range fun p : Tensor C N × Tensor C N => p.1 * star p.2) : Set (Tensor C N)))

local notation "qSmall" => tensorMap q (NonUnitalStarAlgHom.id ℂ N)
local notation "hSmall" => tensorMap_equivariant β ν γ ν q (NonUnitalStarAlgHom.id ℂ N) hq (fun _ _ => rfl)

include h in
theorem smallExteriorPushProduct (hp : star p.operator = p.operator) (hz : star z.operator = z.operator) :
    KasparovCycle.IsKasparovProduct (smallExterior p o ν s).toKasparovCycle
      (selfHomomorphismCycle (tensorAction γ ν) (qSmall) (NonUnitalStarAlgHom.norm_apply_le (qSmall)) (hSmall) hC)
      (smallExterior z o' ν s').toKasparovCycle :=
  Bost.KK.Factorization.pushWitnessProduct (smallExterior p o ν s).toKasparovCycle (qSmall)
    (NonUnitalStarAlgHom.norm_apply_le (qSmall)) (hSmall) hC (smallExterior z o' ν s').toKasparovCycle
    (tensorCycle_star_operator p o ν s hp) (tensorCycle_star_operator z o' ν s' hz)
    (smallExteriorPushWitness p z ν o o' s s' q h)

end Bost.KK.External.TensorModel
