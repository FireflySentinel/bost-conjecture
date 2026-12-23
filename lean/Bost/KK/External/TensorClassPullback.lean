module

public import Bost.KK.External.TensorCycleModel
public import Bost.LocallyCompact.KasparovHomotopyClasses
public import Bost.KK.External.SpanningMap
public import Bost.KK.Unit
public import Bost.LocallyCompact.KasparovCycleEquiv

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.TensorModel

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] {A A' B N L₀ : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [NonUnitalCStarAlgebra L₀]
  [SeparableSpace A] [SeparableSpace A'] [SeparableSpace B] [SeparableSpace N]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [α.StronglyContinuous]
  {α' : IsometricAction ℂ G A'} [α'.PreservesStar] [α'.StronglyContinuous]
  {β : IsometricAction ℂ G B} [β.PreservesStar]
  (c : ContinuousKasparovCycle.{v,0,u,u,u} α β)
  {emb : ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : OperatorEmbedding emb)
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : EquivariantEmbedding emb δ)
  (f : A' →⋆ₙₐ[ℂ] A) (hf : ∀ g a, f (α' g a) = α g (f a))

local notation "Q" => c.homPullback (δ := α') f (NonUnitalStarAlgHom.norm_apply_le f) hf
local notation "F" => tensorMap f (NonUnitalStarAlgHom.id ℂ N)
local notation "R" => smallExterior c o ν equiv
local notation "P" => smallExterior (Q) o ν equiv

abbrev tensorPullbackTarget : ContinuousKasparovCycle.{v,0,u,u,u} (tensorAction α' ν) (tensorAction β ν) :=
  (R).homPullback (δ := tensorAction α' ν) (F) (NonUnitalStarAlgHom.norm_apply_le (F))
    (tensorMap_equivariant α' ν α ν f (NonUnitalStarAlgHom.id ℂ N) hf (fun _ _ => rfl))

theorem tensorPullback_pure (a : A') (d n : N) (v : c.E.hilbert.V) :
    (P).representation (shrinkUp (minimalElementary a d)) (tensorTmul c o ν equiv v n) =
      (R).representation ((F) (shrinkUp (minimalElementary a d))) (tensorTmul c o ν equiv v n) := by
  have h₀ := tensorCycle_rep_tmul (Q) o ν equiv a d n v
  have h₁ := tensorCycle_rep_tmul c o ν equiv (f a) d n v
  have he := congrArg (fun z : Tensor A N => (R).representation z (tensorTmul c o ν equiv v n))
    (tensorMap_elem f (NonUnitalStarAlgHom.id ℂ N) a d)
  exact h₀.trans (h₁.symm.trans he.symm)

theorem tensorPullback_rep (a : Tensor A' N) : (P).representation a = (R).representation ((F) a) := by
  let H := (R).E.hilbert
  let H' := (P).E.hilbert
  let U₀ : MinimalTensor A' N →⋆ₙₐ[ℂ] Tensor A' N := shrinkUp
  let U : MinimalTensor A' N →L[ℂ] Tensor A' N := ⟨(U₀ : MinimalTensor A' N →ₗ[ℂ] Tensor A' N),nonUnitalStarHom_continuous U₀⟩
  let V : Tensor A' N →L[ℂ] Tensor A N := ⟨((F) : Tensor A' N →ₗ[ℂ] Tensor A N),nonUnitalStarHom_continuous (F)⟩
  let L₁ : Tensor A' N →L[ℂ] H'.V →L[ℂ] H'.V := ((P).representation : Tensor A' N →ₗ[ℂ] H'.V →L[ℂ] H'.V).mkContinuous 1
    (fun a => by rw [one_mul]; exact (P).representation_bound a)
  let L₂ : Tensor A N →L[ℂ] H.V →L[ℂ] H.V := ((R).representation : Tensor A N →ₗ[ℂ] H.V →L[ℂ] H.V).mkContinuous 1
    (fun a => by rw [one_mul]; exact (R).representation_bound a)
  have h : L₁.comp U = L₂.comp (V.comp U) :=
    ext_denseSpan (fun p : A' × N => minimalElementary p.1 p.2) dense_minimalElementary fun ⟨b,d⟩ =>
      ext_denseSpan (fun p : c.E.hilbert.V × N => tensorTmul c o ν equiv p.1 p.2) (tensorTmul_dense c o ν equiv) fun ⟨v,n⟩ =>
        tensorPullback_pure c o ν equiv f hf b d n v
  have he := DFunLike.congr_fun h (shrinkDown a)
  change (P).representation (shrinkUp (shrinkDown a)) = (R).representation ((F) (shrinkUp (shrinkDown a))) at he
  have ha : (shrinkUp (shrinkDown a) : Tensor A' N) = a := shrinkEquiv.symm_apply_apply a
  exact (congrArg (P).representation ha).symm.trans (he.trans (congrArg (fun t => (R).representation ((F) t)) ha))

def tensorPullbackEquiv : KasparovCycleEquiv (P).toKasparovCycle (tensorPullbackTarget c o ν equiv f hf).toKasparovCycle where
  map := ContinuousLinearEquiv.refl ℂ _
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation a x := DFunLike.congr_fun (tensorPullback_rep c o ν equiv f hf a) x
  operator _ := rfl

def tensorPullbackHomotopy : ContinuousKasparovHomotopy (P) (tensorPullbackTarget c o ν equiv f hf) := by
  letI : PartialOrder (Tensor B N) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (Tensor B N) := CStarAlgebra.spectralOrderedRing _
  exact (tensorPullbackEquiv c o ν equiv f hf).continuousHomotopy

theorem tensorPullbackClass :
    Quotient.mk (continuousKasparovHomotopySetoid (tensorAction α' ν) (tensorAction β ν)) (P) =
      Quotient.mk _ (tensorPullbackTarget c o ν equiv f hf) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨tensorPullbackHomotopy c o ν equiv f hf⟩)

end Bost.KK.External.TensorModel
