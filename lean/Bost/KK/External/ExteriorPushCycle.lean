module

public import Bost.KK.External.ExteriorCycle
public import Bost.KK.External.ExteriorPush
public import Bost.KK.External.SpanningMap
public import Bost.KK.Descent.PushWitness

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.TensorModel

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] {A B C N L L' : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra N]
  [NonUnitalCStarAlgebra L] [NonUnitalCStarAlgebra L']
  [SeparableSpace B] [SeparableSpace C] [SeparableSpace N]
  {α : IsometricAction ℂ G A} [α.PreservesStar] {β : IsometricAction ℂ G B} [β.PreservesStar]
  {γ : IsometricAction ℂ G C} [γ.PreservesStar] (p : ContinuousKasparovCycle.{v,0,u,u,u} α β)
  (z : ContinuousKasparovCycle.{v,0,u,u,u} α γ)
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  {e : ModuleEmbedding (N := N) (L₀ := L) p.E.hilbert} {e' : ModuleEmbedding (N := N) (L₀ := L') z.E.hilbert}
  (o : OperatorEmbedding e) (o' : OperatorEmbedding e')
  {δ : IsometricAction ℂ G L} [δ.PreservesStar] {δ' : IsometricAction ℂ G L'} [δ'.PreservesStar]
  (s : EquivariantEmbedding e δ) (s' : EquivariantEmbedding e' δ')
  (q : B →⋆ₙₐ[ℂ] C) (h : KasparovCycle.PushWitness p.toKasparovCycle q z.toKasparovCycle)

local notation "D" => MinimalTensor C N
local notation "W" => (hilb e)
local notation "V" => (hilb e')
local notation "F" => exteriorPushMap e e' q h.T h.inner h.dense
local notation "pureF" => exteriorPushMap_pure e e' q h.T h.inner h.dense
local notation "pGen" => (fun g : p.E.hilbert.V × N => tmul e (Prod.fst g) (Prod.snd g))
local notation "qGen" => (fun g : C × N => minimalElementary (Prod.fst g) (Prod.snd g))

local notation "post" => ContinuousLinearMap.compL ℂ D (HilbertModule.V (V)) (HilbertModule.V (V))

omit [SeparableSpace B] [SeparableSpace C] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar]
    [γ.PreservesStar] in
theorem exteriorPushIntertwine (P : p.E.hilbert.adjointable) (Z : z.E.hilbert.adjointable)
    (hP : ∀ x d, (Z).val (h.T x d) = h.T (P.val x) d) (x : (W).V) (d : D) :
    (amp o' Z).val (F x d) = F ((amp o P).val x) d := by
  let F₁ := ((post) (amp o' Z).val).comp (F)
  let F₂ := (F).comp (amp o P).val
  have he : F₁ = F₂ := ext_denseSpan₂ pGen qGen (dense_tmul_span e) dense_minimalElementary fun ⟨v,n⟩ ⟨c,m⟩ => by
    change ampOp o' Z (F (tmul e v n) (minimalElementary c m)) =
      F (ampOp o P (tmul e v n)) (minimalElementary c m)
    rw [pureF,ampOp_tmul,ampOp_tmul,pureF,hP]
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) d

omit [SeparableSpace B] [SeparableSpace C] [SeparableSpace N]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] in
theorem exteriorPushRep (a : MinimalTensor A N) (x : (W).V) (d : D) :
    exteriorRep z o' a (F x d) = F (exteriorRep p o a x) d := by
  let F₁ := (exteriorRepCLM z o').flip (F x d)
  let F₂ := ((F).flip d).comp ((exteriorRepCLM p o).flip x)
  have h₀ : F₁ = F₂ := ext_denseSpan (fun p : A × N => minimalElementary p.1 p.2) dense_minimalElementary fun ⟨b,k⟩ => by
    let Q₁ := ((post) (exteriorRep z o' (minimalElementary b k))).comp (F)
    let Q₂ := (F).comp (exteriorRep p o (minimalElementary b k))
    have h₁ : Q₁ = Q₂ := ext_denseSpan₂ pGen qGen (dense_tmul_span e) dense_minimalElementary fun ⟨v,n⟩ ⟨c,m⟩ => by
      change exteriorRep z o' (minimalElementary b k) (F (tmul e v n) (minimalElementary c m)) =
        F (exteriorRep p o (minimalElementary b k) (tmul e v n)) (minimalElementary c m)
      rw [pureF,exteriorRep_tmul,exteriorRep_tmul,pureF,h.rep,mul_assoc]
    exact DFunLike.congr_fun (DFunLike.congr_fun h₁ x) d
  exact DFunLike.congr_fun h₀ a

omit [SeparableSpace B] [SeparableSpace C] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar]
    [ν.StronglyContinuous] in
theorem exteriorPushAct (g : G) (x : (W).V) (d : D) :
    act ν s' g (F x d) = F (act ν s g x) (minimalAction γ ν g d) := by
  let F₁ := ((post) (act ν s' g).toLinearIsometry.toContinuousLinearMap).comp (F)
  let F₂ := ((ContinuousLinearMap.compL ℂ D D (V).V).flip ((minimalAction γ ν).toContinuousLinearMap g)).comp
    ((F).comp (act ν s g).toLinearIsometry.toContinuousLinearMap)
  have he : F₁ = F₂ := ext_denseSpan₂ pGen qGen (dense_tmul_span e) dense_minimalElementary fun ⟨v,n⟩ ⟨c,m⟩ => by
    change act ν s' g (F (tmul e v n) (minimalElementary c m)) =
      F (act ν s g (tmul e v n)) (minimalAction γ ν g (minimalElementary c m))
    rw [pureF,act_tmul,act_tmul,minimalAction_elementary,pureF,h.act,map_mul]
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) d

def exteriorPushWitness : KasparovCycle.PushWitness
    (exterior p o ν s).toKasparovCycle (tensorPushHom (N := N) q) (exterior z o' ν s').toKasparovCycle where
  T := F
  inner := exteriorPushMap_inner e e' q h.T h.inner h.dense
  right := exteriorPushMap_right e e' q h.T h.inner h.dense
  dense := exteriorPushMap_dense e e' q h.T h.inner h.dense
  rep := exteriorPushRep p z o o' q h
  grading := exteriorPushIntertwine p z o o' q h p.grading z.grading h.grading
  act := exteriorPushAct p z ν s s' q h
  operator := exteriorPushIntertwine p z o o' q h p.operator z.operator h.operator

end Bost.KK.External.TensorModel
