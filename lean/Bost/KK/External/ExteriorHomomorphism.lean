module

public import Bost.KK.External.ExteriorCycle
public import Bost.KK.External.StandardTensor
public import Bost.KK.External.SpanningMap
public import Bost.KK.Relations

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.TensorModel

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] {A B N L₀ : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L₀]
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar] (c : ContinuousKasparovCycle.{v,0,u,u,u} α β)
  {e : ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : OperatorEmbedding e)
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : EquivariantEmbedding e δ)
  (φ : A →⋆ₙₐ[ℂ] B) (f : c.E.hilbert.V →L[ℂ] B) (hf : Function.Surjective f)
  (hi : ∀ x y, star (f x) * f y = c.E.hilbert.inner x y)

local notation "W" => (hilb e)
local notation "C₀" => MinimalTensor B N
local notation "F" => LinearIsometry.toContinuousLinearMap (LinearIsometryEquiv.toLinearIsometry (standardTensorIso e f hf hi))
local notation "Φ" => minimalMapBoth φ (NonUnitalStarAlgHom.id ℂ N)

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
include hf hi in
theorem exteriorHomRep (hr : ∀ a x, f (c.representation a x) = φ a * f x) (a : MinimalTensor A N) (x : (W).V) :
    F (exteriorRep c o a x) = Φ a * F x := by
  let Q : MinimalTensor A N →L[ℂ] C₀ := ⟨Φ,nonUnitalStarHom_continuous Φ⟩
  let R := (F).comp ((exteriorRepCLM c o).flip x)
  let S := ((ContinuousLinearMap.mul ℂ C₀).flip (F x)).comp Q
  have h : R = S := ext_denseSpan (fun p : A × N => minimalElementary p.1 p.2) dense_minimalElementary fun ⟨b,n⟩ => by
    change F (exteriorRep c o (minimalElementary b n) x) = Φ (minimalElementary b n) * F x
    have hx : (F).comp (exteriorRep c o (minimalElementary b n)) =
        (ContinuousLinearMap.mul ℂ C₀ (Φ (minimalElementary b n))).comp F := by
      apply ext_tmul e
      intro v m
      change standardTensorIso e f hf hi (exteriorRep c o (minimalElementary b n) (tmul e v m)) =
        Φ (minimalElementary b n) * standardTensorIso e f hf hi (tmul e v m)
      rw [exteriorRep_tmul,standardTensorIso_tmul,standardTensorIso_tmul,hr,minimalMapBoth_elementary,elementary_mul]
      rfl
    exact DFunLike.congr_fun hx x
  exact DFunLike.congr_fun h a

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [ν.StronglyContinuous] in
include hf hi in
theorem exteriorHomAction (ha : ∀ g x, f (c.E.act g x) = β g (f x)) (g : G) (x : (W).V) :
    F (act ν equiv g x) = minimalAction β ν g (F x) := by
  have h : (F).comp (act ν equiv g).toLinearIsometry.toContinuousLinearMap =
      ((minimalAction β ν).toContinuousLinearMap g).comp F := by
    apply ext_tmul e
    intro v n
    change standardTensorIso e f hf hi (act ν equiv g (tmul e v n)) =
      minimalAction β ν g (standardTensorIso e f hf hi (tmul e v n))
    rw [act_tmul,standardTensorIso_tmul,standardTensorIso_tmul,ha,minimalAction_elementary]
  exact DFunLike.congr_fun h x

theorem exteriorHomomorphism (h : KasparovCycle.IsHomomorphismCycle φ c.toKasparovCycle) :
    KasparovCycle.IsHomomorphismCycle (Φ) (exterior c o ν equiv).toKasparovCycle := by
  obtain ⟨f,hf,hi,ha,hr,hg,hO⟩ := h
  refine ⟨(standardTensorIso e f hf hi).toLinearIsometry.toContinuousLinearMap,
    (standardTensorIso e f hf hi).surjective, standardTensorIso_inner e f hf hi,
    exteriorHomAction c ν equiv f hf hi ha, exteriorHomRep c o φ f hf hi hr, ?_, ?_⟩
  · change amp o c.grading = 1
    exact (congrArg (amp o) hg).trans (map_one (amp o))
  · change amp o c.operator = 0
    exact (congrArg (amp o) hO).trans (map_zero (amp o))

end Bost.KK.External.TensorModel
