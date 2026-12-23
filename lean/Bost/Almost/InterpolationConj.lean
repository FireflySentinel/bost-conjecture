module

public import Bost.Almost.InterpolationSide
public import Bost.Lafforgue.Banach.Conj

@[expose] public section

noncomputable section
open Set Topology Bost.Analytic
open scoped unitInterval

namespace Bost.Lafforgue.InterpolationSide

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] {L : ContinuousLength G}

def conjRep (U : G →* (E ≃L[ℂ] E)) : G →* (Conj E ≃L[ℂ] Conj E) where
  toFun g := Conj.mapEquiv (U g)
  map_one' := by rw [map_one]; ext x; rfl
  map_mul' g h := by rw [map_mul]; ext x; rfl

omit [CompleteSpace E] [TopologicalSpace G] in
@[simp] theorem conjRep_apply (U : G →* (E ≃L[ℂ] E)) (g : G) (x : Conj E) :
    conjRep U g x = Conj.toConj (U g (Conj.ofConj x)) := rfl

variable (D : InterpolationSide (E:=E) L)

def conjugate : InterpolationSide (E:=Conj E) L where
  action t := conjRep (D.action t)
  coreAction := conjRep D.coreAction
  emb t := Conj.map (D.emb t)
  emb_action t g x := congrArg Conj.toConj (D.emb_action t g (Conj.ofConj x))
  actionBound := D.actionBound
  embBound := D.embBound
  actionBound_nonneg := D.actionBound_nonneg
  embBound_nonneg := D.embBound_nonneg
  action_bound t g x := D.action_bound t g (Conj.ofConj x)
  coreAction_bound g x := D.coreAction_bound g (Conj.ofConj x)
  emb_bound t := (Conj.norm_map_eq _).le.trans (D.emb_bound t)
  emb_continuous x := Conj.continuous_toConj.comp (D.emb_continuous (Conj.ofConj x))
  emb_dense t := (show Function.Surjective (Conj.toConj : E → Conj E) from fun x => ⟨Conj.ofConj x,rfl⟩).denseRange.comp ((D.emb_dense t).comp (show Function.Surjective (Conj.ofConj : Conj E → E) from fun x => ⟨Conj.toConj x,rfl⟩).denseRange (D.emb t).continuous) Conj.continuous_toConj
  action_continuous t x := Conj.continuous_toConj.comp (D.action_continuous t (Conj.ofConj x))
  coreAction_continuous x := Conj.continuous_toConj.comp (D.coreAction_continuous (Conj.ofConj x))
  length_proper := D.length_proper

end Bost.Lafforgue.InterpolationSide
