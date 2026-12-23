module

public import Bost.Almost.DiracGraphTransport
public import Bost.Almost.HodgeNormalizedGraph

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap Topology

namespace Bost.Lafforgue.Dirac

section Rep

variable {X Y G : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Group G]
    (e : X ≃L[ℂ] Y) (U : G →* (X →L[ℂ] X))

def transportedLinearRep : G →* (Y →L[ℂ] Y) where
  toFun g := renormConjugation e (U g)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    rw [renormConjugation_apply,map_one,_root_.one_apply_eq_self,e.apply_symm_apply,_root_.one_apply_eq_self]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    rw [renormConjugation_apply,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,renormConjugation_apply,renormConjugation_apply,e.symm_apply_apply]

@[simp] theorem transportedLinearRep_apply (g : G) (x : Y) : transportedLinearRep e U g x=e (U g (e.symm x)) := rfl

end Rep

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Group G]
    {d e : E →ₗ.[ℂ] E} (S : E ≃L[ℂ] E) (B : E →L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ d.graph ↔ (S x,S (y+B x)) ∈ e.graph)
    (U : G →* (E →L[ℂ] E)) (Ug : G →* (d.graph →L[ℂ] d.graph))
    (hUg : ∀ g (x : d.graph), (Ug g x).val=(U g x.val.1,U g x.val.2))

local notation "v" => correctedGraphIso S B h
local notation "U'" => transportedLinearRep S U
local notation "V'" => transportedLinearRep v Ug

omit [CompleteSpace E] in
include hUg in
theorem correctedGraphAction_first (g : G) (x : e.graph) : (V' g x).val.1=U' g x.val.1 := by
  rw [transportedLinearRep_apply,correctedGraphIso_apply,hUg,correctedGraphIso_symm_apply,transportedLinearRep_apply]

omit [CompleteSpace E] in
include hUg in
theorem correctedGraphAction_second (g : G) (x : e.graph) : (V' g x).val.2-U' g x.val.2 =
    S ((B*U g-U g*B) (S.symm x.val.1)) := by
  rw [transportedLinearRep_apply,correctedGraphIso_apply,hUg,correctedGraphIso_symm_apply,transportedLinearRep_apply]
  change S (U g (S.symm x.val.2-B (S.symm x.val.1))+B (U g (S.symm x.val.1)))-S (U g (S.symm x.val.2))=S (B (U g (S.symm x.val.1))-U g (B (S.symm x.val.1)))
  rw [_root_.map_sub,_root_.map_add,_root_.map_sub,_root_.map_sub]
  abel

omit [CompleteSpace E] in
include hUg in
theorem correctedGraphAction_secondOp (g : G) : graphSecondDefect V' U' g =
    S.toContinuousLinearMap.comp ((B*U g-U g*B).comp (S.symm.toContinuousLinearMap.comp ((fst ℂ E E).comp e.graph.subtypeL))) := by
  apply ContinuousLinearMap.ext
  intro x
  exact correctedGraphAction_second S B h U Ug hUg g x

end Bost.Lafforgue.Dirac
