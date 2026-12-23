module

public import Bost.Amenable.ProperSupportPieces
public import Bost.KK.Coproduct.Object
public import Bost.MeyerNest.KKCone.Basic
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty ENNReal Classical

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.Statement Bost.LocallyCompact

open OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
  (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "X" => P.space

variable {ι : Type} (U : ι → SubMulAction G P.space)
  (hd : PairwiseDisjoint (univ : Set ι) (fun i => (U i : Set P.space)))
  (hU : ∀ i, IsOpen (U i : Set P.space))

local notation "S" => P.unionSupport U
local notation "Y" => fun i => P.supportObject (U i)
local notation "T" => Coproduct.obj Y
local notation "B" => Bost.Statement.GAlgebra.carrier (Obj.alg (P.supportObject S))

set_option backward.isDefEq.respectTransparency false in
def pieceHom (i : ι) : EquivHom (P.supportObject S) (P.supportObject (U i)) where
  toHom :=
    { toFun := fun a => ⟨P.piece U hd hU i a.val a.property,P.piece_mem U hd hU i a.val a.property⟩
      map_zero' := by
        apply Subtype.ext
        apply P.pointQuot_ext
        intro x
        change P.pointQuot x (P.piece U hd hU i (0 : (P.supportObject (P.unionSupport U)).alg.carrier).val
          (0 : (P.supportObject (P.unionSupport U)).alg.carrier).property) = P.pointQuot x (0:A)
        refine (P.piece_apply U hd hU i _ _ x).trans ?_
        change (if x∈U i then P.pointQuot x (0:A) else 0)=P.pointQuot x (0:A)
        rw [map_zero]
        split <;> rfl
      map_add' a b := by
        apply Subtype.ext
        apply P.pointQuot_ext
        intro x
        change P.pointQuot x (P.piece U hd hU i (a.val+b.val) (a+b).property) =
          P.pointQuot x (P.piece U hd hU i a.val a.property+P.piece U hd hU i b.val b.property)
        refine (P.piece_apply U hd hU i _ _ x).trans (Eq.trans ?_ ((map_add (P.pointQuot x) _ _).trans
          (congrArg₂ (·+·) (P.piece_apply U hd hU i _ _ x) (P.piece_apply U hd hU i _ _ x))).symm)
        by_cases h : x∈U i
        · simp only [h,ite_true]
          exact map_add (P.pointQuot x) _ _
        · simp [h]
      map_mul' a b := by
        apply Subtype.ext
        apply P.pointQuot_ext
        intro x
        change P.pointQuot x (P.piece U hd hU i (a.val*b.val) (a*b).property) =
          P.pointQuot x (P.piece U hd hU i a.val a.property*P.piece U hd hU i b.val b.property)
        refine (P.piece_apply U hd hU i _ _ x).trans (Eq.trans ?_ ((map_mul (P.pointQuot x) _ _).trans
          (congrArg₂ (·*·) (P.piece_apply U hd hU i _ _ x) (P.piece_apply U hd hU i _ _ x))).symm)
        by_cases h : x∈U i
        · simp only [h,ite_true]
          exact map_mul (P.pointQuot x) _ _
        · simp [h]
      map_smul' c a := by
        apply Subtype.ext
        apply P.pointQuot_ext
        intro x
        change P.pointQuot x (P.piece U hd hU i (c • a.val) (c • a).property) =
          P.pointQuot x (c • P.piece U hd hU i a.val a.property)
        refine (P.piece_apply U hd hU i _ _ x).trans (Eq.trans ?_ ((map_smul (P.pointQuot x) c _).trans
          (congrArg (c • ·) (P.piece_apply U hd hU i _ _ x))).symm)
        by_cases h : x∈U i
        · simp only [h,ite_true]
          exact map_smul (P.pointQuot x) _ _
        · simp [h]
      map_star' a := by
        apply Subtype.ext
        apply P.pointQuot_ext
        intro x
        change P.pointQuot x (P.piece U hd hU i (star a.val) (star a).property) =
          P.pointQuot x (star (P.piece U hd hU i a.val a.property))
        refine (P.piece_apply U hd hU i _ _ x).trans (Eq.trans ?_ ((map_star (P.pointQuot x) _).trans
          (congrArg star (P.piece_apply U hd hU i _ _ x))).symm)
        by_cases h : x∈U i
        · simp only [h,ite_true]
          exact map_star (P.pointQuot x) _
        · simp [h] }
  equivariant g a := by
    apply Subtype.ext
    apply P.pointQuot_ext
    intro x
    change P.pointQuot x (P.piece U hd hU i (P.obj.alg.action g a.val)
        ((P.supportObject (P.unionSupport U)).alg.action g a).property) =
      P.pointQuot x (P.obj.alg.action g (P.piece U hd hU i a.val a.property))
    refine (P.piece_apply U hd hU i _ _ x).trans ?_
    by_cases hx : x∈U i
    · rw [ite_eq_left hx]
      apply P.pointQuot_eq_action
      exact ((P.piece_apply U hd hU i _ _ _).trans (ite_eq_left ((U i).smul_mem' g⁻¹ hx))).symm
    · rw [ite_eq_right hx]
      rw [← map_zero (P.pointQuot x),← map_zero (P.obj.alg.action g)]
      apply P.pointQuot_eq_action
      exact (((P.piece_apply U hd hU i _ _ _).trans
        (ite_eq_right (fun h => hx (by simpa using (U i).smul_mem' g h)))).trans
          (map_zero (P.pointQuot (g⁻¹ • x))).symm).symm

def piecesRaw : B →⋆ₙₐ[ℂ] lp (fun i => (P.supportObject (U i)).alg.carrier) ∞ where
  toFun a := ⟨fun i => (P.pieceHom U hd hU i).toHom a,memℓp_infty ⟨‖a‖,by
    rintro _ ⟨i,rfl⟩
    exact (P.pieceHom U hd hU i).norm_le a⟩⟩
  map_zero' := lp.ext (funext fun i => map_zero (P.pieceHom U hd hU i).toHom)
  map_add' a b := lp.ext (funext fun i => map_add (P.pieceHom U hd hU i).toHom a b)
  map_mul' a b := lp.ext (funext fun i => map_mul (P.pieceHom U hd hU i).toHom a b)
  map_smul' c a := lp.ext (funext fun i => map_smul (P.pieceHom U hd hU i).toHom c a)
  map_star' a := lp.ext (funext fun i => map_star (P.pieceHom U hd hU i).toHom a)

omit [SecondCountableTopology G] in
theorem piecesRaw_mem (a : B) :
    P.piecesRaw U hd hU a ∈ c0CoefficientSum (𝕜:=ℂ) («A»:=fun i => (P.supportObject (U i)).alg.carrier) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let K := {x : X | ε/2≤‖P.pointQuot x a.val‖}
  have hK : IsCompact K := P.pointQuot_superlevel_compact a.val (half_pos hε)
  have hKU : K ⊆ ⋃ i,(U i : Set X) := by
    intro x hx
    by_contra hn
    have he := P.pointQuot_eq_zero_of_supportIdeal S a.prop x hn
    change ε/2≤‖P.pointQuot x a.val‖ at hx
    rw [he,norm_zero] at hx
    linarith
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun i => (U i : Set X)) hU hKU
  let b := boundedTruncate s (P.piecesRaw U hd hU a)
  refine ⟨b,⟨s,fun i hi => by change (if i∈s then _ else 0)=0; rw [ite_eq_right hi]⟩,?_⟩
  rw [dist_eq_norm]
  refine (lp.norm_le_of_forall_le (half_pos hε).le (fun i => ?_)).trans_lt (half_lt_self hε)
  change ‖(P.pieceHom U hd hU i).toHom a - (if i∈s then (P.pieceHom U hd hU i).toHom a else 0)‖≤ε/2
  by_cases hi : i∈s
  · rw [ite_eq_left hi,sub_self,norm_zero]
    exact (half_pos hε).le
  · rw [ite_eq_right hi,sub_zero]
    change ‖P.piece U hd hU i a.val a.prop‖≤ε/2
    apply P.norm_le_of_pointQuot_norm_le _ (half_pos hε).le
    intro x
    rw [show P.pointQuot x (P.piece U hd hU i a.val a.prop) = if x∈U i then P.pointQuot x a.val else 0
      from P.piece_apply U hd hU i _ _ x]
    by_cases hx : x∈U i
    · rw [ite_eq_left hx]
      by_contra! hr
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hs (show x∈K from hr.le))
      by_cases hji : j=i
      · exact hi (hji ▸ hj)
      · exact disjoint_left.mp (hd (mem_univ j) (mem_univ i) hji) hxj hx
    · rw [ite_eq_right hx,norm_zero]
      exact (half_pos hε).le


variable [Countable ι]

def supportPiecesHom : EquivHom (P.supportObject S) T where
  toHom :=
    { toFun a := ⟨P.piecesRaw U hd hU a,P.piecesRaw_mem U hd hU a⟩
      map_zero' := Subtype.ext (map_zero (P.piecesRaw U hd hU))
      map_add' a b := Subtype.ext (map_add (P.piecesRaw U hd hU) a b)
      map_mul' a b := Subtype.ext (map_mul (P.piecesRaw U hd hU) a b)
      map_smul' c a := Subtype.ext (map_smul (P.piecesRaw U hd hU) c a)
      map_star' a := Subtype.ext (map_star (P.piecesRaw U hd hU) a) }
  equivariant g a := Subtype.ext (lp.ext (funext fun i => (P.pieceHom U hd hU i).equivariant g a))

omit [SecondCountableTopology G] in
theorem supportPiecesHom_injective : Function.Injective (P.supportPiecesHom U hd hU).toHom := by
  intro a b h
  apply Subtype.ext
  apply P.pointQuot_ext
  intro x
  by_cases hx : x∈S
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have he := congrArg (fun c : (T).alg.carrier => P.pointQuot x (c.val i).val) h
    change P.pointQuot x (P.piece U hd hU i a.val a.prop) =
      P.pointQuot x (P.piece U hd hU i b.val b.prop) at he
    have he' := (P.piece_apply U hd hU i _ _ x).symm.trans (he.trans (P.piece_apply U hd hU i _ _ x))
    have hi' : x∈U i := hi
    rwa [ite_eq_left hi',ite_eq_left hi'] at he'
  · rw [P.pointQuot_eq_zero_of_supportIdeal S a.prop x hx,
      P.pointQuot_eq_zero_of_supportIdeal S b.prop x hx]

omit [SecondCountableTopology G] in
theorem supportPiecesHom_incl (i : ι) (a : (P.supportObject (U i)).alg.carrier) :
    (P.supportPiecesHom U hd hU).toHom ((P.includeSupport (P.le_unionSupport U i)).toHom a) =
      (Coproduct.ιHom Y i).toHom a := by
  apply Subtype.ext
  apply lp.ext
  funext j
  apply Subtype.ext
  apply P.pointQuot_ext
  intro x
  change P.pointQuot x (P.piece U hd hU j a.val
      ((P.includeSupport (P.le_unionSupport U i)).toHom a).property) =
    P.pointQuot x (((lp.single (E := fun i => (P.supportObject (U i)).alg.carrier) ∞ i a) j).val)
  refine (P.piece_apply U hd hU j _ _ x).trans ?_
  by_cases hij : j=i
  · subst j
    rw [lp.single_apply_self]
    by_cases hx : x∈U i
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx,P.pointQuot_eq_zero_of_supportIdeal _ a.prop x hx]
  · rw [lp.single_apply_ne _ _ _ hij]
    change _ = P.pointQuot x (0:A)
    rw [map_zero]
    by_cases hx : x∈U j
    · rw [ite_eq_left hx]
      exact P.pointQuot_eq_zero_of_supportIdeal _ a.prop x
        (fun h => disjoint_left.mp (hd (mem_univ j) (mem_univ i) hij) hx h)
    · rw [ite_eq_right hx]

omit [SecondCountableTopology G] in
set_option backward.isDefEq.respectTransparency false in
theorem supportPiecesHom_surjective : Function.Surjective (P.supportPiecesHom U hd hU).toHom := by
  have hc := nonUnitalStarHom_isClosed_range (P.supportPiecesHom U hd hU).toHom
  intro b
  apply closure_minimal (t := range (P.supportPiecesHom U hd hU).toHom) ?_ hc
    (dense_iUnion_c0CoefficientStage b)
  intro c hc'
  obtain ⟨s,hs⟩ := mem_iUnion.mp hc'
  refine ⟨∑ i∈s,(P.includeSupport (P.le_unionSupport U i)).toHom (c.val i),?_⟩
  rw [map_sum]
  conv_rhs => rw [c0CoefficientStage_eq_sum c hs]
  exact Finset.sum_congr rfl fun i _ => P.supportPiecesHom_incl U hd hU i (c.val i)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

def supportPiecesIso : P.supportObject S ≅ T :=
  MeyerNest.KKCone.isoOfBijective (P.supportPiecesHom U hd hU)
    ⟨P.supportPiecesHom_injective U hd hU,P.supportPiecesHom_surjective U hd hU⟩

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
