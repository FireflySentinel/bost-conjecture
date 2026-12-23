module

public import Bost.KK.Existence.TensorConnectionEquivariance
public import Bost.LocallyCompact.KasparovAveragingCompact
public import Bost.Analytic.InternalTensorConnectionEquivariance
public import Bost.KK.Relations

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap Bost.KK.Uniqueness Filter MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Topology

section

variable {𝕜 : Type} [RCLike 𝕜] {B C : Type*}
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]

theorem adjointable_graded_commutator_compact (Y : HilbertModule 𝕜 B) (X : HilbertModule 𝕜 C)
    (π : Y.adjointable →⋆ₐ[𝕜] X.adjointable) (hπ : ∀ S, ‖π S‖ ≤ ‖S‖)
    (g : Y.adjointable) (hg : g*g=1) (hgs : star g=g) (F : X.adjointable) (hf : star F=F)
    (Z : Y.V → Y.V → X.adjointable) (hZ : ∀ x y, star (Z x y)=Z y x)
    (hA : ∀ a b, (F*π (Y.adjointableRankOne a b)-Z (g.val a) b).val ∈ X.compactOperators)
    (K : Y.adjointable) (hK : K.val ∈ Y.compactOperators) :
    (F*π K-π (g*K*g)*F).val ∈ X.compactOperators := by
  let L : Y.adjointable →L[𝕜] (X.V →L[𝕜] X.V) :=
    ({toFun := fun S => (π S).val, map_add' := fun S R => congrArg Subtype.val (π.map_add' S R),
      map_smul' := fun r S => congrArg Subtype.val (π.toAlgHom.toLinearMap.map_smul r S)} :
        Y.adjointable →ₗ[𝕜] (X.V →L[𝕜] X.V)).mkContinuous 1 (fun S => (hπ S).trans_eq (one_mul _).symm)
  let R : Y.adjointable →L[𝕜] Y.adjointable :=
    ((ContinuousLinearMap.mul 𝕜 _).flip g).comp (ContinuousLinearMap.mul 𝕜 _ g)
  let H := ((ContinuousLinearMap.mul 𝕜 _ F.val).comp L)-((ContinuousLinearMap.mul 𝕜 _).flip F.val).comp (L.comp R)
  change H K ∈ X.compactOperators
  refine Y.mapsTo_compact_of_adjointable X H (fun x y => ?_) hK
  have hgg (v : Y.V) : g.val (g.val v)=v := congrArg (fun S : Y.adjointable => S.val v) hg
  have hRank : g*Y.adjointableRankOne x y*g=Y.adjointableRankOne (g.val x) (g.val y) := by
    apply Subtype.ext
    change g.val*Y.rankOne x y*g.val=Y.rankOne (g.val x) (g.val y)
    rw [Y.adjointable_mul_rankOne,Y.rankOne_mul_adjointable,hgs]
  have h₁ := hA x y
  have h₂ := star_val_mem_compact X (hA (g.val y) (g.val x))
  rw [star_sub,star_mul,← map_star,adjointableRankOne_star,hf,hZ,hgg] at h₂
  have hE : H (Y.adjointableRankOne x y)=
      (F*π (Y.adjointableRankOne x y)-Z (g.val x) y).val-
      (π (Y.adjointableRankOne (g.val x) (g.val y))*F-Z (g.val x) y).val := by
    change (F*π (Y.adjointableRankOne x y)-π (g*Y.adjointableRankOne x y*g)*F).val=
      ((F*π (Y.adjointableRankOne x y)-Z (g.val x) y)-
        (π (Y.adjointableRankOne (g.val x) (g.val y))*F-Z (g.val x) y)).val
    rw [hRank,sub_sub_sub_cancel_right]
  rw [hE]
  exact X.compactOperators.sub_mem h₁ h₂

end

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (M : HilbertModule 𝕜 B)


variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} (d : KasparovCycle α β)

local notation "M'" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "T" => c.tensorHilbert (M')
local notation "ET" => c.tensorEquivariant d.E
local notation "col" => c.generalTensorCreation (M')
local notation "amp" => c.tensorAmpHom (M')

abbrev tensorAdjointableStarRing {E : Type*} [NonUnitalNormedRing E] [StarRing E] [CStarRing E]
    [NormedSpace 𝕜 E] [StarModule 𝕜 E] (X : HilbertModule 𝕜 E) : StarRing X.adjointable :=
  inferInstance

local instance tensorOddStar : Star (T).adjointable :=
  (tensorAdjointableStarRing (T)).toStarMul.toInvolutiveStar.toStar

def tensorMixedTerm (x y : (M').V) : (T).adjointable :=
  ⟨(col x).comp (c.operator.val.comp (c.generalTensorCreationAdjoint (M') y)),
    (col y).comp ((star c.operator).val.comp (c.generalTensorCreationAdjoint (M') x)), fun _ _ =>
      ((c.generalTensorCreation_isAdjoint (M') x _ _).trans (((N).isAdjoint_star c.operator _ _).trans
        (c.generalTensorCreation_swapped (M') y _ _)))⟩

omit [CStarRing A] in
theorem tensorMixedTerm_star (hc : star c.operator=c.operator) (x y : (M').V) :
    star (c.tensorMixedTerm d x y)=c.tensorMixedTerm d y x := by
  apply Subtype.ext
  apply ((T).isAdjoint_star (c.tensorMixedTerm d x y)).unique
  intro u v
  change (T).inner (col x (c.operator.val (c.generalTensorCreationAdjoint (M') y u))) v =
    (T).inner u (col y (c.operator.val (c.generalTensorCreationAdjoint (M') x v)))
  have he := (N).isAdjoint_star c.operator (c.generalTensorCreationAdjoint (M') y u) (c.generalTensorCreationAdjoint (M') x v)
  rw [hc] at he
  exact (c.generalTensorCreation_isAdjoint (M') x _ _).trans (he.trans (c.generalTensorCreation_swapped (M') y _ _))

omit [CStarRing A] in
theorem tensorMixedTerm_defect (F : (T).adjointable) (hF : c.GeneralTensorConnection d F) (a b : (M').V) :
    (F*(amp) ((M').adjointableRankOne a b)-c.tensorMixedTerm d (d.grading.val a) b).val ∈ (T).compactOperators := by
  have h := (T).precomp_mixedCompact (N) (T) (c.generalTensorCreationAdjoint (M') b) (col b)
    (c.generalTensorCreation_swapped (M') b) (hF a)
  have he : (F*(amp) ((M').adjointableRankOne a b)-c.tensorMixedTerm d (d.grading.val a) b).val =
      (F.val.comp (col a)-(col (d.grading.val a)).comp c.operator.val).comp (c.generalTensorCreationAdjoint (M') b) := by
    change F.val.comp (((amp) ((M').adjointableRankOne a b)).val)-(col (d.grading.val a)).comp
      (c.operator.val.comp (c.generalTensorCreationAdjoint (M') b)) = _
    rw [tensorAmpRankOne,sub_comp]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [he]
  exact h

omit [CStarRing A] in
theorem tensorConnectionCompact_graded (hc : star c.operator=c.operator) (F : (T).adjointable) (hf : star F=F)
    (hF : c.GeneralTensorConnection d F) (K : (M').adjointable) (hK : K.val ∈ (M').compactOperators) :
    (F*(amp) K-(amp) (d.grading*K*d.grading)*F).val ∈ (T).compactOperators :=
  adjointable_graded_commutator_compact (M') (T) (amp) (fun S => c.tensorAmp_norm_le (M') S)
    d.grading d.grading_square d.grading_star F hf (fun x y => c.tensorMixedTerm d x y)
    (fun x y => c.tensorMixedTerm_star d hc x y) (fun a b => c.tensorMixedTerm_defect d F hF a b) K hK

omit [CStarRing A] in
theorem tensorConnectionCompact_odd (hc : star c.operator=c.operator) (F : (T).adjointable) (hf : star F=F)
    (hF : c.GeneralTensorConnection d F) (K : (M').adjointable) (hK : K.val ∈ (M').compactOperators)
    (hOdd : d.grading*K=-(K*d.grading)) :
    (F*(amp) K+(amp) K*F).val ∈ (T).compactOperators := by
  have h := c.tensorConnectionCompact_graded d hc F hf hF K hK
  have he : d.grading*K*d.grading=-K := by
    calc
      _ = -(K*d.grading)*d.grading := congrArg (·*d.grading) hOdd
      _ = -(K*d.grading*d.grading) := by
        apply Subtype.ext
        apply neg_mul
      _ = -K := congrArg Neg.neg (by rw [mul_assoc,d.grading_square,mul_one])
  have hN : -(amp) K*F = -((amp) K*F) := by
    apply Subtype.ext
    apply neg_mul
  rw [he,map_neg,hN] at h
  change (F.val*(amp K).val- -((amp K).val*F.val)) ∈ (T).compactOperators at h
  rw [sub_neg_eq_add] at h
  exact h

omit [CStarRing A] in
theorem tensorLocalizedAnticommutator_perturb (hc : star c.operator=c.operator)
    (F : (T).adjointable) (hf : star F=F) (hF : c.GeneralTensorConnection d F)
    (hCom : ∀ a, (F.val*c.tensorRepresentation d a-c.tensorRepresentation d a*F.val) ∈ (T).compactOperators)
    (S R : (M').adjointable) (hOdd : d.grading*(S-R)=-((S-R)*d.grading))
    (hK : ∀ a, ((S-R)*repAdj d a).val ∈ (M').compactOperators)
    (a : A) (hPos : ∃ k ∈ (T).compactOperators, IsPositiveOperator (M := (T))
      (c.tensorRepresentation d a*(((amp) S).val*F.val+F.val*((amp) S).val)*c.tensorRepresentation d (star a)+k)) :
    ∃ k ∈ (T).compactOperators, IsPositiveOperator (M := (T))
      (c.tensorRepresentation d a*(((amp) R).val*F.val+F.val*((amp) R).val)*c.tensorRepresentation d (star a)+k) := by
  obtain ⟨k,hk,hkpos⟩ := hPos
  let L := (S-R)*repAdj d (star a)
  have hLe : d.grading*repAdj d (star a)=repAdj d (star a)*d.grading :=
    Subtype.ext (d.representation_even (star a))
  have hLo : d.grading*L=-(L*d.grading) := by
    dsimp only [L]
    calc
      _ = (d.grading*(S-R))*repAdj d (star a) := (mul_assoc _ _ _).symm
      _ = -(((S-R)*d.grading)*repAdj d (star a)) := by
        rw [hOdd]
        apply Subtype.ext
        apply neg_mul
      _ = _ := congrArg Neg.neg (by rw [mul_assoc,hLe,← mul_assoc])
  have hA := c.tensorConnectionCompact_odd d hc F hf hF L (hK (star a)) hLo
  let U := ((amp) (S-R)).val
  let π := c.tensorRepresentation d
  let K := π a*(U*F.val+F.val*U)*π (star a)
  have hK' : K ∈ (T).compactOperators := by
    have hA' : F.val*((amp) L).val+((amp) L).val*F.val ∈ (T).compactOperators := hA
    have hAL : ((amp) L).val=U*π (star a) := congrArg Subtype.val (map_mul (amp) (S-R) (repAdj d (star a)))
    rw [hAL] at hA'
    have hE : K=π a*(F.val*(U*π (star a))+(U*π (star a))*F.val+U*(F.val*π (star a)-π (star a)*F.val)) := by
      dsimp only [K]
      noncomm_ring
    rw [hE]
    exact (T).adjointable_mul_mem_compact ((amp) (repAdj d a))
      ((T).compactOperators.add_mem hA' ((T).adjointable_mul_mem_compact ((amp) (S-R)) (hCom (star a))))
  have hEq : π a*(((amp) R).val*F.val+F.val*((amp) R).val)*π (star a)+(k+K)=
      π a*(((amp) S).val*F.val+F.val*((amp) S).val)*π (star a)+k := by
    have hS : U=((amp) S).val-((amp) R).val := congrArg Subtype.val (map_sub (amp) S R)
    dsimp only [K]
    rw [hS]
    noncomm_ring
  exact ⟨k+K,(T).compactOperators.add_mem hk hK',hEq.symm ▸ hkpos⟩

end Bost.Analytic.KasparovCycle
