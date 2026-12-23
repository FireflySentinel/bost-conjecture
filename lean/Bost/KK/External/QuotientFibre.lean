module

public import Bost.KK.External.QuotientCycle
public import Bost.LocallyCompact.KasparovGroupRestriction
public import Bost.Analytic.SeparablePathCoefficients
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public section

noncomputable section
open Bost.Analytic TopologicalSpace ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.External.CoefficientQuotient

universe u


variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [SeparableSpace C] [SeparableSpace B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  (p : ContinuousKasparovCycle.{_,0,_,_,u} α β) (c : ContinuousKasparovCycle.{_,0,_,_,u} α γ)
  (q : B →⋆ₙₐ[ℂ] C(I,C)) (hq : Function.Surjective q)
  (he : ∀ g b, q (β g b) = sectionAction (J := I) γ g (q b)) (t : I)

local instance quotientPathSep : SeparableSpace C(I,C) := separableSpace_pathCoefficients
local instance quotientPathOrder : PartialOrder C(I,C) := CStarAlgebra.spectralOrder _
local instance quotientPathStarOrder : StarOrderedRing C(I,C) := CStarAlgebra.spectralOrderedRing _

structure FibreData where
  map : p.E.hilbert.V →L[ℂ] c.E.hilbert.V
  dense : DenseRange map
  right : ∀ x b, map (p.E.hilbert.right b x) = c.E.hilbert.right (q b t) (map x)
  inner : ∀ x y, c.E.hilbert.inner (map x) (map y) = q (p.E.hilbert.inner x y) t
  action : ∀ g x, map (p.E.act g x) = c.E.act g (map x)
  grading : ∀ x, map (p.grading.val x) = c.grading.val (map x)
  representation : ∀ a x, map (p.representation a x) = c.representation a (map x)
  operator : ∀ x, map (p.operator.val x) = c.operator.val (map x)

variable (d : FibreData p c q t)

local notation "Q" => quotientCycle q hq he p
local notation "M" => p.E.hilbert
local notation "J" => evaluation (M) q hq

def fibreMap : (Q).E.hilbert.V →L[ℂ] c.E.hilbert.V := LinearMap.extendOfNorm d.map.toLinearMap (J).toLinearMap

omit [SeparableSpace C] in
theorem fibreMap_apply (x : (M).V) : fibreMap p c q hq he t d (J x) = d.map x := by
  apply LinearMap.extendOfNorm_eq (dense_evaluation (M) q hq) _
  refine ⟨1,fun y => ?_⟩
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← c.E.hilbert.inner_norm,← (hilb (M) q hq).inner_norm]
  exact ((congrArg norm (d.inner y y)).le.trans (ContinuousMap.norm_coe_le_norm (q ((M).inner y y)) t)).trans
    (congrArg norm (evaluation_inner (M) q hq y y)).ge

def fibreEvaluation : KasparovFiberEvaluation (Q).toKasparovCycle t c.toKasparovCycle where
  map := fibreMap p c q hq he t d
  dense := by
    apply d.dense.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨J x,fibreMap_apply p c q hq he t d x⟩
  right x b := by
    obtain ⟨a,rfl⟩ := hq b
    let F := fibreMap p c q hq he t d
    refine (dense_evaluation (M) q hq).induction_on x
      (isClosed_eq (F.continuous.comp (((Q).E.hilbert.right (q a)).continuous)) ((c.E.hilbert.right (q a t)).continuous.comp F.continuous)) fun y => ?_
    have h₁ := evaluation_right (M) q hq y a
    have h₂ := fibreMap_apply p c q hq he t d ((M).right a y)
    have h₃ := fibreMap_apply p c q hq he t d y
    exact (congrArg F h₁).symm.trans (h₂.trans ((d.right y a).trans
      (congrArg (c.E.hilbert.right (q a t)) h₃.symm)))
  inner x y := by
    refine (dense_evaluation (M) q hq).induction_on₂
      (isClosed_eq (c.E.hilbert.continuous_pairing.comp (((fibreMap p c q hq he t d).continuous.comp continuous_fst).prodMk
        ((fibreMap p c q hq he t d).continuous.comp continuous_snd)))
        ((ContinuousMap.evalCLM ℂ t).continuous.comp (Q).E.hilbert.continuous_pairing)) (fun u v => ?_) x y
    rw [fibreMap_apply,fibreMap_apply,d.inner]
    exact (congrArg (fun b : C(I,C) => b t) (evaluation_inner (M) q hq u v)).symm
  action g x := by
    let F := fibreMap p c q hq he t d
    refine (dense_evaluation (M) q hq).induction_on x
      (isClosed_eq (F.continuous.comp ((Q).E.act g).continuous) ((c.E.act g).continuous.comp F.continuous)) fun y => ?_
    have h₁ := act_eval q hq p.E he g y
    have h₂ := fibreMap_apply p c q hq he t d (p.E.act g y)
    have h₃ := fibreMap_apply p c q hq he t d y
    exact (congrArg F h₁).trans (h₂.trans ((d.action g y).trans (congrArg (c.E.act g) h₃.symm)))
  grading x := by
    let F := fibreMap p c q hq he t d
    refine (dense_evaluation (M) q hq).induction_on x
      (isClosed_eq (F.continuous.comp ((Q).grading.val).continuous) (c.grading.val.continuous.comp F.continuous)) fun y => ?_
    have h₁ := operator_apply (M) q hq (p.grading) y
    have h₂ := fibreMap_apply p c q hq he t d (p.grading.val y)
    have h₃ := fibreMap_apply p c q hq he t d y
    exact (congrArg F h₁).trans (h₂.trans ((d.grading y).trans (congrArg (c.grading.val) h₃.symm)))
  representation a x := by
    let F := fibreMap p c q hq he t d
    refine (dense_evaluation (M) q hq).induction_on x
      (isClosed_eq (F.continuous.comp ((Q).representation a).continuous) ((c.representation a).continuous.comp F.continuous)) fun y => ?_
    have h₁ := operator_apply (M) q hq (p.toKasparovCycle.adjointableRepresentation a) y
    have h₂ := fibreMap_apply p c q hq he t d (p.representation a y)
    have h₃ := fibreMap_apply p c q hq he t d y
    exact (congrArg F h₁).trans (h₂.trans ((d.representation a y).trans (congrArg (c.representation a) h₃.symm)))
  operator x := by
    let F := fibreMap p c q hq he t d
    refine (dense_evaluation (M) q hq).induction_on x
      (isClosed_eq (F.continuous.comp ((Q).operator.val).continuous) (c.operator.val.continuous.comp F.continuous)) fun y => ?_
    have h₁ := operator_apply (M) q hq (p.operator) y
    have h₂ := fibreMap_apply p c q hq he t d (p.operator.val y)
    have h₃ := fibreMap_apply p c q hq he t d y
    exact (congrArg F h₁).trans (h₂.trans ((d.operator y).trans (congrArg (c.operator.val) h₃.symm)))

end Bost.KK.External.CoefficientQuotient
