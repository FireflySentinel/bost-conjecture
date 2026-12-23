module

public import Bost.KK.Graded.GradingAction
public import Bost.KK.Uniqueness.SelfAdjoint
public import Bost.LocallyCompact.CompactMultiplierContinuity
public import Bost.LocallyCompact.NormContinuousEndomorphisms
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Uniqueness Bost.Statement

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    {κA : CoefficientGrading α} {κB : CoefficientGrading β}
    (c : GradedKasparovCycle κA κB)

local notation "M" => c.E.hilbert
local notation "D" => HilbertModule.adjointable (M)
local notation "K" => HilbertModule.compactOperators (M)
local notation "Γ" => c.moduleGrading.gradeConjHom
local notation "π" => c.correspondence.repAdj

theorem gradedLocalPerturbation_leftOfStar {D₀ : D} (h : ∀ a, (D₀*(π) a).val∈K) (a : A) :
    ((π) a*star D₀).val∈K := by
  have hK := star_val_mem_compact (M) (h (star a))
  rw [star_mul,c.correspondence.repAdj_star,star_star] at hK
  exact hK

theorem gradedLocalPerturbation_rightOfStar {D₀ : D} (h : ∀ a, ((π) a*D₀).val∈K) (a : A) :
    (star D₀*(π) a).val∈K := by
  have hK := star_val_mem_compact (M) (h (star a))
  rw [star_mul,c.correspondence.repAdj_star,star_star] at hK
  exact hK

theorem gradedAdmissible_add_local (D₀ : D) (hOdd : (Γ) D₀=-D₀)
    (hL : ∀ a, ((π) a*D₀).val∈K) (hR : ∀ a, (D₀*(π) a).val∈K) :
    c.GradedAdmissibleOperator (c.operator+D₀) := by
  have hOp : (Γ) c.operator = -c.operator := c.gradeConj_operator
  have ho : (Γ) (c.operator+D₀)= -(c.operator+D₀) := by
    rw [map_add,hOp,hOdd,neg_add]
  refine ⟨fun x => ?_,fun a => ?_,fun a => ?_,fun a => ?_,fun g a => ?_⟩
  · have h := congrArg (fun U : D => U.val (c.grading x)) ho
    change c.grading ((c.operator+D₀).val (c.grading (c.grading x))) =
      -(c.operator+D₀).val (c.grading x) at h
    rwa [c.grading_square] at h
  · let F := c.operator
    let R := (π) a
    let R' := (π) (κA.grade a)
    change ((F+D₀)*R-R'*(F+D₀)).val ∈ K
    rw [show (F+D₀)*R-R'*(F+D₀) = (F*R-R'*F)+(D₀*R-R'*D₀) by noncomm_ring]
    exact (K).add_mem (c.compact_commutator a) ((K).sub_mem (hR a) (hL (κA.grade a)))
  · let F := c.operator
    let R := (π) a
    let R' := (π) (κA.grade a)
    change (((F+D₀)*(F+D₀)-1)*R).val ∈ K
    rw [show ((F+D₀)*(F+D₀)-1)*R = (F*F-1)*R +
      (F*(D₀*R)+D₀*(F*R-R'*F)) + ((D₀*R')*F+D₀*(D₀*R)) by noncomm_ring]
    exact (K).add_mem
      ((K).add_mem (c.compact_square a)
        ((K).add_mem ((M).adjointable_mul_mem_compact F (hR a))
          ((M).adjointable_mul_mem_compact D₀ (c.compact_commutator a))))
      ((K).add_mem ((M).mul_adjointable_mem_compact F (hR (κA.grade a)))
        ((M).adjointable_mul_mem_compact D₀ (hR a)))
  · let F := c.operator
    let R := (π) a
    change (((F+D₀)-star (F+D₀))*R).val ∈ K
    rw [star_add,show ((F+D₀)-(star F+star D₀))*R =
      (F-star F)*R+(D₀*R-star D₀*R) by noncomm_ring]
    exact (K).add_mem (c.compact_adjoint a) ((K).sub_mem (hR a) (c.gradedLocalPerturbation_rightOfStar hL a))
  · let F := c.operator
    let R := (π) a
    let τ := c.E.conjugationStarAlgHom g
    have ht : ((τ D₀)*R).val ∈ K := by
      have hα : α g (α g⁻¹ a) = a := by
        rw [← α.mul_apply,mul_inv_cancel,α.one_apply]
      have hRep : c.E.translateMap g (c.representation (α g⁻¹ a)) = c.representation a :=
        (c.representation_equivariant g (α g⁻¹ a)).trans (congrArg c.representation hα)
      have he : c.E.translateMap g (D₀.val*c.representation (α g⁻¹ a)) = ((τ D₀)*R).val :=
        (c.E.translateMap_mul g D₀.val (c.representation (α g⁻¹ a))).trans
          (congrArg (c.E.translateMap g D₀.val * ·) hRep)
      exact he ▸ c.E.translate_mem_compact g (hR (α g⁻¹ a))
    change ((τ (F+D₀)-(F+D₀))*R).val ∈ K
    rw [map_add,show (τ F+τ D₀-(F+D₀))*R =
      (τ F-F)*R+(τ D₀*R-D₀*R) by noncomm_ring]
    exact (K).add_mem (c.compact_equivariance g a) ((K).sub_mem ht (hR a))

variable [IsTopologicalGroup G]

private theorem gradedLocalPerturbation_defect (D₀ : D) (hR : ∀ a, (D₀*(π) a).val∈K) (a : A) :
    Continuous fun g : G => (c.E.translateMap g D₀.val-D₀.val)*c.representation a := by
  let : α.StronglyContinuous := c.continuous_domain
  let : c.E.StronglyContinuous := c.continuous_module
  let P (g : G) : K := ⟨(D₀*(π) (α g⁻¹ a)).val,hR (α g⁻¹ a)⟩
  have hRep : Continuous c.representation := AddMonoidHomClass.continuous_of_bound c.representation 1
    (fun b => (c.representation_bound b).trans_eq (one_mul _).symm)
  have hP : Continuous P := by
    apply Continuous.subtype_mk
    exact continuous_const.mul (hRep.comp ((c.continuous_domain.continuous_orbit a).comp continuous_inv))
  have ht := c.E.continuous_translate_compact_uncurry.comp (continuous_id.prodMk hP)
  refine (ht.sub (continuous_const : Continuous fun _ : G => D₀.val*c.representation a)).congr fun g => ?_
  change c.E.translateMap g (D₀.val*c.representation (α g⁻¹ a))-D₀.val*c.representation a=
    (c.E.translateMap g D₀.val-D₀.val)*c.representation a
  rw [c.E.translateMap_mul,c.representation_equivariant,← α.mul_apply,mul_inv_cancel,α.one_apply,sub_mul]

theorem gradedDefect_add_local (D₀ : D) (hR : ∀ a, (D₀*(π) a).val∈K) (a : A) :
    Continuous fun g : G =>
      (c.E.translateMap g (c.operator+D₀).val-(c.operator+D₀).val)*c.representation a := by
  refine ((c.continuous_equivariance_defect a).add
    (c.gradedLocalPerturbation_defect D₀ hR a)).congr fun g => ?_
  change (c.E.translateMap g c.operator.val-c.operator.val)*c.representation a +
      (c.E.translateMap g D₀.val-D₀.val)*c.representation a =
    (c.E.translateMap g (c.operator.val+D₀.val)-(c.operator.val+D₀.val))*c.representation a
  rw [map_add]
  simp only [sub_mul,add_mul]
  abel

end Bost.Analytic.GradedKasparovCycle
