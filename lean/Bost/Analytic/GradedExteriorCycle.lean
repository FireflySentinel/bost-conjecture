module

public import Bost.Analytic.GradedExteriorTwist
public import Bost.LocallyCompact.KasparovUnitization

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.Analytic

universe u v w t

variable {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} {B : Type w} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    (c : ContinuousKasparovCycle.{u,0,v,w,t} α β)
    (κ : CoefficientGrading α) (κB : CoefficientGrading β)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "V₀" => c.E.hilbert.V
local notation "Γ" => c.grading
local notation "F" => c.operator
local notation "ρ" => c.toKasparovCycle.adjointableRepresentation
local notation "P" => gradingProjection c.grading
local notation "U" => (1-gradingProjection c.grading : c.E.hilbert.adjointable)

structure GradingTransport where
  J : V₀ →ₗᵢ[ℂ] V₀
  square (x : V₀) : J (J x) = x
  right (x : V₀) (b : B) : J ((M).right b x) = (M).right (κB.grade b) (J x)
  inner (x y : V₀) : (M).inner (J x) (J y) = κB.grade ((M).inner x y)
  equivariant (g : G) (x : V₀) : J (c.E.act g x) = c.E.act g (J x)
  grading (x : V₀) : J ((Γ).val x) = (Γ).val (J x)
  operator (x : V₀) : J ((F).val x) = (F).val (J x)
  representation (a : A) (x : V₀) : J (c.representation a x) = c.representation (κ.grade a) (J x)

theorem gradingProjection_star : star P = P := by
  unfold gradingProjection
  rw [star_smul,star_add,star_one,c.grading_star]
  congr 1
  norm_num

theorem gradingProjection_commutes_rep (a : A) : P * ρ a = ρ a * P :=
  gradingProjection_commutes Γ (ρ a) (Subtype.ext (c.representation_even a))

def gradedExteriorRep : A →⋆ₙₐ[ℂ] D :=
  twistedRepresentation ρ ((ρ).comp κ.grade) P (gradingProjection_square Γ c.grading_square)
    (gradingProjection_star c) (gradingProjection_commutes_rep c) (fun a => gradingProjection_commutes_rep c (κ.grade a))

theorem gradedExteriorRep_apply (a : A) :
    gradedExteriorRep c κ a = P * ρ a + U * ρ (κ.grade a) := rfl

theorem grading_action_square (x : V₀) : (Γ).val ((Γ).val x) = x :=
  DFunLike.congr_fun (congrArg Subtype.val c.grading_square) x

theorem grading_preserves_inner (x y : V₀) : (M).inner ((Γ).val x) ((Γ).val y) = (M).inner x y := by
  have h := (M).isAdjoint_star Γ
  rw [c.grading_star] at h
  exact (h x ((Γ).val y)).trans (congrArg ((M).inner x) (grading_action_square c y))

def gradingLinearIsometry : V₀ →ₗᵢ[ℂ] V₀ where
  toLinearMap := (Γ).val.toLinearMap
  norm_map' x := by
    have h : ‖(Γ).val x‖^2=‖x‖^2 :=
      (((M).inner_norm ((Γ).val x)).symm.trans (congrArg norm (grading_preserves_inner c x x))).trans ((M).inner_norm x)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

variable (j : GradingTransport c κ κB)

def totalGrading : V₀ →ₗᵢ[ℂ] V₀ := (gradingLinearIsometry c).comp j.J

theorem totalGrading_square (x : V₀) : totalGrading c κ κB j (totalGrading c κ κB j x) = x := by
  change (Γ).val (j.J ((Γ).val (j.J x))) = x
  rw [j.grading,j.square,grading_action_square]

theorem totalGrading_right (x : V₀) (b : B) :
    totalGrading c κ κB j ((M).right b x) = (M).right (κB.grade b) (totalGrading c κ κB j x) := by
  change (Γ).val (j.J ((M).right b x)) = (M).right (κB.grade b) ((Γ).val (j.J x))
  rw [j.right,((M).isAdjoint_star Γ).rightLinear]

theorem totalGrading_inner (x y : V₀) :
    (M).inner (totalGrading c κ κB j x) (totalGrading c κ κB j y) = κB.grade ((M).inner x y) := by
  change (M).inner ((Γ).val (j.J x)) ((Γ).val (j.J y)) = _
  rw [grading_preserves_inner,j.inner]

theorem grading_action_equivariant (g : G) (x : V₀) :
    (Γ).val (c.E.act g x) = c.E.act g ((Γ).val x) := by
  have h := DFunLike.congr_fun (congrArg Subtype.val (c.grading_equivariant g)) (c.E.act g x)
  change c.E.act g ((Γ).val (c.E.act g⁻¹ (c.E.act g x))) = (Γ).val (c.E.act g x) at h
  have he := c.E.act_inv g⁻¹ x
  rw [inv_inv] at he
  rw [he] at h
  exact h.symm

theorem totalGrading_equivariant (g : G) (x : V₀) :
    totalGrading c κ κB j (c.E.act g x) = c.E.act g (totalGrading c κ κB j x) := by
  change (Γ).val (j.J (c.E.act g x)) = c.E.act g ((Γ).val (j.J x))
  rw [j.equivariant,grading_action_equivariant]

theorem gradingProjection_apply (x : V₀) : (P).val x = (1/2:ℂ) • (x+(Γ).val x) := rfl

theorem totalGrading_projection (x : V₀) :
    totalGrading c κ κB j ((P).val x) = (P).val (totalGrading c κ κB j x) := by
  change (Γ).val (j.J ((P).val x)) = (P).val ((Γ).val (j.J x))
  rw [gradingProjection_apply,gradingProjection_apply,map_smul,map_add,j.grading,map_smul,map_add]

theorem totalGrading_rep_standard (a : A) (x : V₀) :
    totalGrading c κ κB j (c.representation a x) = c.representation (κ.grade a) (totalGrading c κ κB j x) := by
  change (Γ).val (j.J (c.representation a x)) = c.representation (κ.grade a) ((Γ).val (j.J x))
  rw [j.representation]
  exact DFunLike.congr_fun (c.representation_even (κ.grade a)) (j.J x)

theorem gradedExteriorRep_grade (a : A) (x : V₀) :
    totalGrading c κ κB j ((gradedExteriorRep c κ a).val x) =
      (gradedExteriorRep c κ (κ.grade a)).val (totalGrading c κ κB j x) := by
  rw [gradedExteriorRep_apply,gradedExteriorRep_apply,κ.involutive]
  change totalGrading c κ κB j ((P).val (c.representation a x) +
    (c.representation (κ.grade a) x - (P).val (c.representation (κ.grade a) x))) =
      (P).val (c.representation (κ.grade a) (totalGrading c κ κB j x)) +
        (c.representation a (totalGrading c κ κB j x) -
          (P).val (c.representation a (totalGrading c κ κB j x)))
  rw [map_add,map_sub,totalGrading_projection,totalGrading_projection,totalGrading_rep_standard,
    totalGrading_rep_standard,κ.involutive]

theorem totalGrading_operator_odd (x : V₀) :
    totalGrading c κ κB j ((F).val x) = - (F).val (totalGrading c κ κB j x) := by
  change (Γ).val (j.J ((F).val x)) = -(F).val ((Γ).val (j.J x))
  rw [j.operator]
  exact DFunLike.congr_fun (congrArg Subtype.val c.operator_odd) (j.J x)

theorem translated_gradingProjection (g : G) (x : V₀) :
    c.E.act g ((P).val x) = (P).val (c.E.act g x) := by
  rw [gradingProjection_apply,gradingProjection_apply,map_smul,map_add,grading_action_equivariant]

theorem gradedExteriorRep_equivariant (g : G) (a : A) :
    c.E.translateMap g (gradedExteriorRep c κ a).val = (gradedExteriorRep c κ (α g a)).val := by
  apply ContinuousLinearMap.ext
  intro x
  rw [c.E.translateMap_apply,gradedExteriorRep_apply,gradedExteriorRep_apply]
  change c.E.act g ((P).val (c.representation a (c.E.act g⁻¹ x)) +
    (c.representation (κ.grade a) (c.E.act g⁻¹ x) -
      (P).val (c.representation (κ.grade a) (c.E.act g⁻¹ x)))) =
    (P).val (c.representation (α g a) x) +
      (c.representation (κ.grade (α g a)) x - (P).val (c.representation (κ.grade (α g a)) x))
  have h (a : A) := DFunLike.congr_fun (c.representation_equivariant g a) x
  change ∀ a : A, c.E.act g (c.representation a (c.E.act g⁻¹ x)) = c.representation (α g a) x at h
  rw [map_add,map_sub,translated_gradingProjection,translated_gradingProjection,h,h,κ.equivariant]

theorem gradedExteriorRep_compact_commutator (a : A) :
    ((F).val * (gradedExteriorRep c κ a).val - (gradedExteriorRep c κ (κ.grade a)).val * (F).val) ∈ (M).compactOperators := by
  rw [gradedExteriorRep_apply,gradedExteriorRep_apply,κ.involutive]
  have h := graded_twisted_commutator P F (ρ a) (ρ (κ.grade a)) (gradingProjection_exchange Γ F c.operator_odd)
  change (F*(P*ρ a+U*ρ (κ.grade a))-(P*ρ (κ.grade a)+U*ρ a)*F).val ∈ (M).compactOperators
  rw [h]
  exact Submodule.add_mem _ ((M).adjointable_mul_mem_compact U (c.compact_commutator a))
      ((M).adjointable_mul_mem_compact P (c.compact_commutator (κ.grade a)))

theorem square_commutes_projection {R : Type*} [Ring R] (f p : R) (h : f*p=(1-p)*f) :
    (f*f-1)*p = p*(f*f-1) := by
  have h' : f*(1-p)=p*f := by rw [mul_sub,mul_one,h,sub_mul,one_mul,sub_sub_cancel]
  rw [sub_mul,mul_sub,one_mul,mul_one,mul_assoc,h,← mul_assoc,h',mul_assoc]

theorem gradingProjection_square_comm : (F*F-1) * P = P*(F*F-1) :=
  square_commutes_projection F P (gradingProjection_exchange Γ F c.operator_odd)

theorem gradedExteriorRep_compact_square (a : A) :
    (((F).val * (F).val - 1) * (gradedExteriorRep c κ a).val) ∈ (M).compactOperators := by
  rw [gradedExteriorRep_apply]
  have h := twisted_defect P (F*F-1) (ρ a) (ρ (κ.grade a)) (gradingProjection_square_comm c)
  change ((F*F-1)*(P*ρ a+U*ρ (κ.grade a))).val ∈ (M).compactOperators
  rw [h]
  exact Submodule.add_mem _ ((M).adjointable_mul_mem_compact P (c.compact_square a))
      ((M).adjointable_mul_mem_compact U (c.compact_square (κ.grade a)))

theorem star_operator_odd : Γ * star F = -(star F * Γ) := by
  have h := congrArg star c.operator_odd
  rw [star_mul,star_neg,star_mul,c.grading_star] at h
  rw [h,neg_neg]

theorem gradingProjection_adjoint_exchange : (F-star F)*P = U*(F-star F) := by
  rw [sub_mul,mul_sub,gradingProjection_exchange Γ F c.operator_odd,
    gradingProjection_exchange Γ (star F) (star_operator_odd c)]

theorem exchanged_defect_ring {R : Type*} [Ring R] (S p a b : R) (h : S*p=(1-p)*S) :
    S*(p*a+(1-p)*b) = (1-p)*(S*a)+p*(S*b) := by
  have h' : S*(1-p)=p*S := by rw [mul_sub,mul_one,h,sub_mul,one_mul,sub_sub_cancel]
  rw [mul_add,←mul_assoc,←mul_assoc,h,h',mul_assoc,mul_assoc]

theorem exchanged_defect {S : D} (h : S*P=U*S) (a : A) :
    S * gradedExteriorRep c κ a = U*(S*ρ a)+P*(S*ρ (κ.grade a)) := by
  rw [gradedExteriorRep_apply]
  exact exchanged_defect_ring S P (ρ a) (ρ (κ.grade a)) h

theorem gradedExteriorRep_compact_adjoint (a : A) :
    (((F).val - (star F).val) * (gradedExteriorRep c κ a).val) ∈ (M).compactOperators := by
  have h := exchanged_defect c κ (gradingProjection_adjoint_exchange c) a
  change ((F-star F)*gradedExteriorRep c κ a).val ∈ (M).compactOperators
  rw [h]
  exact Submodule.add_mem _ ((M).adjointable_mul_mem_compact U (c.compact_adjoint a))
      ((M).adjointable_mul_mem_compact P (c.compact_adjoint (κ.grade a)))

theorem translate_comm_odd (g : G) : Γ * c.E.translate g F = -(c.E.translate g F*Γ) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (Γ).val (c.E.act g ((F).val (c.E.act g⁻¹ x))) =
    -c.E.act g ((F).val (c.E.act g⁻¹ ((Γ).val x)))
  calc
    _ = c.E.act g ((Γ).val ((F).val (c.E.act g⁻¹ x))) := grading_action_equivariant c g _
    _ = c.E.act g (- (F).val ((Γ).val (c.E.act g⁻¹ x))) :=
      congrArg (c.E.act g) (DFunLike.congr_fun (congrArg Subtype.val c.operator_odd) (c.E.act g⁻¹ x))
    _ = _ := by rw [map_neg,grading_action_equivariant]

theorem gradingProjection_group_exchange (g : G) : (c.E.translate g F-F)*P = U*(c.E.translate g F-F) := by
  rw [sub_mul,mul_sub,gradingProjection_exchange Γ _ (translate_comm_odd c g),
    gradingProjection_exchange Γ F c.operator_odd]

theorem gradedExteriorRep_compact_equivariance (g : G) (a : A) :
    ((c.E.translateMap g (F).val-(F).val) * (gradedExteriorRep c κ a).val) ∈ (M).compactOperators := by
  have h := exchanged_defect c κ (gradingProjection_group_exchange c g) a
  change ((c.E.translate g F-F)*gradedExteriorRep c κ a).val ∈ (M).compactOperators
  rw [h]
  exact Submodule.add_mem _ ((M).adjointable_mul_mem_compact U (c.compact_equivariance g a))
      ((M).adjointable_mul_mem_compact P (c.compact_equivariance g (κ.grade a)))

def gradedExteriorCycle : GradedKasparovCycle κ κB where
  E := c.E
  countablyGenerated := c.countablyGenerated
  grading := totalGrading c κ κB j
  grading_square := totalGrading_square c κ κB j
  grading_right := totalGrading_right c κ κB j
  grading_inner := totalGrading_inner c κ κB j
  grading_equivariant := totalGrading_equivariant c κ κB j
  representation :=
    { toFun := fun a => (gradedExteriorRep c κ a).val
      map_zero' := congrArg Subtype.val (map_zero _)
      map_add' a b := congrArg Subtype.val (map_add (gradedExteriorRep c κ) a b)
      map_mul' a b := congrArg Subtype.val (map_mul (gradedExteriorRep c κ) a b)
      map_smul' r a := congrArg Subtype.val (map_smul (gradedExteriorRep c κ) r a) }
  representation_star a := by
    change (M).IsAdjoint (gradedExteriorRep c κ a).val (gradedExteriorRep c κ (star a)).val
    rw [map_star]
    exact (M).isAdjoint_star _
  representation_bound a := NonUnitalStarAlgHom.norm_apply_le (gradedExteriorRep c κ) a
  representation_grade := gradedExteriorRep_grade c κ κB j
  representation_equivariant := gradedExteriorRep_equivariant c κ
  operator := c.operator
  operator_odd := totalGrading_operator_odd c κ κB j
  compact_commutator := gradedExteriorRep_compact_commutator c κ
  compact_square := gradedExteriorRep_compact_square c κ
  compact_adjoint := gradedExteriorRep_compact_adjoint c κ
  compact_equivariance := gradedExteriorRep_compact_equivariance c κ
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect a := by
    have h : Continuous (fun g : G => (U).val*((c.E.translateMap g (F).val-(F).val)*c.representation a) +
        (P).val*((c.E.translateMap g (F).val-(F).val)*c.representation (κ.grade a))) :=
      (continuous_const.mul (c.continuous_equivariance_defect a)).add
        (continuous_const.mul (c.continuous_equivariance_defect (κ.grade a)))
    exact h.congr fun g => (congrArg Subtype.val (exchanged_defect c κ (gradingProjection_group_exchange c g) a)).symm

end Bost.Analytic
