module

public import Bost.KK.External.TensorAction
public import Bost.KK.External.TensorCompact
public import Bost.KK.External.TensorDense
public import Bost.Analytic.HilbertModuleSeparable

@[expose] public section

noncomputable section
open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.TensorModel

universe u v

section Ring

variable {R S : Type*} [Ring R] [Ring S] (g : R →+* S)

theorem ampRing_comm (x y : R) (z : S) (h : z * g x = g x * z) :
    g x * (g y*z) - (g y*z)*g x = g (x*y-y*x)*z := by
  rw [mul_assoc (g y) z (g x),h,← mul_assoc (g y) (g x) z,← mul_assoc (g x) (g y) z,
    ← sub_mul,← map_mul,← map_mul,← map_sub]

theorem ampRing_square (x y : R) (z : S) :
    (g x*g x-1)*(g y*z) = g ((x*x-1)*y)*z := by
  rw [map_mul,map_sub,map_mul,map_one,mul_assoc]

theorem ampRing_defect (x y a : R) (z : S) :
    (g x-g y)*(g a*z) = g ((x-y)*a)*z := by
  rw [map_mul,map_sub,mul_assoc]

end Ring

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N L₀ : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L₀]
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar]
  (c : ContinuousKasparovCycle.{v,0,u,u,u} α β)
  {e : ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : OperatorEmbedding e)
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : EquivariantEmbedding e δ)


local instance exteriorCycleOrder1 : PartialOrder (MinimalTensor B N) := CStarAlgebra.spectralOrder _
local instance exteriorCycleStarOrder1 : StarOrderedRing (MinimalTensor B N) := CStarAlgebra.spectralOrderedRing _

local notation "M" => c.E.hilbert
local notation "W" => hilb e
local notation "T" => amp o
local notation "L" => lmul e
local notation "P" => equivariantModule ν equiv

abbrev exteriorRep : MinimalTensor A N →ₙₐ[ℂ] ((W).V →L[ℂ] (W).V) :=
  representation o c.toKasparovCycle.adjointableRepresentation

def exteriorRepCLM : MinimalTensor A N →L[ℂ] ((W).V →L[ℂ] (W).V) :=
  (exteriorRep c o : MinimalTensor A N →ₗ[ℂ] ((W).V →L[ℂ] (W).V)).mkContinuous 1 fun a => by
    change ‖repOp o c.toKasparovCycle.adjointableRepresentation a‖ ≤ 1 * ‖a‖
    rw [one_mul]
    exact norm_repOp o c.toKasparovCycle.adjointableRepresentation a

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
@[simp] theorem exteriorRep_elementary (a : A) (n : N) :
    (exteriorRep c o) (minimalElementary a n) = (T (c.toKasparovCycle.adjointableRepresentation a) * L n).val :=
  representation_elementary o c.toKasparovCycle.adjointableRepresentation a n

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
@[simp] theorem exteriorRepCLM_apply (a : MinimalTensor A N) : (exteriorRepCLM c o) a = (exteriorRep c o) a := rfl

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_star (a : MinimalTensor A N) :
    (W).IsAdjoint ((exteriorRep c o) a) ((exteriorRep c o) (star a)) :=
  repOp_adjoint o c.toKasparovCycle.adjointableRepresentation a

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_bound (a : MinimalTensor A N) : ‖(exteriorRep c o) a‖ ≤ ‖a‖ :=
  norm_repOp o c.toKasparovCycle.adjointableRepresentation a

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_tmul (a : A) (d n : N) (v : (M).V) :
    (exteriorRep c o) (minimalElementary a d) (tmul e v n) =
      tmul e (c.representation a v) (d*n) := by
  let S := T (c.toKasparovCycle.adjointableRepresentation a)
  have h₁ : (exteriorRep c o) (minimalElementary a d) (tmul e v n)=S.val ((L d).val (tmul e v n)) :=
    DFunLike.congr_fun (exteriorRep_elementary c o a d) (tmul e v n)
  have h₂ : S.val ((L d).val (tmul e v n))=S.val (tmul e v (d*n)) :=
    congrArg S.val (lmul_tmul e d v n)
  have h₃ : S.val (tmul e v (d*n))=tmul e (c.representation a v) (d*n) :=
    amp_tmul o (c.toKasparovCycle.adjointableRepresentation a) v (d*n)
  exact h₁.trans (h₂.trans h₃)

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [ν.StronglyContinuous] in
theorem exterior_translateMap_amp (g : G) (S : (M).adjointable) :
    (P).translateMap g (T S).val = (T (c.E.translate g S)).val :=
  ext_tmul e fun v n => by
    change act ν equiv g (ampOp o S (act ν equiv g⁻¹ (tmul e v n))) = ampOp o (c.E.translate g S) (tmul e v n)
    rw [act_tmul,ampOp_tmul,act_tmul,ampOp_tmul,
      EquivariantHilbertModule.translate_val,EquivariantHilbertModule.translateMap_apply,
      ← ν.mul_apply,mul_inv_cancel,ν.one_apply]

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_even (a : MinimalTensor A N) :
    (T c.grading).val * (exteriorRep c o) a = (exteriorRep c o) a * (T c.grading).val := by
  let F := ((ContinuousLinearMap.mul ℂ _ (T c.grading).val) -
    (ContinuousLinearMap.mul ℂ _).flip (T c.grading).val).comp ((exteriorRepCLM c o))
  have hbot : IsClosed ((⊥ : Submodule ℂ ((W).V →L[ℂ] (W).V)) : Set ((W).V →L[ℂ] (W).V)) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({0} : Set ((W).V →L[ℂ] (W).V)))
  have he (b : A) (n : N) : F (minimalElementary b n) ∈ (⊥ : Submodule ℂ ((W).V →L[ℂ] (W).V)) := by
    change (T c.grading).val * (exteriorRep c o) (minimalElementary b n) -
      (exteriorRep c o) (minimalElementary b n) * (T c.grading).val = 0
    have hRep := exteriorRep_elementary c o b n
    have heq := congrArg (fun S : (W).V →L[ℂ] (W).V => (T c.grading).val*S-S*(T c.grading).val) hRep
    have hc : c.grading * c.toKasparovCycle.adjointableRepresentation b = c.toKasparovCycle.adjointableRepresentation b * c.grading :=
      Subtype.ext (c.representation_even b)
    have hcomm : L n * T c.grading = T c.grading * L n :=
      Subtype.ext (amp_lmul_comm o c.grading n).symm
    have h := ampRing_comm (T).toRingHom c.grading (c.toKasparovCycle.adjointableRepresentation b) (L n) hcomm
    have h0 : c.grading * c.toKasparovCycle.adjointableRepresentation b - c.toKasparovCycle.adjointableRepresentation b * c.grading = 0 := sub_eq_zero.mpr hc
    have hz : T 0 * L n = 0 := (congrArg (fun x : (W).adjointable => x * L n) (map_zero T)).trans (zero_mul _)
    exact heq.trans (congrArg Subtype.val (h.trans
      ((congrArg (fun x : (M).adjointable => T x * L n) h0).trans hz)))
  exact sub_eq_zero.mp (ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ hbot he a)

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_compactComm (a : MinimalTensor A N) :
    (T c.operator).val * (exteriorRep c o) a - (exteriorRep c o) a * (T c.operator).val ∈ (W).compactOperators := by
  let F := ((ContinuousLinearMap.mul ℂ _ (T c.operator).val) -
    (ContinuousLinearMap.mul ℂ _).flip (T c.operator).val).comp ((exteriorRepCLM c o))
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ (W).isClosed_compactOperators _ a
  intro b n
  change (T c.operator).val * (exteriorRep c o) (minimalElementary b n) -
    (exteriorRep c o) (minimalElementary b n) * (T c.operator).val ∈ _
  have hr := congrArg (fun S : (W).V →L[ℂ] (W).V => (T c.operator).val*S-S*(T c.operator).val)
    (exteriorRep_elementary c o b n)
  have hcomm : L n * T c.operator = T c.operator * L n :=
    Subtype.ext (amp_lmul_comm o c.operator n).symm
  let R := c.toKasparovCycle.adjointableRepresentation b
  let S : (M).adjointable := c.operator*R-R*c.operator
  have h := congrArg (fun U : (W).adjointable => U.val) (ampRing_comm (T).toRingHom c.operator R (L n) hcomm)
  have hk : (T S*L n).val ∈ (W).compactOperators := amp_mul_lmul_mem_compact o (c.compact_commutator b) n
  exact (hr.trans h).symm ▸ hk

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_compactSquare (a : MinimalTensor A N) :
    ((T c.operator).val * (T c.operator).val - 1) * (exteriorRep c o) a ∈ (W).compactOperators := by
  let F := (ContinuousLinearMap.mul ℂ _ ((T c.operator).val * (T c.operator).val - 1)).comp
    ((exteriorRepCLM c o))
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ (W).isClosed_compactOperators _ a
  intro b n
  change ((T c.operator).val * (T c.operator).val - 1) * (exteriorRep c o) (minimalElementary b n) ∈ _
  have hr := congrArg (fun S : (W).V →L[ℂ] (W).V => ((T c.operator).val*(T c.operator).val-1)*S)
    (exteriorRep_elementary c o b n)
  let R := c.toKasparovCycle.adjointableRepresentation b
  let S : (M).adjointable := (c.operator*c.operator-1)*R
  have h := congrArg (fun U : (W).adjointable => U.val) (ampRing_square (T).toRingHom c.operator R (L n))
  have hk : (T S*L n).val ∈ (W).compactOperators := amp_mul_lmul_mem_compact o (c.compact_square b) n
  exact (hr.trans h).symm ▸ hk

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorRep_compactAdjoint (a : MinimalTensor A N) :
    ((T c.operator).val - (star (T c.operator)).val) * (exteriorRep c o) a ∈ (W).compactOperators := by
  let F := (ContinuousLinearMap.mul ℂ _ ((T c.operator).val - (star (T c.operator)).val)).comp
    ((exteriorRepCLM c o))
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ (W).isClosed_compactOperators _ a
  intro b n
  change ((T c.operator).val - (star (T c.operator)).val) * (exteriorRep c o) (minimalElementary b n) ∈ _
  have hr := congrArg (fun S : (W).V →L[ℂ] (W).V => ((T c.operator).val-(star (T c.operator)).val)*S)
    (exteriorRep_elementary c o b n)
  let R := c.toKasparovCycle.adjointableRepresentation b
  let S : (M).adjointable := (c.operator-star c.operator)*R
  have h := ampRing_defect (T).toRingHom c.operator (star c.operator) R (L n)
  have hs : T (star c.operator) = star (T c.operator) := map_star T c.operator
  have ht := congrArg (fun x : (W).adjointable => (T c.operator - x) * (T R * L n)) hs
  have hk : (T S*L n).val ∈ (W).compactOperators := amp_mul_lmul_mem_compact o (c.compact_adjoint b) n
  exact (hr.trans (congrArg (fun U : (W).adjointable => U.val) (ht.symm.trans h))).symm ▸ hk

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [ν.StronglyContinuous] in
theorem exteriorRep_compactEquivariance (g : G) (a : MinimalTensor A N) :
    ((P).translateMap g (T c.operator).val - (T c.operator).val) * (exteriorRep c o) a ∈ (W).compactOperators := by
  let F := (ContinuousLinearMap.mul ℂ _ ((P).translateMap g (T c.operator).val - (T c.operator).val)).comp
    ((exteriorRepCLM c o))
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ (W).isClosed_compactOperators _ a
  intro b n
  change ((P).translateMap g (T c.operator).val - (T c.operator).val) * (exteriorRep c o) (minimalElementary b n) ∈ _
  have hr := congrArg₂ (fun S U : (W).V →L[ℂ] (W).V => (S-(T c.operator).val)*U)
    (exterior_translateMap_amp c o ν equiv g c.operator) (exteriorRep_elementary c o b n)
  let R := c.toKasparovCycle.adjointableRepresentation b
  let S : (M).adjointable := (c.E.translate g c.operator-c.operator)*R
  have h := congrArg (fun U : (W).adjointable => U.val)
    (ampRing_defect (T).toRingHom (c.E.translate g c.operator) c.operator R (L n))
  have hk : (T S*L n).val ∈ (W).compactOperators := amp_mul_lmul_mem_compact o (c.compact_equivariance g b) n
  exact (hr.trans h).symm ▸ hk

omit [SeparableSpace B] [SeparableSpace N] [ν.StronglyContinuous] in
theorem exteriorRep_equivariant (g : G) (a : MinimalTensor A N) :
    (P).translateMap g ((exteriorRep c o) a) = (exteriorRep c o) (minimalAction α ν g a) := by
  let F := ((P).translateMap g).comp ((exteriorRepCLM c o)) -
    ((exteriorRepCLM c o)).comp ((minimalAction α ν).toContinuousLinearMap g)
  have hbot : IsClosed ((⊥ : Submodule ℂ ((W).V →L[ℂ] (W).V)) : Set ((W).V →L[ℂ] (W).V)) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({0} : Set ((W).V →L[ℂ] (W).V)))
  have he (b : A) (n : N) : F (minimalElementary b n) ∈ (⊥ : Submodule ℂ ((W).V →L[ℂ] (W).V)) := by
    change (P).translateMap g ((exteriorRep c o) (minimalElementary b n)) -
      (exteriorRep c o) (minimalAction α ν g (minimalElementary b n)) = 0
    apply sub_eq_zero.mpr
    rw [minimalAction_elementary]
    apply ext_tmul e
    intro v m
    change act ν equiv g ((exteriorRep c o) (minimalElementary b n)
      (act ν equiv g⁻¹ (tmul e v m))) = _
    rw [act_tmul, exteriorRep_tmul, act_tmul, exteriorRep_tmul, map_mul,
      ← ν.mul_apply, mul_inv_cancel, ν.one_apply]
    have h := DFunLike.congr_fun (c.representation_equivariant g b) v
    rw [EquivariantHilbertModule.translateMap_apply] at h
    rw [h]
  exact sub_eq_zero.mp (ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ hbot he a)

def exteriorDefect (g : G) : MinimalTensor A N →L[ℂ] ((W).V →L[ℂ] (W).V) :=
  (ContinuousLinearMap.mul ℂ _ ((P).translateMap g (T c.operator).val - (T c.operator).val)).comp
    ((exteriorRepCLM c o))

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] in
omit [ν.StronglyContinuous] in
theorem norm_exteriorDefect (g : G) : ‖(exteriorDefect c o ν equiv) g‖ ≤ 2 * ‖(T c.operator).val‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  change ‖((P).translateMap g (T c.operator).val - (T c.operator).val) * (exteriorRep c o) a‖ ≤ _
  have hT : ‖(P).translateMap g (T c.operator).val - (T c.operator).val‖ ≤ 2 * ‖(T c.operator).val‖ := by
    calc _ ≤ ‖(P).translateMap g (T c.operator).val‖ + ‖(T c.operator).val‖ := norm_sub_le _ _
         _ ≤ ‖(T c.operator).val‖ + ‖(T c.operator).val‖ :=
           by gcongr; exact (P).norm_translateMap_apply_le g (T c.operator).val
         _ = _ := (two_mul _).symm
  exact (norm_mul_le _ _).trans (mul_le_mul hT ((exteriorRep_bound c o) a) (norm_nonneg _) (by positivity))

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [ν.StronglyContinuous] in
theorem continuous_exteriorDefect_elementary (a : A) (n : N) :
    Continuous fun g : G => (exteriorDefect c o ν equiv) g (minimalElementary a n) := by
  have hc : Continuous fun g : G => ((c.E.translate g c.operator - c.operator) * c.toKasparovCycle.adjointableRepresentation a : (M).adjointable) :=
    continuous_induced_rng.2 (c.continuous_equivariance_defect a)
  have he := (((ampCLM o).continuous.comp hc).mul (continuous_const (y := (L n).val)))
  refine he.congr fun g => ?_
  change (T ((c.E.translate g c.operator - c.operator) * c.toKasparovCycle.adjointableRepresentation a)).val * (L n).val =
    ((P).translateMap g (T c.operator).val - (T c.operator).val) * (exteriorRep c o) (minimalElementary a n)
  have hm := exterior_translateMap_amp c o ν equiv g c.operator
  have hR := exteriorRep_elementary c o a n
  have hC := congrArg₂ (fun x y : (W).V →L[ℂ] (W).V => (x - (T c.operator).val) * y) hm hR
  exact (congrArg Subtype.val (ampRing_defect (T).toRingHom (c.E.translate g c.operator) c.operator
    (c.toKasparovCycle.adjointableRepresentation a) (L n)).symm).trans hC.symm

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [ν.StronglyContinuous] in
theorem continuous_exteriorDefect (a : MinimalTensor A N) :
    Continuous fun g : G => (exteriorDefect c o ν equiv) g a := by
  have hc : ∀ x ∈ Set.range (fun p : A × N => minimalElementary p.1 p.2),
      Continuous fun g : G => (exteriorDefect c o ν equiv) g x := by
    rintro _ ⟨⟨b,n⟩,rfl⟩
    exact (continuous_exteriorDefect_elementary c o ν equiv) b n
  exact ContinuousKasparovCycle.continuous_of_dense_bounded_span ((exteriorDefect c o ν equiv)) _ (by positivity)
    ((norm_exteriorDefect c o ν equiv)) dense_minimalElementary hc a

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorGrading_star : star (T c.grading)=T c.grading :=
  (map_star (T) c.grading).symm.trans (congrArg (T) c.grading_star)

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorGrading_square : T c.grading*T c.grading=1 :=
  (map_mul (T) c.grading c.grading).symm.trans
    ((congrArg (T) c.grading_square).trans (map_one (T)))

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorOperator_odd : T c.grading*T c.operator= -(T c.operator*T c.grading) :=
  (map_mul (T) c.grading c.operator).symm.trans
    ((congrArg (T) c.operator_odd).trans ((map_neg (T) (c.operator*c.grading)).trans
      (congrArg Neg.neg (map_mul (T) c.operator c.grading))))

def exterior : ContinuousKasparovCycle.{v,0,u+1,u+1,u+1} (minimalAction α ν) (minimalAction β ν) := by
  letI : α.StronglyContinuous := c.continuous_domain
  letI : β.StronglyContinuous := c.continuous_codomain
  letI : c.E.StronglyContinuous := c.continuous_module
  refine
    { E := P
      countablyGenerated := by
        have := c.E.hilbert.separableSpace_of_countablyGenerated c.countablyGenerated
        have : SeparableSpace (W).V := separable_vectors e
        exact (W).countablyGenerated_of_separableSpace
      grading := T c.grading
      grading_star := exteriorGrading_star c o
      grading_square := exteriorGrading_square c o
      grading_equivariant := ?_
      representation := (exteriorRep c o)
      representation_star := (exteriorRep_star c o)
      representation_bound := (exteriorRep_bound c o)
      representation_even := (exteriorRep_even c o)
      representation_equivariant := exteriorRep_equivariant c o ν equiv
      operator := T c.operator
      operator_odd := exteriorOperator_odd c o
      compact_commutator := (exteriorRep_compactComm c o)
      compact_square := (exteriorRep_compactSquare c o)
      compact_adjoint := (exteriorRep_compactAdjoint c o)
      compact_equivariance := exteriorRep_compactEquivariance c o ν equiv
      continuous_domain := continuous_minimalAction α ν
      continuous_codomain := continuous_minimalAction β ν
      continuous_module := inferInstance
      continuous_equivariance_defect := (continuous_exteriorDefect c o ν equiv) }
  intro g
  apply Subtype.ext
  change (P).translateMap g (T c.grading).val = (T c.grading).val
  exact (exterior_translateMap_amp c o ν equiv g c.grading).trans
    (congrArg (fun z : (M).adjointable => (T z).val) (c.grading_equivariant g))

end Bost.KK.External.TensorModel
