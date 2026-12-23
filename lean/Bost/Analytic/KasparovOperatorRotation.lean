module

public import Bost.Analytic.KasparovOperatorHomotopy
public import Bost.LocallyCompact.KasparovUnitization
public import Bost.LocallyCompact.KasparovContinuousOperatorPath
public import Bost.Analytic.KasparovPathPointwiseOrder
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Analytic.KasparovCycle

variable {G A B : Type*} [Group G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : KasparovCycle α β)

local notation "M" => c.E.hilbert
local notation "D" => HilbertModule.adjointable (M)
local notation "K" => HilbertModule.compactOperators (M)
local notation "F" => c.operator

def rotationCosine (t : I) : ℂ := ((Real.sqrt (1-t.val) : ℝ) : ℂ)
def rotationSine (t : I) : ℂ := ((Real.sqrt t.val : ℝ) : ℂ)

private theorem rotation_sum_squares (t : I) :
    rotationCosine t*rotationCosine t+rotationSine t*rotationSine t=1 := by
  unfold rotationCosine rotationSine
  norm_cast
  rw [Real.mul_self_sqrt (sub_nonneg.mpr t.2.2),Real.mul_self_sqrt t.2.1,sub_add_cancel]

def rotationOperator (S : D) (t : I) : D := rotationCosine t • F+rotationSine t • S

@[simp] theorem rotationOperator_zero (S : D) : c.rotationOperator S 0=F := by
  simp [rotationOperator,rotationCosine,rotationSine]

@[simp] theorem rotationOperator_one (S : D) : c.rotationOperator S 1=S := by
  simp [rotationOperator,rotationCosine,rotationSine]

theorem continuous_rotationOperator (S : D) : Continuous (c.rotationOperator S) := by
  have h₁ : Continuous rotationCosine :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))
  have h₂ : Continuous rotationSine :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_subtype_val)
  exact (h₁.smul continuous_const).add (h₂.smul continuous_const)


theorem admissibleRotationOperator (S : D)
    (hOdd : c.grading*S=-(S*c.grading)) (hSelf : IsSelfAdjoint S) (hSq : S*S=1)
    (hComm : ∀ a, S.val*c.representation a=c.representation a*S.val)
    (hEq : ∀ g, c.E.translateMap g S.val=S.val) (hAnti : F*S+S*F=0) (t : I) :
    c.admissibleOperator (c.rotationOperator S t) := by
  let u := rotationCosine t
  let v := rotationSine t
  let R : D := u • F+v • S
  have hTot : u*u+v*v=1 := rotation_sum_squares t
  have hAnti' : u • (v • (F*S))+v • (u • (S*F))=0 := by
    rw [smul_smul,smul_smul,mul_comm v u,← smul_add,hAnti,smul_zero]
  have hProduct : R*R=(u*u) • (F*F)+(v*v) • (1 : D) := calc
    _ = (u*u) • (F*F)+(v*v) • (S*S)+(u • (v • (F*S))+v • (u • (S*F))) := by
      simp only [R,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,mul_comm v u]
      abel
    _ = _ := by rw [hAnti',hSq,add_zero]
  have hSquare : R*R-1=(u*u) • (F*F-1) := by
    have hOne : (u*u) • (1 : D)+(v*v) • (1 : D)=1 := by rw [← add_smul,hTot,one_smul]
    calc
      _ = ((u*u) • (F*F)+(v*v) • (1 : D))-((u*u) • (1 : D)+(v*v) • (1 : D)) :=
        congrArg₂ (· - ·) hProduct hOne.symm
      _ = _ := by rw [smul_sub]; abel
  have hu : star u=u := by simp [u,rotationCosine,Complex.star_def]
  have hv : star v=v := by simp [v,rotationSine,Complex.star_def]
  refine ⟨?_,fun a => ?_,fun a => ?_,fun a => ?_,fun g a => ?_⟩
  · change c.grading*R=-(R*c.grading)
    dsimp only [R]
    rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,c.operator_odd,hOdd]
    simp only [smul_neg,neg_add]
  · let π := c.representation a
    have h : R.val*π-π*R.val=u • ((F).val*π-π*(F).val) := by
      change (u • (F).val+v • S.val)*π-π*(u • (F).val+v • S.val)=_
      simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub,hComm a,π]
      abel
    exact h.symm ▸ (K).smul_mem u (c.compact_commutator a)
  · have h : (R.val*R.val-1)*c.representation a=(u*u) • (((F).val*(F).val-1)*c.representation a) := by
      have he := congrArg (fun U : D => U.val) hSquare
      change R.val*R.val-1=(u*u) • ((F).val*(F).val-1) at he
      rw [he,smul_mul_assoc]
    exact h.symm ▸ (K).smul_mem (u*u) (c.compact_square a)
  · have hR : star R=u • star F+v • S := by
      dsimp only [R]
      rw [star_add,star_smul,star_smul,hu,hv,hSelf.star_eq]
    have h : (R.val-(star R).val)*c.representation a=u • (((F).val-(star (F)).val)*c.representation a) := by
      rw [hR]
      change (u • (F).val+v • S.val-(u • (star (F)).val+v • S.val))*c.representation a=_
      rw [add_sub_add_right_eq_sub,← smul_sub,smul_mul_assoc]
    exact h.symm ▸ (K).smul_mem u (c.compact_adjoint a)
  · have h : (c.E.translateMap g R.val-R.val)*c.representation a =
        u • ((c.E.translateMap g (F).val-(F).val)*c.representation a) := by
      change (c.E.translateMap g (u • (F).val+v • S.val)-(u • (F).val+v • S.val))*c.representation a=_
      rw [map_add,map_smul,map_smul,hEq,add_sub_add_right_eq_sub,← smul_sub,smul_mul_assoc]
    exact h.symm ▸ (K).smul_mem u (c.compact_equivariance g a)

def rotationPath (S : D)
    (hOdd : c.grading*S=-(S*c.grading)) (hSelf : IsSelfAdjoint S) (hSq : S*S=1)
    (hComm : ∀ a, S.val*c.representation a=c.representation a*S.val)
    (hEq : ∀ g, c.E.translateMap g S.val=S.val) (hAnti : F*S+S*F=0) :
    Path c.operatorPoint
      ⟨S,(c.rotationOperator_one S) ▸ c.admissibleRotationOperator S hOdd hSelf hSq hComm hEq hAnti 1⟩ where
  toContinuousMap :=
    ⟨fun t => ⟨c.rotationOperator S t,c.admissibleRotationOperator S hOdd hSelf hSq hComm hEq hAnti t⟩,
      (c.continuous_rotationOperator S).subtype_mk _⟩
  source' := Subtype.ext (c.rotationOperator_zero S)
  target' := Subtype.ext (c.rotationOperator_one S)

end Bost.Analytic.KasparovCycle

namespace Bost.Analytic.ContinuousKasparovCycle

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : ContinuousKasparovCycle α β)

local instance pathStarOrder : StarOrderedRing C(I,B) := pathCoefficientsPointwiseStarOrdered


theorem exists_rotationHomotopy_to_degenerate (S : c.E.hilbert.adjointable)
    (hOdd : c.grading*S=-(S*c.grading)) (hSelf : IsSelfAdjoint S) (hSq : S*S=1)
    (hComm : ∀ a, S.val*c.representation a=c.representation a*S.val)
    (hEq : ∀ g, c.E.translateMap g S.val=S.val) (hAnti : c.operator*S+S*c.operator=0) :
    ∃ d : ContinuousKasparovCycle α β,
      Nonempty (ContinuousKasparovHomotopy c d) ∧ d.toKasparovCycle.Degenerate := by
  let p := c.toKasparovCycle.rotationPath S hOdd hSelf hSq hComm hEq hAnti
  have hJoint (a : A) : Continuous fun q : G × I =>
      (c.E.translateMap q.1 (p q.2).val.val-(p q.2).val.val)*c.representation a := by
    let u (t : I) : ℂ := KasparovCycle.rotationCosine t
    let v (t : I) : ℂ := KasparovCycle.rotationSine t
    have hC : Continuous u :=
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))
    refine ((hC.comp continuous_snd).smul ((c.continuous_equivariance_defect a).comp continuous_fst)).congr ?_
    intro q
    change u q.2 • ((c.E.translateMap q.1 c.operator.val-c.operator.val)*c.representation a) =
      (c.E.translateMap q.1 (u q.2 • c.operator.val+v q.2 • S.val)-
        (u q.2 • c.operator.val+v q.2 • S.val))*c.representation a
    rw [map_add,map_smul,map_smul,hEq,add_sub_add_right_eq_sub,← smul_sub,smul_mul_assoc]
  let P := c.realizeContinuousOperatorPath p hJoint
  let d : ContinuousKasparovCycle α β :=
    { toKasparovCycle := c.toKasparovCycle.ofOperator (p 1)
      continuous_domain := c.continuous_domain
      continuous_codomain := c.continuous_codomain
      continuous_module := c.continuous_module
      continuous_equivariance_defect := fun a =>
        ((hJoint a).comp (continuous_id.prodMk continuous_const)).congr (fun _ => rfl) }
  have h₀ : KasparovFiberEvaluation P.toKasparovCycle 0 c.toKasparovCycle := by
    have h := c.toKasparovCycle.realizeOperatorEvaluation p 0
    rw [p.source,KasparovCycle.ofOperator_operatorPoint] at h
    exact h
  have h₁ : KasparovFiberEvaluation P.toKasparovCycle 1 d.toKasparovCycle :=
    c.toKasparovCycle.realizeOperatorEvaluation p 1
  have hOp : (p 1).val=S := congrArg Subtype.val p.target
  refine ⟨d,⟨⟨P,h₀,h₁⟩⟩,fun a => ?_,fun a => ?_,fun a => ?_,fun g a => ?_⟩
  · change (p 1).val.val*c.representation a=c.representation a*(p 1).val.val
    rw [hOp,hComm]
  · change (((p 1).val*(p 1).val).val-1)*c.representation a=0
    rw [hOp,hSq]
    simp
  · change ((p 1).val.val-(star (p 1).val).val)*c.representation a=0
    rw [hOp,hSelf.star_eq,sub_self,zero_mul]
  · change (c.E.translateMap g (p 1).val.val-(p 1).val.val)*c.representation a=0
    rw [hOp,hEq,sub_self,zero_mul]

end Bost.Analytic.ContinuousKasparovCycle
