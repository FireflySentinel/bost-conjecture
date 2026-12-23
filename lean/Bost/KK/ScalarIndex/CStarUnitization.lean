module

public import Bost.KK.ScalarIndex.MatrixRepresentation
public import Bost.KK.RealCStar.IdempotentOrthogonal
public import Mathlib.Analysis.CStarAlgebra.Unitization

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar

variable {𝕜 : Type} [RCLike 𝕜] (B : Type*) [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := B)
local notation "D" => HilbertModule.adjointable M

local instance unitizationAdjointableStarRing : StarRing D :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable M

local instance unitizationAdjointableStarModule : StarModule 𝕜 D :=
  HilbertModule.instStarModuleSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable_bost M

omit [Fact (IsCStar 𝕜 B)] in
theorem unitizedAdj_joint_injective (x y : Unitization 𝕜 B) (hf : x.fst=y.fst)
    (hT : unitizedAdj B x=unitizedAdj B y) : x=y := by
  apply Unitization.splitMul_injective 𝕜 B
  rw [Unitization.splitMul_apply,Unitization.splitMul_apply]
  refine Prod.ext ?_ ?_
  · exact hf
  ext z
  have h := congrArg (fun T : D => T.val z) hT
  change (unitizedAdj B x).val z = (unitizedAdj B y).val z at h
  rw [unitizedAdj_apply,unitizedAdj_apply] at h
  exact h

omit [Fact (IsCStar 𝕜 B)] in
theorem unitizedAdj_inverse (x : Unitization 𝕜 B) (hx : x.fst≠0)
    (h : IsUnit (unitizedAdj B x)) : IsUnit x := by
  let S : D := ↑h.unit⁻¹
  let y : Unitization 𝕜 B := ⟨x.fst⁻¹,-(x.fst⁻¹ • S.val x.snd)⟩
  have hSR : S*unitizedAdj B x=1 := h.val_inv_mul
  have hRS : unitizedAdj B x*S=1 := h.mul_val_inv
  have hy : unitizedAdj B y=S := by
    apply Subtype.ext
    ext z
    have he := congrArg (fun T : D => T.val z) hSR
    change S.val ((unitizedAdj B x).val z)=z at he
    rw [unitizedAdj_apply,map_add,map_smul] at he
    have hr := (HilbertModule.isAdjoint_star M S).rightLinear x.snd z
    change S.val (x.snd*z)=S.val x.snd*z at hr
    rw [hr] at he
    have he' := congrArg (fun a : B => x.fst⁻¹ • a) he
    rw [smul_add,smul_smul,inv_mul_cancel₀ hx,one_smul] at he'
    rw [unitizedAdj_apply]
    change x.fst⁻¹ • z + (-(x.fst⁻¹ • S.val x.snd))*z=S.val z
    rw [neg_mul,smul_mul_assoc,← sub_eq_add_neg]
    exact (eq_sub_of_add_eq he').symm
  refine ⟨⟨x,y,?_,?_⟩,rfl⟩
  · apply unitizedAdj_joint_injective B
    · change x.fst*x.fst⁻¹=1
      exact mul_inv_cancel₀ hx
    · rw [map_mul,hy,hRS,map_one]
  · apply unitizedAdj_joint_injective B
    · change x.fst⁻¹*x.fst=1
      exact inv_mul_cancel₀ hx
    · rw [map_mul,hy,hSR,map_one]

theorem unitization_isCStar : IsCStar 𝕜 (Unitization 𝕜 B) := by
  apply isCStar_iff_quasi.mpr
  intro a
  let x := 1 + star a*a
  have hx : x.fst≠0 := by
    change (1 : 𝕜)+star a.fst*a.fst≠0
    rw [RCLike.star_def,RCLike.conj_mul]
    have h : (0 : ℝ)<1+‖a.fst‖^2 := by positivity
    have he : ((1+‖a.fst‖^2 : ℝ) : 𝕜)≠0 :=
      RCLike.ofReal_ne_zero.mpr h.ne'
    simpa only [RCLike.ofReal_add,RCLike.ofReal_one,RCLike.ofReal_pow] using he
  have hT : IsUnit (unitizedAdj B x) := by
    change IsUnit (unitizedAdj B (1+star a*a))
    rw [map_add,map_one,map_mul,map_star]
    exact isUnit_one_add_star_mul_self_of_isCStar (adjointable_isCStar M) _
  have hu := unitizedAdj_inverse B x hx hT
  let y : Unitization 𝕜 B := ↑hu.unit⁻¹
  have hl : (1+star a*a)*y=1 := hu.mul_val_inv
  have hr : y*(1+star a*a)=1 := hu.val_inv_mul
  refine ⟨y-1,?_,?_⟩
  · rw [mul_sub,mul_one]
    rw [add_mul,one_mul] at hl
    rw [show y-1+star a*a+(star a*a*y-star a*a)=y+star a*a*y-1 by abel,hl,sub_self]
  · rw [sub_mul,one_mul]
    rw [mul_add,mul_one] at hr
    rw [show star a*a+(y-1)+(y*(star a*a)-star a*a)=y+y*(star a*a)-1 by abel,hr,sub_self]

end Bost.KK.ScalarIndex
