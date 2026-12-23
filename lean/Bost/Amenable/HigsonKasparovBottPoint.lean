module

public import Bost.Amenable.HigsonKasparovAffineCenterTransition
public import Bost.Amenable.HigsonKasparovTripleTransition

@[expose] public noncomputable section

open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

theorem realVec_zero (v : RealVec 0) : v=0 := by ext i; exact Fin.elim0 i

theorem vec_zero (v : Vec 0) : v=0 := by ext i; exact Fin.elim0 i

theorem spinParity_dim_zero : spinParity 0 = 1 := by
  have hp : par 0 = 1 := by
    apply endo_ext
    intro S
    have hs : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i => Fin.elim0 i)
    subst S
    rw [par_eK,Finset.card_empty,pow_zero,one_smul]
    rfl
  apply ContinuousLinearMap.ext
  intro x
  change par 0 x = x
  rw [hp]
  rfl

theorem clOp_zero (m : ℕ) : clOp (0 : Vec m) = 0 := (clOpRealLinear m).map_zero

theorem bottOp_dim_zero (x : StageSpace 0) : bottOp x = (x.1:ℂ) • (1:SpinOps 0) := by
  rw [bottOp,spinParity_dim_zero,vec_zero (complexPosition x.2.1 x.2.2)]
  rw [clOp_zero 0,add_zero]

theorem bottRadius_dim_zero (x : StageSpace 0) : bottRadius x = |x.1| := by
  change Real.sqrt (x.1^2+‖x.2.1‖^2+‖x.2.2‖^2) = _
  rw [realVec_zero x.2.1,realVec_zero x.2.2,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,add_zero,
    Real.sqrt_sq_eq_abs]

theorem bottFunction_dim_zero (f : C₀(ℝ,ℂ)) (x : StageSpace 0) :
    bottFunction f x = algebraMap ℂ (SpinOps 0) (f x.1) := by
  rw [bottFunction_apply,bottSpectralEval_apply,bottRadius_dim_zero,bottOp_dim_zero]
  split_ifs with h
  · have he := abs_eq_zero.mp h
    rw [h,neg_zero,he]
  · by_cases hpos : 0 ≤ x.1
    · rw [abs_of_nonneg hpos] at h ⊢
      have he : positiveSpectralPart x.1 ((x.1:ℂ) • (1:SpinOps 0)) = 1 := by
        have hs : (x.1:ℂ) • (1:SpinOps 0) = x.1 • (1:SpinOps 0) :=
          (RCLike.real_smul_eq_coe_smul (K:=ℂ) x.1 (1:SpinOps 0)).symm
        rw [hs,positiveSpectralPart,smul_smul,inv_mul_cancel₀ h,
          one_smul,← two_smul ℝ (1 : SpinOps 0),smul_smul]
        have hc : (1/2:ℝ)*(2:ℝ)=1 := by norm_num
        rw [hc,one_smul]
      rw [he,one_mul,sub_self,zero_mul,add_zero]
    · have hneg : x.1 < 0 := lt_of_not_ge hpos
      rw [abs_of_neg hneg] at h
      rw [abs_of_neg hneg,neg_neg]
      have he : positiveSpectralPart (-x.1) ((x.1:ℂ) • (1:SpinOps 0)) = 0 := by
        have hs : (x.1:ℂ) • (1:SpinOps 0) = x.1 • (1:SpinOps 0) :=
          (RCLike.real_smul_eq_coe_smul (K:=ℂ) x.1 (1:SpinOps 0)).symm
        rw [hs,positiveSpectralPart,smul_smul]
        have hc : (-x.1)⁻¹*x.1 = -1 := by
          rw [inv_neg,neg_mul,inv_mul_cancel₀ (ne_of_lt hneg)]
        rw [hc]
        change (1/2:ℝ) • (1+(-1:ℝ) • (1:SpinOps 0)) = 0
        have hs' : (-1:ℝ) • (1:SpinOps 0) = -(1:SpinOps 0) := by
          apply ContinuousLinearMap.ext
          intro v
          change (-1:ℝ) • v = -v
          exact neg_one_smul ℝ v
        rw [hs',add_neg_cancel,smul_zero]
      rw [he,zero_mul,sub_zero,one_mul,zero_add]

theorem stageTransition_bottFunction_point (m n : ℕ) (hm : m=0) (f : C₀(ℝ,ℂ)) :
    stageTransition m n (bottFunction f) = bottFunction (m:=m+n) f := by
  subst m
  apply ZeroAtInftyContinuousMap.ext
  intro x
  let y := splitStageCoordinates 0 n x
  rw [stageTransition_as_blend,bottFunction_dim_zero,bottFunction_dim_zero]
  have hrad : bottRadius y.1 = bottRadius x := by
    apply (sq_eq_sq₀ (bottRadius_nonneg _) (bottRadius_nonneg _)).mp
    rw [bottRadius_sq,bottRadius_sq]
    have h₁ := norm_sq_realSplit (m:=0) (n:=n) x.2.1
    have h₂ := norm_sq_realSplit (m:=0) (n:=n) x.2.2
    simp only [realVec_zero (realSplit x.2.1).1,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at h₁
    simp only [realVec_zero (realSplit x.2.2).1,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at h₂
    change x.1^2+‖(realSplit x.2.1).2‖^2+‖(realSplit x.2.2).2‖^2 = _
    rw [← h₁,← h₂]
  have hB : secondSpinEmbed 0 n (bottOp y.1) = bottOp x := by
    have h := splitSpinHom_bottOp (m:=0) (n:=n) x
    simp only [realVec_zero (realSplit x.2.1).1,realVec_zero (realSplit x.2.2).1,
      vec_zero (complexPosition (0:RealVec 0) 0),clOp_zero 0,map_zero,zero_add,
      spinParity_dim_zero,map_one,one_mul] at h
    exact h
  change spectralBlend (bottRadius y.1) (secondSpinEmbed 0 n (bottOp y.1))
    (firstSpinEmbed 0 n (algebraMap ℂ (SpinOps 0) (f (bottRadius y.1))))
    (firstSpinEmbed 0 n (algebraMap ℂ (SpinOps 0) (f (-bottRadius y.1)))) =
      bottFunction f x
  have hs (c : ℂ) : firstSpinEmbed 0 n (algebraMap ℂ (SpinOps 0) c) = algebraMap ℂ (SpinOps (0+n)) c :=
    (firstSpinEmbed 0 n).commutes c
  rw [hrad,hB,hs,hs,bottFunction_apply]
  symm
  exact spectralPair_eq_blend (StarAlgHom.ofId ℂ (SpinOps (0+n))) (bottRadius x) (bottOp x)
    (isSelfAdjoint_bottOp x) (bottOp_sq x) (bottScalarCommute x) _ _ (fun h => by rw [h,neg_zero])

end Bost.Amenable.HigsonKasparov
