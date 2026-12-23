module

public import Bost.Amenable.HigsonKasparovVacuum
public import Bost.Amenable.HigsonKasparovSplit

@[expose] public noncomputable section

open scoped ZeroAtInfty TensorProduct CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

theorem splitBottOp_axis_vacuum (u : Fock m) (t : ℝ) (v : RealVec m × RealVec m) :
    splitBottOp (m:=m) (n:=n) ((t,0,0),v) (u ⊗ₜ[ℂ] vacuum n) = t • (u ⊗ₜ[ℂ] vacuum n) := by
  rw [splitBottOp,secondTensor_apply]
  change (u ⊗ₜ[ℂ] bottOp (t,0,0) (vacuum n)) = _
  rw [bottOp_axis_vacuum,RCLike.real_smul_eq_coe_smul (K:=ℂ) t (vacuum n),TensorProduct.tmul_smul]
  exact (RCLike.real_smul_eq_coe_smul (K:=ℂ) t (u ⊗ₜ[ℂ] vacuum n)).symm

theorem transition_axis_vacuum (f : Stage m) (u : Fock m) (t : ℝ) (v : RealVec m × RealVec m) :
    transitionFunction (n:=n) f ((t,0,0),v) (u ⊗ₜ[ℂ] vacuum n) = (f (t,v) u) ⊗ₜ[ℂ] vacuum n := by
  let x : SplitStageSpace m n := ((t,0,0),v)
  let Q := positiveSpectralPart (bottRadius x.1) (splitBottOp x)
  have hQ (y : Fock m) : Q (y ⊗ₜ[ℂ] vacuum n) =
      ((1/2 : ℝ)*(1+|t|⁻¹*t)) • (y ⊗ₜ[ℂ] vacuum n) := by
    have he := positiveSpectralPart_apply_eigen (bottRadius x.1) t (splitBottOp x)
      (y ⊗ₜ[ℂ] vacuum n) (splitBottOp_axis_vacuum y t v)
    change Q (y ⊗ₜ[ℂ] vacuum n) = _ at he
    rwa [show bottRadius x.1 = |t| from bottRadius_axis t] at he
  change transitionFunction f x (u ⊗ₜ[ℂ] vacuum n) = _
  let ι := firstTensor (Fock m) (Fock n)
  have hr : bottRadius x.1 = |t| := bottRadius_axis t
  have he := splitSpectralEval_apply x (f (splitPositive x)) (f (splitNegative x))
  change _ = if bottRadius x.1 = 0 then ι (f (splitNegative x))
    else Q * ι (f (splitPositive x)) + (1-Q) * ι (f (splitNegative x)) at he
  rw [hr] at he
  have hp : splitPositive x = (|t|,v) := congrArg (fun s => (s,v)) hr
  have hn : splitNegative x = (-|t|,v) := congrArg (fun s => (-s,v)) hr
  rw [transitionFunction_apply,he,hp,hn]
  split_ifs with h
  · have ht : t = 0 := abs_eq_zero.mp h
    rw [h,neg_zero,ht]
    rfl
  · change (Q * firstTensor (Fock m) (Fock n) (f (|t|,v)) +
      (1-Q) * firstTensor (Fock m) (Fock n) (f (-|t|,v))) (u ⊗ₜ[ℂ] vacuum n) = _
    rw [add_apply,mul_apply_eq_comp,mul_apply_eq_comp,firstTensor_apply,firstTensor_apply,
      sub_apply,one_apply_eq_self,hQ,hQ]
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht] at h ⊢
      rw [inv_mul_cancel₀ h]
      norm_num
    · have hneg : t < 0 := lt_of_not_ge ht
      rw [abs_of_neg hneg,neg_neg]
      have hInv : (-t)⁻¹*t = -1 := by rw [inv_neg,neg_mul,inv_mul_cancel₀ (ne_of_lt hneg)]
      rw [hInv]
      norm_num

theorem norm_le_transition_axis (f : Stage m) (t : ℝ) (v : RealVec m × RealVec m) :
    ‖f (t,v)‖ ≤ ‖transitionFunction (n:=n) f ((t,0,0),v)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  have h := (transitionFunction (n:=n) f ((t,0,0),v)).le_opNorm (u ⊗ₜ[ℂ] vacuum n)
  simpa only [transition_axis_vacuum,TensorProduct.norm_tmul,norm_vacuum,mul_one] using h

theorem isometry_splitTransition (m n : ℕ) : Isometry (splitTransition m n) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le (splitTransition m n) f)
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  rintro ⟨t,v⟩
  exact (norm_le_transition_axis (n:=n) f t v).trans
    ((transitionFunction (n:=n) f).toBCF.norm_coe_le_norm ((t,0,0),v))

theorem norm_splitStageFunction (f : SplitStage m n) : ‖splitStageFunction f‖ = ‖f‖ := by
  have h (x : StageSpace (m+n)) : ‖splitStageFunction f x‖ = ‖f (splitStageCoordinates m n x)‖ :=
    StarAlgEquiv.norm_map (fockJoin m n).conjStarAlgEquiv _
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x =>
      (h x).trans_le (f.toBCF.norm_coe_le_norm _)
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg (splitStageFunction f))).mpr
    intro y
    obtain ⟨x,rfl⟩ := (splitStageCoordinates m n).surjective y
    exact (h x).symm.trans_le ((splitStageFunction f).toBCF.norm_coe_le_norm x)

theorem isometry_stageTransition (m n : ℕ) : Isometry (stageTransition m n) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  exact (norm_splitStageFunction (transitionFunction (n:=n) f)).trans
    ((isometry_splitTransition m n).norm_map_of_map_zero (map_zero (splitTransition m n)) f)

end Bost.Amenable.HigsonKasparov
