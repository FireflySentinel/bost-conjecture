module

public import Bost.Amenable.HigsonKasparovStageTransfer
public import Bost.Amenable.HigsonKasparovSchrodingerSumFock

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open TensorHilbert FockSpace

section Block

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def blockIsometry (ec : WithLp 2 (E × F) ≃ₗᵢ[ℝ] G) (b : G) : TensorFock E F ≃ₗᵢ[ℂ] Fock G :=
  split.symm.trans ((secondQuantizationEquiv ec).trans (translation b))

theorem split_symm_parity (z : TensorFock E F) :
    split.symm (tensorOp (parity E) (parity F) z)=parity (WithLp 2 (E × F)) (split.symm z) := by
  refine split.injective ?_
  rw [split.apply_symm_apply,split_parity,split.apply_symm_apply]

theorem parity_split_symm_pure (a : Fock E) (b : Fock F) :
    parity (WithLp 2 (E × F)) (split.symm (TensorHilbert.pure a b))=
      split.symm (TensorHilbert.pure (parity E a) (parity F b)) := by
  rw [← split_symm_parity,tensorOp_pure]

theorem parity_blockIsometry (ec : WithLp 2 (E × F) ≃ₗᵢ[ℝ] G) (b : G) (a : Fock E) (d : Fock F) :
    parity G (blockIsometry ec b (TensorHilbert.pure a d))=
      blockIsometry ec b (TensorHilbert.pure (parity E a) (parity F d)) := by
  change parity G (translation b (secondQuantizationEquiv ec
      (split.symm (TensorHilbert.pure a d))))=
    translation b (secondQuantizationEquiv ec
      (split.symm (TensorHilbert.pure (parity E a) (parity F d))))
  rw [← translation_parity,← parity_secondQuantization,parity_split_symm_pure]

theorem parity_pow_blockIsometry (ec : WithLp 2 (E × F) ≃ₗᵢ[ℝ] G) (b : G) (n : ℕ) (a : Fock E)
    (d : Fock F) :
    (parity G^n) (blockIsometry ec b (TensorHilbert.pure a d))=
      blockIsometry ec b (TensorHilbert.pure ((parity E^n) a) ((parity F^n) d)) := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
      parity_blockIsometry,ih]

theorem parity_pow_eigen (a : Fock E) (m n : ℕ) (ha : parity E a=(-1:ℂ)^m • a) :
    (parity E^n) a=(-1:ℂ)^(m*n) • a := by
  induction n with
  | zero => rw [pow_zero,mul_zero,pow_zero,one_smul,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,ha,map_smul,ih,smul_smul,← pow_add,Nat.mul_succ,Nat.add_comm]

theorem twist_pure_eigen (a : Fock E) (n : ℕ) (ha : parity E a=(-1:ℂ)^n • a) (w : Fock F) :
    twist E F (TensorHilbert.pure a w)=TensorHilbert.pure a ((parity F^n) w) := by
  have h₂ : parity F^2=1 := by rw [pow_two,parity_square]
  change twistOp E F (TensorHilbert.pure a w)=_
  rw [twistOp_pure,ha]
  obtain ⟨k,rfl⟩ | ⟨k,rfl⟩ := Nat.even_or_odd n
  · have hs : ((-1:ℂ))^(k+k)=1 := Even.neg_one_pow ⟨k,rfl⟩
    have h₁ : (1/2 : ℂ) • (a+a)=a := by
      rw [← two_smul ℂ a,smul_smul,show (1/2 : ℂ)*2=1 by norm_num,one_smul]
    rw [hs,one_smul,h₁,sub_self,smul_zero,pure_zero_left,add_zero,← two_mul,pow_mul,h₂,one_pow,
      one_apply_eq_self]
  · have hs : ((-1:ℂ))^(2*k+1)=-1 := Odd.neg_one_pow ⟨k,rfl⟩
    have h₁ : (1/2 : ℂ) • (a- -a)=a := by
      rw [sub_neg_eq_add,← two_smul ℂ a,smul_smul,show (1/2 : ℂ)*2=1 by norm_num,one_smul]
    rw [hs,neg_one_smul,add_neg_cancel,smul_zero,pure_zero_left,zero_add,h₁,pow_succ,pow_mul,h₂,
      one_pow,one_mul]

theorem split_translation_right {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    (U : F ≃ₗᵢ[ℝ] F') (b : F') (ξ : Fock (WithLp 2 (E × F))) :
    translation (WithLp.toLp 2 ((0 : E),b)) (secondQuantizationEquiv
        (sumEquiv (LinearIsometryEquiv.refl ℝ E) U) ξ)=
      split.symm (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock E))
        ((secondQuantizationEquiv U).trans (translation b)) (split ξ)) := by
  refine split.injective ?_
  rw [split.apply_symm_apply,split_translation,split_secondQuantizationEquiv]
  have h : (tensorOp (translation (0 : E)).toLinearIsometry.toContinuousLinearMap
        (translation b).toLinearIsometry.toContinuousLinearMap).comp
        (tensorCongr (secondQuantizationEquiv (LinearIsometryEquiv.refl ℝ E))
          (secondQuantizationEquiv U)).toLinearIsometry.toContinuousLinearMap=
      (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock E))
        ((secondQuantizationEquiv U).trans
          (translation b))).toLinearIsometry.toContinuousLinearMap := by
    refine ext_pure fun a d => ?_
    change tensorOp (translation (0 : E)).toLinearIsometry.toContinuousLinearMap
        (translation b).toLinearIsometry.toContinuousLinearMap
        (tensorCongr (secondQuantizationEquiv (LinearIsometryEquiv.refl ℝ E))
          (secondQuantizationEquiv U) (TensorHilbert.pure a d))=
      tensorCongr (LinearIsometryEquiv.refl ℂ (Fock E))
        ((secondQuantizationEquiv U).trans (translation b)) (TensorHilbert.pure a d)
    rw [tensorCongr_pure,tensorCongr_pure,tensorOp_pure]
    change TensorHilbert.pure (translationIsometry 0 (secondQuantization LinearIsometry.id a)) _=_
    rw [secondQuantization_id,translationIsometry_zero]
    rfl
  exact congrArg (fun T : TensorFock E F →L[ℂ] TensorFock E F' => T (split ξ)) h

end Block

section Middle

variable {E F N M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [NormedAddCommGroup N] [InnerProductSpace ℝ N] [NormedAddCommGroup M]
  [InnerProductSpace ℝ M]

def complementIsometry (ρ : WithLp 2 (N × F) ≃ₗᵢ[ℝ] M) : Fock M ≃ₗᵢ[ℂ] TensorFock N F :=
  (secondQuantizationEquiv ρ.symm).trans (split.trans (twist N F))

theorem complementIsometry_symm_apply (ρ : WithLp 2 (N × F) ≃ₗᵢ[ℝ] M) (z : TensorFock N F) :
    (complementIsometry ρ).symm z=secondQuantizationEquiv ρ (split.symm (twist N F z)) := rfl

def middleIsometry (W : Fock M ≃ₗᵢ[ℂ] TensorFock N F) :
    TensorFock M E ≃ₗᵢ[ℂ] TensorCompletion (Fock N) (TensorFock E F) :=
  (tensorCongr W (LinearIsometryEquiv.refl ℂ (Fock E))).trans
    ((tensorAssoc (Fock N) (Fock F) (Fock E)).trans
      (tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N)) (tensorComm (Fock F) (Fock E))))

theorem middleIsometry_pure (W : Fock M ≃ₗᵢ[ℂ] TensorFock N F) (u : Fock N) (v : Fock E)
    (d : Fock F) :
    middleIsometry W (TensorHilbert.pure (W.symm (TensorHilbert.pure u d)) v)=
      TensorHilbert.pure u (TensorHilbert.pure v d) := by
  change tensorCongr (LinearIsometryEquiv.refl ℂ (Fock N)) (tensorComm (Fock F) (Fock E))
    (tensorAssoc (Fock N) (Fock F) (Fock E) (tensorCongr W (LinearIsometryEquiv.refl ℂ (Fock E))
      (TensorHilbert.pure (W.symm (TensorHilbert.pure u d)) v)))=_
  rw [tensorCongr_pure,W.apply_symm_apply,LinearIsometryEquiv.coe_refl,id_eq,tensorAssoc_pure,
    tensorCongr_pure,tensorComm_pure]
  rfl

end Middle

end Bost.Amenable.HigsonKasparov
