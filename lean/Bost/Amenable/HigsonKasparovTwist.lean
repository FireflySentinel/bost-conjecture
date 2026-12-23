module

public import Bost.Amenable.HigsonKasparovFockSplit

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open TensorHilbert FockSpace

section Twist

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

def twistOp : TensorFock E F →L[ℂ] TensorFock E F :=
  tensorOp ((1/2 : ℂ) • (1+parity E)) 1+tensorOp ((1/2 : ℂ) • (1-parity E)) (parity F)

theorem twistOp_pure (a : Fock E) (b : Fock F) : twistOp E F (TensorHilbert.pure a b)=
    TensorHilbert.pure ((1/2 : ℂ) • (a+parity E a)) b+
      TensorHilbert.pure ((1/2 : ℂ) • (a-parity E a)) (parity F b) := by
  rw [twistOp,_root_.add_apply,tensorOp_pure,tensorOp_pure]
  rfl

theorem twistOp_twistOp (z : TensorFock E F) : twistOp E F (twistOp E F z)=z := by
  have h : (twistOp E F).comp (twistOp E F)=ContinuousLinearMap.id ℂ (TensorFock E F) := by
    refine ext_pure fun a b => ?_
    have hE (x : Fock E) : parity E (parity E x)=x :=
      congrArg (fun T : Fock E →L[ℂ] Fock E => T x) (parity_square (H:=E))
    have hF (x : Fock F) : parity F (parity F x)=x :=
      congrArg (fun T : Fock F →L[ℂ] Fock F => T x) (parity_square (H:=F))
    have h₁ : parity E ((1/2 : ℂ) • (a+parity E a))=(1/2 : ℂ) • (a+parity E a) := by
      rw [map_smul,map_add,hE,add_comm]
    have h₂ : parity E ((1/2 : ℂ) • (a-parity E a))=-((1/2 : ℂ) • (a-parity E a)) := by
      rw [map_smul,map_sub,hE,← smul_neg,neg_sub]
    have h₃ (x : Fock E) (hx : parity E x=x) : (1/2 : ℂ) • (x+parity E x)=x ∧
        (1/2 : ℂ) • (x-parity E x)=0 := by
      rw [hx,sub_self,smul_zero,← two_smul ℂ x,smul_smul]
      norm_num
    have h₄ (x : Fock E) (hx : parity E x=-x) : (1/2 : ℂ) • (x+parity E x)=0 ∧
        (1/2 : ℂ) • (x-parity E x)=x := by
      rw [hx,add_neg_cancel,smul_zero,sub_neg_eq_add,← two_smul ℂ x,smul_smul]
      norm_num
    change twistOp E F (twistOp E F (TensorHilbert.pure a b))=TensorHilbert.pure a b
    rw [twistOp_pure,map_add,twistOp_pure,twistOp_pure,(h₃ _ h₁).1,(h₃ _ h₁).2,(h₄ _ h₂).1,
      (h₄ _ h₂).2,pure_zero_left,add_zero,zero_add,hF,← pure_add_left,← smul_add,
      show a+parity E a+(a-parity E a)=(2 : ℂ) • a by rw [two_smul]; abel,smul_smul]
    norm_num
  exact congrArg (fun T : TensorFock E F →L[ℂ] TensorFock E F => T z) h

theorem inner_twistOp_left (z w : TensorFock E F) :
    ⟪twistOp E F z,w⟫_ℂ=⟪z,twistOp E F w⟫_ℂ := by
  have hE (x y : Fock E) : ⟪parity E x,y⟫_ℂ=⟪x,parity E y⟫_ℂ :=
    (parity_selfAdjoint (H:=E)).isSymmetric x y
  have hF (x y : Fock F) : ⟪parity F x,y⟫_ℂ=⟪x,parity F y⟫_ℂ :=
    (parity_selfAdjoint (H:=F)).isSymmetric x y
  have h₁ (a a' : Fock E) (b b' : Fock F) :
      ⟪twistOp E F (TensorHilbert.pure a b),TensorHilbert.pure a' b'⟫_ℂ=
        ⟪TensorHilbert.pure a b,twistOp E F (TensorHilbert.pure a' b')⟫_ℂ := by
    rw [twistOp_pure,twistOp_pure,inner_add_left,inner_add_right,inner_pure,inner_pure,inner_pure,
      inner_pure,inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,inner_add_left,
      inner_add_right,inner_sub_left,inner_sub_right,hE,hF,map_div₀,map_one,map_ofNat]
  have h₂ (a : Fock E) (b : Fock F) : (innerSL ℂ (twistOp E F (TensorHilbert.pure a b)))=
      (innerSL ℂ (TensorHilbert.pure a b)).comp (twistOp E F) :=
    ext_pure fun a' b' => by
      rw [comp_apply,innerSL_apply_apply,innerSL_apply_apply,h₁]
  have h₃ : (innerSL ℂ w).comp (twistOp E F)=innerSL ℂ (twistOp E F w) := by
    refine ext_pure fun a b => ?_
    rw [comp_apply,innerSL_apply_apply,innerSL_apply_apply,← inner_conj_symm,
      ← inner_conj_symm (twistOp E F w)]
    exact congrArg _ (congrArg (fun f : TensorFock E F →L[ℂ] ℂ => f w) (h₂ a b))
  have h₄ := congrArg (fun f : TensorFock E F →L[ℂ] ℂ => f z) h₃
  rw [comp_apply,innerSL_apply_apply,innerSL_apply_apply] at h₄
  rw [← inner_conj_symm,h₄,inner_conj_symm]

def twist : TensorFock E F ≃ₗᵢ[ℂ] TensorFock E F where
  __ := (twistOp E F).toLinearMap
  invFun := twistOp E F
  left_inv := twistOp_twistOp E F
  right_inv := twistOp_twistOp E F
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖twistOp E F z‖^2=‖z‖^2
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← inner_self_eq_norm_sq (𝕜:=ℂ),inner_twistOp_left,
      twistOp_twistOp]

end Twist

end Bost.Amenable.HigsonKasparov
