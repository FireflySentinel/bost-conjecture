module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Bost.Analytic.KasparovAnnihilatorIdeal
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace Bost.KK.Existence

section Sign
variable {R : Type*} [Ring R]

def gradedSign (odd : Bool) (x : R) : R := if odd then -x else x

def gradedConnectionCommutator (odd : Bool) (Q S : R) : R := Q*S-gradedSign odd (S*Q)

private theorem gradedSign_mul (odd : Bool) (x y : R) :
    gradedSign odd x*y=gradedSign odd (x*y) := by cases odd <;> simp [gradedSign]

private theorem gradedSign_mul' (odd : Bool) (x y : R) :
    x*gradedSign odd y=gradedSign odd (x*y) := by cases odd <;> simp [gradedSign]

private theorem gradedSign_self (odd : Bool) (x : R) : gradedSign odd (gradedSign odd x)=x := by
  cases odd <;> simp [gradedSign]

end Sign

variable {D R : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] [CStarAlgebra R]
  [NormedAlgebra ℝ R] [IsScalarTower ℝ ℂ R] {G : Type*}

def connectionAnnihilator (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) : Submodule ℂ R :=
  (⨅ g : G, ⨅ U : D, ((ContinuousLinearMap.mul ℂ R ((Q g*Q g-1)*φ U)).toLinearMap).ker) ⊓
  (⨅ g : G, ⨅ h : G, ⨅ U : D, ((ContinuousLinearMap.mul ℂ R ((Q g-Q h)*φ U)).toLinearMap).ker) ⊓
  (⨅ g : G, ⨅ odd : Bool, ⨅ S : D, ⨅ U : D, ⨅ _ : Γ*S=gradedSign odd (S*Γ),
    ((ContinuousLinearMap.mul ℂ R (gradedConnectionCommutator odd (Q g) (φ S)*φ U)).toLinearMap).ker)

omit [IsScalarTower ℝ ℂ R] in
theorem mem_connectionAnnihilator (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) (X : R) :
    X ∈ connectionAnnihilator φ Γ Q ↔
      (∀ g U, (Q g*Q g-1)*(φ U*X)=0) ∧
      (∀ g h U, (Q g-Q h)*(φ U*X)=0) ∧
      (∀ g odd S U, Γ*S=gradedSign odd (S*Γ) →
        gradedConnectionCommutator odd (Q g) (φ S)*(φ U*X)=0) := by
  simp only [connectionAnnihilator,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.mul_apply',mul_assoc,and_assoc]

omit [IsScalarTower ℝ ℂ R] in
theorem isClosed_connectionAnnihilator (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) :
    IsClosed (connectionAnnihilator φ Γ Q : Set R) := by
  have h (a : R) : IsClosed (((ContinuousLinearMap.mul ℂ R a).toLinearMap).ker : Set R) :=
    (isClosed_singleton : IsClosed ({0} : Set R)).preimage (ContinuousLinearMap.mul ℂ R a).continuous
  simp only [connectionAnnihilator,Submodule.coe_inf,Submodule.coe_iInf]
  exact ((isClosed_iInter fun _ => isClosed_iInter fun _ => h _).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => h _)).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => h _)

omit [IsScalarTower ℝ ℂ R] in
theorem connectionAnnihilator_mul_right (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) {X : R}
    (hX : X ∈ connectionAnnihilator φ Γ Q) (Z : R) : X*Z ∈ connectionAnnihilator φ Γ Q := by
  rw [mem_connectionAnnihilator] at hX ⊢
  refine ⟨fun g U => ?_,fun g h U => ?_,fun g o S U hS => ?_⟩
  · simpa only [mul_assoc,zero_mul] using congrArg (·*Z) (hX.1 g U)
  · simpa only [mul_assoc,zero_mul] using congrArg (·*Z) (hX.2.1 g h U)
  · simpa only [mul_assoc,zero_mul] using congrArg (·*Z) (hX.2.2 g o S U hS)

omit [IsScalarTower ℝ ℂ R] in
theorem connectionAnnihilator_amplified_mul (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) {X : R}
    (hX : X ∈ connectionAnnihilator φ Γ Q) (S : D) : φ S*X ∈ connectionAnnihilator φ Γ Q := by
  rw [mem_connectionAnnihilator] at hX ⊢
  refine ⟨fun g U => ?_,fun g h U => ?_,fun g o Z U hZ => ?_⟩
  · rw [← mul_assoc (φ U),← map_mul,hX.1]
  · rw [← mul_assoc (φ U),← map_mul,hX.2.1]
  · rw [← mul_assoc (φ U),← map_mul,hX.2.2 g o Z (U*S) hZ]

omit [IsScalarTower ℝ ℂ R] in
private theorem translates_apply_eq (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) {X : R}
    (hX : X ∈ connectionAnnihilator φ Γ Q) (g h : G) : Q g*X=Q h*X := by
  have h := ((mem_connectionAnnihilator φ Γ Q X).mp hX).2.1 g h 1
  rw [map_one,one_mul,sub_mul] at h
  exact sub_eq_zero.mp h

omit [IsScalarTower ℝ ℂ R] in
private theorem square_apply_eq (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) {X : R}
    (hX : X ∈ connectionAnnihilator φ Γ Q) (g : G) : Q g*(Q g*X)=X := by
  have h := ((mem_connectionAnnihilator φ Γ Q X).mp hX).1 g 1
  rw [map_one,one_mul,sub_mul,one_mul,mul_assoc] at h
  exact sub_eq_zero.mp h

omit [IsScalarTower ℝ ℂ R] in
private theorem graded_apply_eq (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) {X : R}
    (hX : X ∈ connectionAnnihilator φ Γ Q) (g : G) (odd : Bool) (S : D)
    (hS : Γ*S=gradedSign odd (S*Γ)) : Q g*(φ S*X)=gradedSign odd (φ S*(Q g*X)) := by
  have h := ((mem_connectionAnnihilator φ Γ Q X).mp hX).2.2 g odd S 1 hS
  rw [map_one,one_mul,gradedConnectionCommutator,sub_mul,gradedSign_mul,mul_assoc,mul_assoc] at h
  exact sub_eq_zero.mp h

omit [IsScalarTower ℝ ℂ R] in
private theorem amplified_connection_apply_eq (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) {X : R}
    (hX : X ∈ connectionAnnihilator φ Γ Q) (g : G) (odd : Bool) (S : D)
    (hS : Γ*S=gradedSign odd (S*Γ)) : φ S*(Q g*X)=gradedSign odd (Q g*(φ S*X)) := by
  rw [graded_apply_eq φ Γ Q hX g odd S hS,gradedSign_self]

omit [StarRing D] in
private theorem grading_even_odd (Γ S : D) (hΓ : Γ*Γ=1) : ∃ e o : D, S=e+o ∧
    Γ*e=gradedSign false (e*Γ) ∧ Γ*o=gradedSign true (o*Γ) := by
  let r := (1/2 : ℝ)
  let e := r • (S+Γ*S*Γ)
  let o := r • (S-Γ*S*Γ)
  have h₂ : r+r=1 := by unfold r; norm_num
  have hL : Γ*(Γ*S*Γ)=S*Γ := by rw [← mul_assoc,← mul_assoc, hΓ,one_mul]
  have hR : (Γ*S*Γ)*Γ=Γ*S := by rw [mul_assoc (Γ*S),hΓ,mul_one]
  refine ⟨e,o,?_,?_,?_⟩
  · unfold e o
    rw [← smul_add,show S+Γ*S*Γ+(S-Γ*S*Γ)=S+S by abel,smul_add,← add_smul,h₂,one_smul]
  · unfold e gradedSign
    simp only [Bool.false_eq_true,ite_false,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,hL,hR,add_comm]
  · unfold o gradedSign
    simp only [ite_true,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,hL,hR,← smul_neg,neg_sub]

omit [IsScalarTower ℝ ℂ R] in
theorem connectionAnnihilator_connection_mul (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) (hΓ : Γ*Γ=1)
    {X : R} (hX : X ∈ connectionAnnihilator φ Γ Q) (h : G) : Q h*X ∈ connectionAnnihilator φ Γ Q := by
  have hSquare (Y : R) (hY : Y ∈ connectionAnnihilator φ Γ Q) (g : G) :
      (Q g*Q g-1)*(Q h*Y)=0 := by
    rw [← translates_apply_eq φ Γ Q hY g h]
    have h' := square_apply_eq φ Γ Q hY g
    simp only [sub_mul,one_mul,mul_assoc,h',sub_self]
  have hDiff (Y : R) (hY : Y ∈ connectionAnnihilator φ Γ Q) (g j : G) :
      (Q g-Q j)*(Q h*Y)=0 := by
    rw [sub_mul]
    have hg : Q g*(Q h*Y)=Y := by rw [← translates_apply_eq φ Γ Q hY g h,square_apply_eq φ Γ Q hY g]
    have hj : Q j*(Q h*Y)=Y := by rw [← translates_apply_eq φ Γ Q hY j h,square_apply_eq φ Γ Q hY j]
    rw [hg,hj,sub_self]
  have hComm (Y : R) (hY : Y ∈ connectionAnnihilator φ Γ Q) (g : G) (o : Bool) (S : D)
      (hS : Γ*S=gradedSign o (S*Γ)) : gradedConnectionCommutator o (Q g) (φ S)*(Q h*Y)=0 := by
    rw [← translates_apply_eq φ Γ Q hY g h,gradedConnectionCommutator,sub_mul,gradedSign_mul,
      mul_assoc,mul_assoc,square_apply_eq φ Γ Q hY g,amplified_connection_apply_eq φ Γ Q hY g o S hS,
      gradedSign_mul',square_apply_eq φ Γ Q (connectionAnnihilator_amplified_mul φ Γ Q hY S) g,
      sub_self]
  have reduce {T : R} (hT : ∀ Y, Y ∈ connectionAnnihilator φ Γ Q → T*(Q h*Y)=0) (U : D) :
      T*(φ U*(Q h*X))=0 := by
    obtain ⟨e,o,he,he',ho'⟩ := grading_even_odd Γ U hΓ
    have hZ (s : Bool) (S : D) (hS : Γ*S=gradedSign s (S*Γ)) : T*(φ S*(Q h*X))=0 := by
      rw [amplified_connection_apply_eq φ Γ Q hX h s S hS,gradedSign_mul',
        hT _ (connectionAnnihilator_amplified_mul φ Γ Q hX S)]
      cases s <;> simp [gradedSign]
    rw [he,map_add,add_mul,mul_add,hZ false e he',hZ true o ho',zero_add]
  rw [mem_connectionAnnihilator]
  exact ⟨fun g U => reduce (fun Y hY => hSquare Y hY g) U,
    fun g j U => reduce (fun Y hY => hDiff Y hY g j) U,
    fun g o S U hS => reduce (fun Y hY => hComm Y hY g o S hS) U⟩

omit [IsScalarTower ℝ ℂ R] in
theorem map_connectionAnnihilator (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R)
    (σ σ' : D →⋆ₐ[ℝ] D) (τ : R →⋆ₐ[ℂ] R) (j : G → G)
    (hσ : ∀ x, σ (σ' x)=x) (hΓ : σ' Γ=Γ) (hφ : ∀ x, τ (φ x)=φ (σ x))
    (hQ : ∀ g, τ (Q (j g))=Q g) {X : R} (hX : X ∈ connectionAnnihilator φ Γ Q) :
    τ X ∈ connectionAnnihilator φ Γ Q := by
  rw [mem_connectionAnnihilator] at hX ⊢
  refine ⟨fun g U => ?_,fun g h U => ?_,fun g o S U hS => ?_⟩
  · simpa only [map_mul,map_sub,map_one,map_zero,hQ,hφ,hσ] using congrArg τ (hX.1 (j g) (σ' U))
  · simpa only [map_mul,map_sub,map_zero,hQ,hφ,hσ] using congrArg τ (hX.2.1 (j g) (j h) (σ' U))
  · have hS' : Γ*σ' S=gradedSign o (σ' S*Γ) := by
      cases o <;> simpa only [gradedSign,ite_true,ite_false,Bool.false_eq_true,map_mul,map_neg,hΓ] using congrArg σ' hS
    have h := congrArg τ (hX.2.2 (j g) o (σ' S) (σ' U) hS')
    cases o <;> simpa only [gradedConnectionCommutator,gradedSign,ite_true,ite_false,Bool.false_eq_true,
      map_mul,map_sub,map_neg,map_zero,hQ,hφ,hσ] using h

def connectionClosedRightIdeal (φ : D →⋆ₐ[ℝ] R) (Γ : D) (Q : G → R) : Bost.Analytic.ClosedRightIdeal R where
  submodule := connectionAnnihilator φ Γ Q
  isClosed := isClosed_connectionAnnihilator φ Γ Q
  mul_mem_right hx y := connectionAnnihilator_mul_right φ Γ Q hx y

end Bost.KK.Existence
