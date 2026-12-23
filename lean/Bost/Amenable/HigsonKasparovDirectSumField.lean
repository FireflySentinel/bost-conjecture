module

public import Bost.Amenable.HigsonKasparovDirectSum
public import Bost.Amenable.HigsonKasparovCovariant
public import Bost.Amenable.HigsonKasparovDeformationPositive

@[expose] public noncomputable section

open Set ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

theorem gaussian_hom_ext {B : Type*} [NonUnitalCStarAlgebra B] (φ ψ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] B)
    (he : φ gaussianEvenGenerator=ψ gaussianEvenGenerator)
    (ho : φ gaussianOddGenerator=ψ gaussianOddGenerator) : φ=ψ := by
  refine DFunLike.ext _ _ fun f => ?_
  have hb (χ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] B) : Continuous χ :=
    AddMonoidHomClass.continuous_of_bound χ 1 fun a =>
      (NonUnitalStarAlgHom.norm_apply_le χ a).trans_eq (one_mul _).symm
  have hc : IsClosed {g : C₀(ℝ,ℂ) | φ g=ψ g} := isClosed_eq (hb φ) (hb ψ)
  have hs : NonUnitalStarAlgebra.adjoin ℂ
      ({gaussianEvenGenerator,gaussianOddGenerator} : Set C₀(ℝ,ℂ)) ≤
        NonUnitalStarAlgHom.equalizer φ ψ := by
    refine NonUnitalStarAlgebra.adjoin_le fun g hg => ?_
    rcases mem_insert_iff.mp hg with rfl | hg
    · exact he
    · rw [mem_singleton_iff.mp hg]
      exact ho
  exact closure_minimal hs hc (dense_gaussianGenerators f)

namespace FockSpace

namespace Diagonalization

section Transport

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} {D' : Submodule ℝ H'}
  {h' : D' →ₗ[ℝ] H'} {ι : Type*} [CompleteSpace H] [CompleteSpace H']

theorem fieldHom_even_basisVector (E : Diagonalization D h ι) (x : ℝ) (p : Mode ι) :
    E.oddTransform.fieldHom gaussianEvenGenerator x (E.basisVector p)=
      (Real.exp (-(E.energy (count p)+x^2)) : ℂ) • E.basisVector p :=
  fieldHom_block_even E x (count p) ⟨_,E.basisVector_mem p⟩

theorem fieldHom_odd_basisVector (E : Diagonalization D h ι) (x : ℝ) (p : Mode ι) :
    E.oddTransform.fieldHom gaussianOddGenerator x (E.basisVector p)=
      (Real.exp (-(E.energy (count p)+x^2)) : ℂ) •
        (E.action p+(x:ℂ) • ((-1:ℂ)^p.fermions • E.basisVector p)) := by
  refine (fieldHom_block_odd E x (count p) ⟨_,E.basisVector_mem p⟩).trans
    (congrArg ((Real.exp (-(E.energy (count p)+x^2)) : ℂ) • ·) ?_)
  change (E.blockOperator (count p) ⟨E.basisVector p,E.basisVector_mem p⟩ : Fock H)+
    (x:ℂ) • parity H (E.basisVector p)=_
  rw [E.blockOperator_basisVector,E.parity_basisVector]

theorem fieldHom_transport (E : Diagonalization D h ι) (E' : Diagonalization D' h' ι)
    (U : H ≃ₗᵢ[ℝ] H') (hb : ∀ i,E'.basis i=U (E.basis i)) (hw : E'.weight=E.weight)
    (f : C₀(ℝ,ℂ)) (x : ℝ) (ξ : Fock H) :
    E'.oddTransform.fieldHom f x (secondQuantizationEquiv U ξ)=
      secondQuantizationEquiv U (E.oddTransform.fieldHom f x ξ) := by
  let Γ := secondQuantizationEquiv U
  have hv (p : Mode ι) : E'.basisVector p=Γ (E.basisVector p) := by
    rw [basisVector,basisVector,secondQuantizationEquiv_monomial,
      show ⇑E'.basis=fun i => U (E.basis i) from funext hb]
    rfl
  have ha (p : Mode ι) : E'.action p=Γ (E.action p) := by
    simp only [action,hv,hw,map_smul,map_add,map_sum]
  have he (p : Mode ι) : E'.energy (count p)=E.energy (count p) := by
    rw [energy,energy,hw]
  have key : Γ.conjStarAlgEquiv.toStarAlgHom.toNonUnitalStarAlgHom.comp
      (E.oddTransform.fieldAt x)=E'.oddTransform.fieldAt x := by
    have hg (g : C₀(ℝ,ℂ)) (hg : ∀ p,E'.oddTransform.fieldHom g x (Γ (E.basisVector p))=
        Γ (E.oddTransform.fieldHom g x (E.basisVector p))) :
        Γ.conjStarAlgEquiv (E.oddTransform.fieldAt x g)=E'.oddTransform.fieldAt x g := by
      have h₁ : (E'.oddTransform.fieldAt x g).comp Γ.toLinearIsometry.toContinuousLinearMap=
          Γ.toLinearIsometry.toContinuousLinearMap.comp (E.oddTransform.fieldAt x g) := by
        refine ContinuousLinearMap.ext_on E.dense_basisVector ?_
        rintro _ ⟨p,rfl⟩
        exact hg p
      refine ContinuousLinearMap.ext fun η => ?_
      obtain ⟨ζ,rfl⟩ := Γ.surjective η
      change Γ (E.oddTransform.fieldAt x g (Γ.symm (Γ ζ)))=E'.oddTransform.fieldAt x g (Γ ζ)
      rw [Γ.symm_apply_apply]
      exact (congrArg (fun T : Fock H →L[ℂ] Fock H' => T ζ) h₁).symm
    refine gaussian_hom_ext _ _ (hg _ fun p => ?_) (hg _ fun p => ?_)
    · rw [← hv,fieldHom_even_basisVector,fieldHom_even_basisVector,map_smul,← hv,he]
    · rw [← hv,fieldHom_odd_basisVector,fieldHom_odd_basisVector,map_smul,map_add,map_smul,
        map_smul,← hv,← ha,he]
  have h₂ := congrArg (fun φ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] (Fock H' →L[ℂ] Fock H') => φ f (Γ ξ)) key
  change Γ (E.oddTransform.fieldAt x f (Γ.symm (Γ ξ)))=E'.oddTransform.fieldAt x f (Γ ξ) at h₂
  rw [Γ.symm_apply_apply] at h₂
  exact h₂.symm

end Transport

section Sum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {D₁ : Submodule ℝ E}
  {D₂ : Submodule ℝ F} {h₁ : D₁ →ₗ[ℝ] E} {h₂ : D₂ →ₗ[ℝ] F} {ι κ : Type*}
  (E₁ : Diagonalization D₁ h₁ ι) (E₂ : Diagonalization D₂ h₂ κ)

theorem exp_energy_join (p : Mode ι) (q : Mode κ) (x y z : ℝ) (h : y^2+z^2=x^2) :
    (Real.exp (-((E₁.directSum E₂).energy (count (joinMode p q))+x^2)) : ℂ)=
      (Real.exp (-(E₁.energy (count p)+y^2)) : ℂ)*
        (Real.exp (-(E₂.energy (count q)+z^2)) : ℂ) := by
  rw [← Complex.ofReal_mul,← Real.exp_add,E₁.energy_join E₂,← h]
  congr 2
  ring

theorem split_fieldHom_even_of_sq (x y z : ℝ) (h : y^2+z^2=x^2)
    (ξ : Fock (WithLp 2 (E × F))) :
    split ((E₁.directSum E₂).oddTransform.fieldHom gaussianEvenGenerator x ξ)=
      TensorHilbert.tensorOp (E₁.oddTransform.fieldHom gaussianEvenGenerator y)
        (E₂.oddTransform.fieldHom gaussianEvenGenerator z) (split ξ) := by
  refine E₁.split_ext E₂ ((split (E:=E) (F:=F)).toLinearIsometry.toContinuousLinearMap.comp
    ((E₁.directSum E₂).oddTransform.fieldHom gaussianEvenGenerator x)) _ (fun p q => ?_) ξ
  change split ((E₁.directSum E₂).oddTransform.fieldHom gaussianEvenGenerator x
    ((E₁.directSum E₂).basisVector (joinMode p q)))=_
  rw [fieldHom_even_basisVector,map_smul,E₁.split_basisVector E₂,TensorHilbert.tensorOp_pure,
    fieldHom_even_basisVector,fieldHom_even_basisVector,TensorHilbert.pure_smul_left,
    TensorHilbert.pure_smul_right,smul_smul,← E₁.exp_energy_join E₂ p q x y z h]

theorem split_fieldHom_even_left (x : ℝ) (ξ : Fock (WithLp 2 (E × F))) :
    split ((E₁.directSum E₂).oddTransform.fieldHom gaussianEvenGenerator x ξ)=
      TensorHilbert.tensorOp (E₁.oddTransform.fieldHom gaussianEvenGenerator x)
        (E₂.oddTransform.fieldHom gaussianEvenGenerator 0) (split ξ) :=
  E₁.split_fieldHom_even_of_sq E₂ x x 0 (by ring) ξ

theorem split_fieldHom_even_right (x : ℝ) (ξ : Fock (WithLp 2 (E × F))) :
    split ((E₁.directSum E₂).oddTransform.fieldHom gaussianEvenGenerator x ξ)=
      TensorHilbert.tensorOp (E₁.oddTransform.fieldHom gaussianEvenGenerator 0)
        (E₂.oddTransform.fieldHom gaussianEvenGenerator x) (split ξ) :=
  E₁.split_fieldHom_even_of_sq E₂ x 0 x (by ring) ξ

theorem split_fieldHom_odd (x : ℝ) (ξ : Fock (WithLp 2 (E × F))) :
    split ((E₁.directSum E₂).oddTransform.fieldHom gaussianOddGenerator x ξ)=
      (TensorHilbert.tensorOp (E₁.oddTransform.fieldHom gaussianOddGenerator 0)
          (E₂.oddTransform.fieldHom gaussianEvenGenerator x)+
        TensorHilbert.tensorOp (parity E*E₁.oddTransform.fieldHom gaussianEvenGenerator 0)
          (E₂.oddTransform.fieldHom gaussianOddGenerator x)) (split ξ) := by
  refine E₁.split_ext E₂ ((split (E:=E) (F:=F)).toLinearIsometry.toContinuousLinearMap.comp
    ((E₁.directSum E₂).oddTransform.fieldHom gaussianOddGenerator x)) _ (fun p q => ?_) ξ
  change split ((E₁.directSum E₂).oddTransform.fieldHom gaussianOddGenerator x
    ((E₁.directSum E₂).basisVector (joinMode p q)))=_
  have hs : ((-1:ℂ))^(joinMode p q).fermions=(-1:ℂ)^p.fermions*(-1:ℂ)^q.fermions := pow_add _ _ _
  have hp : parity E (E₁.basisVector p)=(-1:ℂ)^p.fermions • E₁.basisVector p :=
    E₁.parity_basisVector p
  have hA : E₁.oddTransform.fieldHom gaussianOddGenerator 0 (E₁.basisVector p)=
      (Real.exp (-(E₁.energy (count p)+0^2)) : ℂ) • E₁.action p := by
    rw [fieldHom_odd_basisVector,Complex.ofReal_zero,zero_smul,add_zero]
  have hB : (parity E*E₁.oddTransform.fieldHom gaussianEvenGenerator 0 :
        Fock E →L[ℂ] Fock E) (E₁.basisVector p)=
      (Real.exp (-(E₁.energy (count p)+0^2)) : ℂ) •
        ((-1:ℂ)^p.fermions • E₁.basisVector p) := by
    change parity E (E₁.oddTransform.fieldHom gaussianEvenGenerator 0 (E₁.basisVector p))=_
    rw [fieldHom_even_basisVector,map_smul,hp]
  rw [_root_.add_apply,TensorHilbert.tensorOp_pure,TensorHilbert.tensorOp_pure,hA,hB,
    fieldHom_even_basisVector,fieldHom_odd_basisVector,fieldHom_odd_basisVector,map_smul,
    map_add,map_smul,map_smul,E₁.split_action E₂,E₁.split_basisVector E₂,
    E₁.exp_energy_join E₂ p q x 0 x (by ring),hs]
  simp only [TensorHilbert.pure_smul_left,TensorHilbert.pure_smul_right,
    TensorHilbert.pure_add_right]
  module

omit [CompleteSpace E] in
theorem parity_fieldOdd_vector (E₁ : Diagonalization D₁ h₁ ι) (p : Mode ι) :
    parity E (E₁.action p)=(-1:ℂ)^(p.fermions+1) • E₁.action p := by
  rw [E₁.parity_action,pow_succ,mul_neg_one,neg_smul]

omit [CompleteSpace E] [CompleteSpace F] in
theorem twistOp_pure_sign (a : Fock E) (b : Fock F) (m n : ℕ) (ha : parity E a=(-1:ℂ)^m • a)
    (hb : parity F b=(-1:ℂ)^n • b) :
    twistOp E F (TensorHilbert.pure a b)=(-1:ℂ)^(m*n) • TensorHilbert.pure a b := by
  rw [twistOp_pure,ha,hb,pow_mul]
  rcases neg_one_pow_eq_or ℂ m with h | h
  · rw [h,one_pow,one_smul,one_smul,sub_self,smul_zero,TensorHilbert.pure_zero_left,add_zero,
      ← two_smul ℂ a,smul_smul]
    norm_num
  · rw [h,neg_one_smul,add_neg_cancel,smul_zero,TensorHilbert.pure_zero_left,zero_add,
      sub_neg_eq_add,← two_smul ℂ a,smul_smul,TensorHilbert.pure_smul_right]
    norm_num

theorem twist_split_fieldHom_odd (x : ℝ) (ξ : Fock (WithLp 2 (E × F))) :
    twistOp E F (split ((E₁.directSum E₂).oddTransform.fieldHom gaussianOddGenerator x ξ))=
      (TensorHilbert.tensorOp (E₁.oddTransform.fieldHom gaussianOddGenerator x)
          (parity F*E₂.oddTransform.fieldHom gaussianEvenGenerator 0)+
        TensorHilbert.tensorOp (E₁.oddTransform.fieldHom gaussianEvenGenerator x)
          (E₂.oddTransform.fieldHom gaussianOddGenerator 0)) (twistOp E F (split ξ)) := by
  refine E₁.split_ext E₂ ((twistOp E F).comp
    ((split (E:=E) (F:=F)).toLinearIsometry.toContinuousLinearMap.comp
      ((E₁.directSum E₂).oddTransform.fieldHom gaussianOddGenerator x)))
    ((TensorHilbert.tensorOp (E₁.oddTransform.fieldHom gaussianOddGenerator x)
          (parity F*E₂.oddTransform.fieldHom gaussianEvenGenerator 0)+
        TensorHilbert.tensorOp (E₁.oddTransform.fieldHom gaussianEvenGenerator x)
          (E₂.oddTransform.fieldHom gaussianOddGenerator 0)).comp (twistOp E F))
    (fun p q => ?_) ξ
  change twistOp E F (split ((E₁.directSum E₂).oddTransform.fieldHom gaussianOddGenerator x
    ((E₁.directSum E₂).basisVector (joinMode p q))))=
    (TensorHilbert.tensorOp (E₁.oddTransform.fieldHom gaussianOddGenerator x)
          (parity F*E₂.oddTransform.fieldHom gaussianEvenGenerator 0)+
        TensorHilbert.tensorOp (E₁.oddTransform.fieldHom gaussianEvenGenerator x)
          (E₂.oddTransform.fieldHom gaussianOddGenerator 0))
      (twistOp E F (TensorHilbert.pure (E₁.basisVector p) (E₂.basisVector q)))
  have hs : ((-1:ℂ))^(joinMode p q).fermions=(-1:ℂ)^p.fermions*(-1:ℂ)^q.fermions := pow_add _ _ _
  have hp : parity E (E₁.basisVector p)=(-1:ℂ)^p.fermions • E₁.basisVector p :=
    E₁.parity_basisVector p
  have hq : parity F (E₂.basisVector q)=(-1:ℂ)^q.fermions • E₂.basisVector q :=
    E₂.parity_basisVector q
  have hB : (parity F*E₂.oddTransform.fieldHom gaussianEvenGenerator 0 :
        Fock F →L[ℂ] Fock F) (E₂.basisVector q)=
      (Real.exp (-(E₂.energy (count q)+0^2)) : ℂ) •
        ((-1:ℂ)^q.fermions • E₂.basisVector q) := by
    change parity F (E₂.oddTransform.fieldHom gaussianEvenGenerator 0 (E₂.basisVector q))=_
    rw [fieldHom_even_basisVector,map_smul,hq]
  have hA : E₂.oddTransform.fieldHom gaussianOddGenerator 0 (E₂.basisVector q)=
      (Real.exp (-(E₂.energy (count q)+0^2)) : ℂ) • E₂.action q := by
    rw [fieldHom_odd_basisVector,Complex.ofReal_zero,zero_smul,add_zero]
  rw [twistOp_pure_sign _ _ _ _ hp hq,map_smul,_root_.add_apply,TensorHilbert.tensorOp_pure,
    TensorHilbert.tensorOp_pure,hA,hB,fieldHom_odd_basisVector,fieldHom_even_basisVector,
    fieldHom_odd_basisVector,map_smul,map_add,map_smul,map_smul,map_smul,E₁.split_action E₂,
    E₁.split_basisVector E₂,E₁.exp_energy_join E₂ p q x x 0 (by ring),hs]
  simp only [map_smul,map_add]
  rw [twistOp_pure_sign _ _ _ _ (parity_fieldOdd_vector E₁ p) hq,
    twistOp_pure_sign _ _ _ _ hp (parity_fieldOdd_vector E₂ q),
    twistOp_pure_sign _ _ _ _ hp hq]
  simp only [TensorHilbert.pure_smul_left,TensorHilbert.pure_smul_right,
    TensorHilbert.pure_add_left]
  have e₁ : (-1:ℂ)^((p.fermions+1)*q.fermions)=
      (-1:ℂ)^(p.fermions*q.fermions)*(-1:ℂ)^q.fermions := by
    rw [← pow_add]
    congr 1
    ring
  have e₂ : (-1:ℂ)^p.fermions*(-1:ℂ)^(p.fermions*(q.fermions+1))=
      (-1:ℂ)^(p.fermions*q.fermions) := by
    rw [mul_add,mul_one,pow_add,mul_left_comm,← pow_add ((-1:ℂ)),
      Even.neg_one_pow (Even.add_self p.fermions),mul_one]
  simp only [smul_add,smul_smul,e₁]
  rw [e₂]
  module

theorem fieldHom_perturb_directSum (r α : ℝ) (f : C₀(ℝ,ℂ)) (x : ℝ) :
    ((E₁.directSum E₂).perturb r α).oddTransform.fieldHom f x=
      ((E₁.perturb r α).directSum (E₂.perturb r α)).oddTransform.fieldHom f x := by
  have hb : ⇑((E₁.directSum E₂).perturb r α).basis=
      ⇑((E₁.perturb r α).directSum (E₂.perturb r α)).basis := by
    rw [directSum_basis]
    change ⇑(E₁.directSum E₂).basis=_
    rw [directSum_basis]
    rfl
  have hw : ((E₁.directSum E₂).perturb r α).weight=
      ((E₁.perturb r α).directSum (E₂.perturb r α)).weight := by
    funext i
    rcases i with i | i <;> rfl
  let G := (E₁.directSum E₂).perturb r α
  let G' := (E₁.perturb r α).directSum (E₂.perturb r α)
  refine ContinuousLinearMap.ext fun ξ => ?_
  have h := fieldHom_transport G' G (LinearIsometryEquiv.refl ℝ (WithLp 2 (E × F)))
    (fun i => congrFun hb i) hw f x ξ
  have h₁ : secondQuantizationEquiv (LinearIsometryEquiv.refl ℝ (WithLp 2 (E × F)))=
      LinearIsometryEquiv.refl ℂ (Fock (WithLp 2 (E × F))) := by
    refine LinearIsometryEquiv.ext fun η => ?_
    have h₂ : (secondQuantizationEquiv
        (LinearIsometryEquiv.refl ℝ (WithLp 2 (E × F)))).toLinearIsometry.toContinuousLinearMap=
        ContinuousLinearMap.id ℂ (Fock (WithLp 2 (E × F))) := by
      refine ContinuousLinearMap.ext_on (dense_span_vector (H:=WithLp 2 (E × F))) ?_
      rintro _ ⟨p,rfl⟩
      exact secondQuantization_vector _ p
    exact congrArg (fun T : Fock (WithLp 2 (E × F)) →L[ℂ] Fock (WithLp 2 (E × F)) => T η) h₂
  rw [h₁] at h
  exact h

end Sum

end Diagonalization

end FockSpace

end Bost.Amenable.HigsonKasparov
