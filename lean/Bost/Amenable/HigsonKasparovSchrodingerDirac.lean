module

public import Bost.Amenable.HigsonKasparovSchrodingerFermion
public import Bost.Amenable.HigsonKasparovBlockRecognize
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff

namespace Bost.Amenable.HigsonKasparov.Schrodinger

open FockSpace (drop)

variable {m : ℕ}

theorem annihilate_ground (a : RealVec m) : annihilate a (ground m)=0 := by
  funext x
  have h : ground m=fun y => (hermNorm 0)^m*Real.exp (-(‖y‖^2*(2:ℝ)⁻¹)) := funext fun y => by
    rw [ground_eq,div_eq_mul_inv]
  have hd : HasFDerivAt (ground m)
      (((hermNorm 0)^m : ℝ) • (Real.exp (-(‖x‖^2*(2:ℝ)⁻¹)) •
        (-((2:ℝ)⁻¹ • ((2:ℕ) • innerSL ℝ x))))) x := by
    rw [h]
    have h₁ : HasFDerivAt (fun y : RealVec m => -(‖y‖^2*(2:ℝ)⁻¹))
        (-((2:ℝ)⁻¹ • ((2:ℕ) • innerSL ℝ x))) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (2:ℝ)⁻¹).neg
    exact h₁.exp.const_mul _
  change (⟪a,x⟫_ℝ*ground m x+fderiv ℝ (ground m) x a)/Real.sqrt 2=0
  rw [hd.fderiv,ground_eq,div_eq_mul_inv (‖x‖^2)]
  simp only [FunLike.coe_smul,Pi.smul_apply,neg_apply,two_smul,add_apply,
    innerSL_apply_apply,smul_eq_mul,real_inner_comm a x]
  ring

theorem annihilate_create (a w : RealVec m) {g : RealVec m → ℝ} (hg : ContDiff ℝ ∞ g)
    (x : RealVec m) :
    annihilate a (create w g) x=create w (annihilate a g) x+⟪a,w⟫_ℝ*g x := by
  have hg' : Differentiable ℝ g := hg.differentiable (by simp)
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hd' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    (hd.differentiable (by simp) x).hasFDerivAt
  have hsym : fderiv ℝ (fderiv ℝ g) x a w=fderiv ℝ (fderiv ℝ g) x w a :=
    (ContDiffAt.isSymmSndFDerivAt (𝕜:=ℝ) (f:=g) (x:=x) hg.contDiffAt (by simp)).eq a w
  have hin (b : RealVec m) : HasFDerivAt (fun y : RealVec m => ⟪b,y⟫_ℝ) (innerSL ℝ b) x :=
    (innerSL ℝ b).hasFDerivAt
  have hap (b : RealVec m) : HasFDerivAt (fun y => fderiv ℝ g y b)
      ((fderiv ℝ (fderiv ℝ g) x).flip b) x := by
    have h := hd'.clm_apply (hasFDerivAt_const b x)
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using h
  have h₁ := (((hin w).mul (hg' x).hasFDerivAt).sub (hap w)).mul_const (Real.sqrt 2)⁻¹
  have h₂ := (((hin a).mul (hg' x).hasFDerivAt).add (hap a)).mul_const (Real.sqrt 2)⁻¹
  have e₁ : fderiv ℝ (create w g) x a=(Real.sqrt 2)⁻¹*
      (⟪w,x⟫_ℝ*fderiv ℝ g x a+g x*⟪w,a⟫_ℝ-fderiv ℝ (fderiv ℝ g) x a w) := by
    have h : create w g=fun y => (⟪w,y⟫_ℝ*g y-fderiv ℝ g y w)*(Real.sqrt 2)⁻¹ :=
      funext fun _ => div_eq_mul_inv _ _
    rw [h]
    exact congrArg (fun L : RealVec m →L[ℝ] ℝ => L a) h₁.fderiv
  have e₂ : fderiv ℝ (annihilate a g) x w=(Real.sqrt 2)⁻¹*
      (⟪a,x⟫_ℝ*fderiv ℝ g x w+g x*⟪a,w⟫_ℝ+fderiv ℝ (fderiv ℝ g) x w a) := by
    have h : annihilate a g=fun y => (⟪a,y⟫_ℝ*g y+fderiv ℝ g y a)*(Real.sqrt 2)⁻¹ :=
      funext fun _ => div_eq_mul_inv _ _
    rw [h]
    exact congrArg (fun L : RealVec m →L[ℝ] ℝ => L w) h₂.fderiv
  have h2 : Real.sqrt 2^2=2 := Real.sq_sqrt zero_le_two
  change (⟪a,x⟫_ℝ*create w g x+fderiv ℝ (create w g) x a)/Real.sqrt 2=
    (⟪w,x⟫_ℝ*annihilate a g x-fderiv ℝ (annihilate a g) x w)/Real.sqrt 2+⟪a,w⟫_ℝ*g x
  rw [e₁,e₂,hsym,real_inner_comm a w]
  simp only [create,annihilate]
  field_simp
  rw [h2]
  ring

theorem annihilate_bosonFn : ∀ {k : ℕ} (a : RealVec m) (u : Fin k → RealVec m) (x : RealVec m),
    annihilate a (bosonFn u) x=∑ j : Fin k,⟪a,u j⟫_ℝ*bosonFn (drop j u) x
  | 0,a,u,x => by
    rw [bosonFn,annihilate_ground,Finset.univ_eq_empty,Finset.sum_empty]
    rfl
  | k+1,a,u,x => by
    rw [bosonFn,annihilate_create a _ (contDiff_bosonFn _),Fin.sum_univ_succ,add_comm,drop_zero_eq]
    refine congrArg _ ?_
    have h : annihilate a (bosonFn (Fin.tail u))=
        ∑ j : Fin k,⟪a,Fin.tail u j⟫_ℝ • bosonFn (drop j (Fin.tail u)) := by
      funext y
      rw [annihilate_bosonFn a (Fin.tail u) y,Finset.sum_apply]
      rfl
    have hs (s : Finset (Fin k)) (c : Fin k → ℝ) (F : Fin k → RealVec m → ℝ)
        (hF : ∀ j,Differentiable ℝ (F j)) :
        create (u 0) (∑ j ∈ s,c j • F j)=∑ j ∈ s,c j • create (u 0) (F j) := by
      induction s using Finset.induction with
      | empty =>
        funext y
        simp [create]
      | insert b s hb ih =>
        rw [Finset.sum_insert hb,Finset.sum_insert hb,create_add_right _ ((hF b).const_smul _)
          (Differentiable.sum fun j _ => (hF j).const_smul _),create_smul_right _ _ (hF b),ih]
    rw [h,hs _ _ _ fun j => differentiable_bosonFn _,Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    match k, u, j with
    | n+1, u, j =>
      rw [drop_succ_eq,bosonFn_cons]
      rfl

def diracDiff (h : RealVec m →ₗ[ℝ] RealVec m) (α : ℝ) (G : RealVec m → Bost.Amenable.Fock m)
    (x : RealVec m) : Bost.Amenable.Fock m :=
  ∑ i,(((x i : ℝ) : ℂ) • (crv (cplx (h (unit i))) (G x)+anv (cplx (h (unit i))) (G x))+
    (α:ℂ) • (crv (cplx (h (unit i))) (fderiv ℝ G x (unit i))-
      anv (cplx (h (unit i))) (fderiv ℝ G x (unit i))))

theorem diracDiff_monomial (h : RealVec m →ₗ[ℝ] RealVec m) (hs : ∀ a b,⟪h a,b⟫_ℝ=⟪a,h b⟫_ℝ)
    {k l : ℕ} (u : Fin k → RealVec m) (v : Fin l → RealVec m) (x : RealVec m) :
    diracDiff h 1 (fun y => (bosonFn u y : ℂ) • fermionVector v) x=
      (Real.sqrt 2 : ℂ) • (∑ j : Fin k,(bosonFn (drop j u) x : ℂ) •
          fermionVector (Fin.cons (h (u j)) v)+
        ∑ j : Fin l,(-1:ℂ)^(j:ℕ) • ((bosonFn (Fin.cons (h (v j)) u) x : ℂ) •
          fermionVector (drop j v))) := by
  set F := fermionVector v with hF
  let C (i : Fin m) := crv (cplx (h (unit i))) F
  let A (i : Fin m) := anv (cplx (h (unit i))) F
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hd (i : Fin m) : fderiv ℝ (fun y => (bosonFn u y : ℂ) • F) x (unit i)=
      (fderiv ℝ (bosonFn u) x (unit i) : ℂ) • F := by
    have h₁ : HasFDerivAt (fun y => (bosonFn u y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (bosonFn u) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (differentiable_bosonFn u x).hasFDerivAt
    rw [(h₁.smul_const F).fderiv]
    rfl
  have hterm (i : Fin m) :
      ((x i : ℝ) : ℂ) • (crv (cplx (h (unit i))) ((bosonFn u x : ℂ) • F)+
          anv (cplx (h (unit i))) ((bosonFn u x : ℂ) • F))+
        ((1:ℝ):ℂ) • (crv (cplx (h (unit i))) ((fderiv ℝ (bosonFn u) x (unit i) : ℂ) • F)-
          anv (cplx (h (unit i))) ((fderiv ℝ (bosonFn u) x (unit i) : ℂ) • F))=
      (Real.sqrt 2 : ℂ) • ((annihilate (unit i) (bosonFn u) x : ℂ) • C i+
        (create (unit i) (bosonFn u) x : ℂ) • A i) := by
    have h₁ : (Real.sqrt 2 : ℂ)*(annihilate (unit i) (bosonFn u) x : ℂ)=
        (x i : ℂ)*(bosonFn u x : ℂ)+(fderiv ℝ (bosonFn u) x (unit i) : ℂ) := by
      rw [annihilate,inner_unit,Complex.ofReal_div,mul_div_cancel₀ _ h2]
      push_cast
      ring
    have h₃ : (Real.sqrt 2 : ℂ)*(create (unit i) (bosonFn u) x : ℂ)=
        (x i : ℂ)*(bosonFn u x : ℂ)-(fderiv ℝ (bosonFn u) x (unit i) : ℂ) := by
      rw [create,inner_unit,Complex.ofReal_div,mul_div_cancel₀ _ h2]
      push_cast
      ring
    rw [smul_add (Real.sqrt 2 : ℂ),smul_smul,smul_smul,h₁,h₃]
    simp only [map_smul,C,A,Complex.ofReal_one,one_smul,smul_add,smul_smul]
    module
  have hsumC : ∑ i,(annihilate (unit i) (bosonFn u) x : ℂ) • C i=
      ∑ j : Fin k,(bosonFn (drop j u) x : ℂ) • fermionVector (Fin.cons (h (u j)) v) := by
    have hL (w : RealVec m) : crv (cplx (h w)) F=∑ i,(w i : ℂ) • C i := by
      have h₁ : (createFermion m).comp h w=∑ i,w i • (createFermion m).comp h (unit i) := by
        conv_lhs => rw [← sum_unit w]
        simp only [map_sum,map_smul]
      have h₂ := congrArg (fun T : Module.End ℂ (Bost.Amenable.Fock m) => T F) h₁
      simp only [LinearMap.sum_apply,LinearMap.smul_apply] at h₂
      exact h₂.trans (Finset.sum_congr rfl fun i _ => (Complex.coe_smul _ _).symm)
    simp_rw [fermionVector_cons]
    change _=∑ j : Fin k,(bosonFn (drop j u) x : ℂ) • crv (cplx (h (u j))) F
    simp_rw [hL,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [annihilate_bosonFn,Complex.ofReal_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_unit,Complex.ofReal_mul,mul_comm]
  have hsumA : ∑ i,(create (unit i) (bosonFn u) x : ℂ) • A i=
      ∑ j : Fin l,(-1:ℂ)^(j:ℕ) • ((bosonFn (Fin.cons (h (v j)) u) x : ℂ) •
        fermionVector (drop j v)) := by
    have hB (j : Fin l) : (bosonFn (Fin.cons (h (v j)) u) x : ℂ)=
        ∑ i,((h (v j) i : ℝ) : ℂ)*(create (unit i) (bosonFn u) x : ℂ) := by
      have h₁ : createLinear (bosonFn u) (h (v j))=
          ∑ i,h (v j) i • createLinear (bosonFn u) (unit i) := by
        conv_lhs => rw [← sum_unit (h (v j))]
        simp only [map_sum,map_smul]
      have h₂ := congrFun h₁ x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h₂
      rw [bosonFn_cons]
      change (createLinear (bosonFn u) (h (v j)) x : ℂ)=_
      rw [h₂,Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.ofReal_mul _ _
    have hA (i : Fin m) : A i=∑ j : Fin l,((-1:ℂ)^(j:ℕ)*((h (v j) i : ℝ) : ℂ)) •
        fermionVector (drop j v) := by
      refine (anv_fermionVector (h (unit i)) v).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [hs,inner_unit]
    simp_rw [hA,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB,Finset.mul_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring
  unfold diracDiff
  simp only [hd]
  rw [← hsumC,← hsumA,← Finset.sum_add_distrib,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => hterm i

theorem diracDiff_scale (h : RealVec m →ₗ[ℝ] RealVec m) {α : ℝ} (hα : 0<α)
    (G : RealVec m → Bost.Amenable.Fock m) (x : RealVec m) :
    diracDiff h α (fun y => G ((Real.sqrt α)⁻¹ • y)) x=
      (Real.sqrt α : ℂ) • diracDiff h 1 G ((Real.sqrt α)⁻¹ • x) := by
  have hr : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  have hd (e : RealVec m) : fderiv ℝ (fun y => G ((Real.sqrt α)⁻¹ • y)) x e=
      (Real.sqrt α)⁻¹ • fderiv ℝ G ((Real.sqrt α)⁻¹ • x) e := by
    rw [fderiv_comp_smul]
    rfl
  have h₁ (i : Fin m) : ((x i : ℝ) : ℂ)=
      (Real.sqrt α : ℂ)*((((Real.sqrt α)⁻¹ • x) i : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    change _=(((Real.sqrt α)*((Real.sqrt α)⁻¹*x i) : ℝ) : ℂ)
    rw [mul_inv_cancel_left₀ hr]
  have h₂ : (α:ℂ)*(((Real.sqrt α)⁻¹ : ℝ) : ℂ)=(Real.sqrt α : ℂ) := by
    rw [← Complex.ofReal_mul,← div_eq_mul_inv,Real.div_sqrt]
  unfold diracDiff
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [hd,h₁,← Complex.coe_smul (Real.sqrt α)⁻¹,map_smul,map_smul,← smul_sub,
    smul_smul (α:ℂ),h₂,Complex.ofReal_one,one_smul,smul_add (Real.sqrt α : ℂ),
    smul_smul (Real.sqrt α : ℂ)]

theorem ground_add (m n : ℕ) (z : RealVec (m+n)) :
    ground (m+n) z=ground m (realSplit z).1*ground n (realSplit z).2 := by
  simp only [ground,hermD,Pi.zero_apply]
  exact Fin.prod_univ_add fun i => hermFun 0 (z i)

def leftPart (m n : ℕ) : RealVec (m+n) →L[ℝ] RealVec m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (realSplit z).1
      map_add' := fun x y => congrArg Prod.fst (realSplit_add x y)
      map_smul' := fun c x => congrArg Prod.fst (realSplit_smul c x) }

def rightPart (m n : ℕ) : RealVec (m+n) →L[ℝ] RealVec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (realSplit z).2
      map_add' := fun x y => congrArg Prod.snd (realSplit_add x y)
      map_smul' := fun c x => congrArg Prod.snd (realSplit_smul c x) }

end Bost.Amenable.HigsonKasparov.Schrodinger
