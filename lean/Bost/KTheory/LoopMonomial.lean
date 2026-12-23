module

public import Bost.KTheory.LoopPolynomialApproximation

@[expose] public noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval
open Matrix Bost.KTheory

namespace Bost.KTheory.Toeplitz

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem padLoopUnit_mul (u v : (Matrix ι ι R)ˣ) : padLoopUnit κ (u*v)=padLoopUnit κ u*padLoopUnit κ v := by
  apply Units.ext
  simp [padLoopUnit,clutchDiagUnit,fromBlocks_multiply]

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem padLoopUnit_one : padLoopUnit (R := R) (ι:=ι) κ 1=1 := by
  apply Units.ext
  simp [padLoopUnit,clutchDiagUnit,fromBlocks_one]

theorem loop_monomial_homotopy (g : C(X×LoopCircle,(Matrix ι ι R)ˣ)) (x₀ : X)
    (hg0 : ∀ x,g (x,0)=1) (hgref : ∀ t,g (x₀,t)=1) :
    ∃ (n : ℕ) (p : X → Matrix (ι⊕Fin n) (ι⊕Fin n) R), Continuous p ∧ (∀ x,p x*p x=p x) ∧
      ∃ J : C(I×(X×LoopCircle),(Matrix (ι⊕Fin n) (ι⊕Fin n) R)ˣ),
        (∀ x t,J (0,x,t)=padLoopUnit (Fin n) (g (x,t))) ∧
        (∀ x t,(J (1,x,t)).val*(circleScalar t•p x₀+(1-p x₀))=circleScalar t•p x+(1-p x)) ∧
        (∀ s x,J (s,x,0)=1) ∧
        (∀ x,(∀ t,g (x,t)=1) → p x=p x₀ ∧ ∀ s t,J (s,x,t)=1) := by
  obtain ⟨r,d,a,ha,H₀,h₀,h₁,hrel₀⟩ := loop_polynomial_approximation g
  let g₁ : C(X×LoopCircle,(Matrix ι ι R)ˣ) := H₀.comp ⟨fun w=>(1,w),continuous_const.prodMk continuous_id⟩
  obtain ⟨n,U,V,hU,hV,H₁,h₁₀,h₁₁,hrel₁⟩ := polynomialLoop_linearize d a ha g₁ h₁
  let M := Matrix (ι⊕Fin n) (ι⊕Fin n) R
  let Z := X×LoopCircle
  let A₀ : C(Z,Mˣ) := ⟨fun w => padLoopUnit (Fin n) (g w*scalarLoopUnit w.2 r),
    continuous_padLoopUnit.comp (g.continuous.mul ((continuous_scalarLoopUnit r).comp continuous_snd))⟩
  let A₁ : C(Z,Mˣ) := ⟨fun w=>padLoopUnit (Fin n) (g₁ w),continuous_padLoopUnit.comp g₁.continuous⟩
  let A₂ : C(Z,Mˣ) := H₁.comp ⟨fun w=>(1,w),continuous_const.prodMk continuous_id⟩
  let F₀ : A₀.Homotopy A₁ := ⟨⟨fun w=>padLoopUnit (Fin n) (H₀ w),continuous_padLoopUnit.comp H₀.continuous⟩,
    fun w=>congrArg (padLoopUnit (Fin n)) (h₀ w.1 w.2),fun _=>rfl⟩
  let F₁ : A₁.Homotopy A₂ := ⟨H₁,fun w=>h₁₀ w.1 w.2,fun _=>rfl⟩
  let F := F₀.trans F₁
  let W (x : X) := H₁ (1,x,0)
  have hW : Continuous W := H₁.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  let U' (x : X) : M := (W x)⁻¹.val*U x
  let V' (x : X) : M := (W x)⁻¹.val*V x
  have hWi := Units.continuous_val.comp hW.inv
  have hU' : Continuous U' := hWi.mul hU
  have hV' : Continuous V' := hWi.mul hV
  have hUV (x) : U' x+V' x=1 := by
    change (W x)⁻¹.val*U x+(W x)⁻¹.val*V x=1
    rw [← mul_add,← show (W x).val=U x+V x from by dsimp [W]; rw [h₁₁,circleScalar_zero,one_smul],Units.inv_mul]
  have hUv (x t) : IsUnit (U' x+circleScalar t•V' x) := by
    change IsUnit ((W x)⁻¹.val*U x+circleScalar t•((W x)⁻¹.val*V x))
    rw [← mul_smul_comm,← mul_add,← h₁₁]
    exact ((W x)⁻¹).isUnit.mul (H₁ (1,x,t)).isUnit
  obtain ⟨p,hp,hidem,H₂,h₂₀,h₂₁,h₂base,hrel₂⟩ := affineLoopHomotopy hU' hV' hUV hUv
  let Fn : C(I×Z,Mˣ) := ⟨fun w => (F (w.1,w.2.1,0))⁻¹*F w, by
    exact (F.continuous.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const))).inv.mul F.continuous⟩
  have hFn0 (x t) : Fn (0,x,t)=padLoopUnit (Fin n) (g (x,t)*scalarLoopUnit t r) := by
    change (F (0,x,0))⁻¹*F (0,x,t)=_
    rw [F.apply_zero,F.apply_zero]
    change (padLoopUnit (Fin n) (g (x,0)*scalarLoopUnit 0 r))⁻¹*_= _
    rw [hg0,scalarLoopUnit_zero,mul_one,padLoopUnit_one,inv_one,one_mul]
    rfl
  have hFn1 (x t) : (Fn (1,x,t)).val=U' x+circleScalar t•V' x := by
    change ((F (1,x,0))⁻¹*F (1,x,t)).val=_
    rw [F.apply_one,F.apply_one]
    change (W x)⁻¹.val*(H₁ (1,x,t)).val=_
    rw [h₁₁,mul_add,mul_smul_comm]
  let B₀ : C(Z,Mˣ) := Fn.comp ⟨fun w=>(0,w),continuous_const.prodMk continuous_id⟩
  let B₁ : C(Z,Mˣ) := Fn.comp ⟨fun w=>(1,w),continuous_const.prodMk continuous_id⟩
  let B₂ : C(Z,Mˣ) := H₂.comp ⟨fun w=>(1,w),continuous_const.prodMk continuous_id⟩
  let K₀ : B₀.Homotopy B₁ := ⟨Fn,fun _=>rfl,fun _=>rfl⟩
  let K₁ : B₁.Homotopy B₂ := ⟨H₂,fun w=>by apply Units.ext; exact (h₂₀ w.1 w.2).trans (hFn1 w.1 w.2).symm,fun _=>rfl⟩
  let K := K₀.trans K₁
  have hKbase (s : I) (x : X) : K (s,x,0)=1 := by
    change K₀.trans K₁ (s,x,0)=_
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · change (F (_,x,0))⁻¹*F (_,x,0)=1
      exact inv_mul_cancel _
    · exact h₂base _ _
  let J : C(I×Z,Mˣ) := ⟨fun w=>K w*(K (w.1,x₀,w.2.2))⁻¹,
    K.continuous.mul (K.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd.snd))).inv⟩
  refine ⟨n,p,hp,hidem,J,?_,?_,?_,?_⟩
  · intro x t
    change K (0,x,t)*(K (0,x₀,t))⁻¹=_
    rw [K.apply_zero,K.apply_zero]
    change Fn (0,x,t)*(Fn (0,x₀,t))⁻¹=_
    rw [hFn0,hFn0,hgref,one_mul,padLoopUnit_mul,mul_assoc,mul_inv_cancel,mul_one]
  · intro x t
    change (K (1,x,t)*(K (1,x₀,t))⁻¹).val * _ = _
    rw [K.apply_one,K.apply_one]
    change (H₂ (1,x,t)).val*(H₂ (1,x₀,t))⁻¹.val*_ = _
    rw [← h₂₁ x₀ t,mul_assoc,Units.inv_mul,mul_one,h₂₁]
  · intro s x
    change K (s,x,0)*(K (s,x₀,0))⁻¹=1
    rw [hKbase,hKbase,inv_one,mul_one]
  · intro x hx
    have he (t) : g (x,t)=g (x₀,t) := (hx t).trans (hgref t).symm
    obtain ⟨haeq,hHeq⟩ := hrel₀ x x₀ he
    obtain ⟨hUeq,hVeq,hH₁eq⟩ := hrel₁ x x₀ haeq
    have hWeq : W x=W x₀ := hH₁eq 1 0
    have hU'eq : U' x=U' x₀ := by dsimp [U']; rw [hWeq,hUeq]
    have hV'eq : V' x=V' x₀ := by dsimp [V']; rw [hWeq,hVeq]
    obtain ⟨hpeq,hH₂eq⟩ := hrel₂ x x₀ hU'eq hV'eq
    refine ⟨hpeq,?_⟩
    intro s t
    have hFeq (s t) : F (s,x,t)=F (s,x₀,t) :=
      homotopy_trans_fiber_eq F₀ F₁ (fun r=>congrArg (padLoopUnit (Fin n)) (hHeq r t)) (fun r=>hH₁eq r t) s
    have hFneq (r : I) : Fn (r,x,t)=Fn (r,x₀,t) := by
      change (F (r,x,0))⁻¹*F (r,x,t) = (F (r,x₀,0))⁻¹*F (r,x₀,t)
      rw [hFeq,hFeq]
    have hKeq : K (s,x,t)=K (s,x₀,t) := homotopy_trans_fiber_eq K₀ K₁ hFneq (fun r=>hH₂eq r t) s
    change K (s,x,t)*(K (s,x₀,t))⁻¹=1
    rw [hKeq,mul_inv_cancel]

end Bost.KTheory.Toeplitz
