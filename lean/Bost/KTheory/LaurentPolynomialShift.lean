module

public import Bost.KTheory.HigmanLoopHomotopy

@[expose] public noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval
open Matrix

namespace Bost.KTheory.Toeplitz

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]


theorem circleScalar_pow (t : LoopCircle) (n : ℕ) : fourier (n:ℤ) t=circleScalar t^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem radius_mono {a : Laurent A} {r R : ℕ} (ha : radius a r) (h : r≤R) : radius a R := by
  intro k hk
  apply ha k
  omega

omit [CompleteSpace A] in
theorem evalLaurent_shift (a : Laurent A) (r : ℕ) (ha : radius a r) (t : LoopCircle) :
    evalLaurent a t * (circleScalar t^r • (1:A)) =
      polynomialEval (fun i : Fin (2*r+1) => coeff a ((i.val:ℤ)-r)) (circleScalar t) := by
  let f (i : Fin (2*r+1)) : Multiplicative ℤ := Multiplicative.ofAdd ((i.val:ℤ)-r)
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have he : (i.val:ℤ)-r=(j.val:ℤ)-r := h
    omega
  have hs (g : Multiplicative ℤ) (hg : g ∉ Finset.univ.image f) :
      mode (Multiplicative.toAdd g) (a g)=0 := by
    have hz : Multiplicative.toAdd g < -(r:ℤ) ∨ (r:ℤ)<Multiplicative.toAdd g := by
      by_contra! h
      let i : Fin (2*r+1) := ⟨(Multiplicative.toAdd g+r).toNat,by omega⟩
      apply hg
      apply Finset.mem_image.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      change ((i.val:ℤ)-r)=Multiplicative.toAdd g
      dsimp [i]
      omega
    have he : a g=0 := ha (Multiplicative.toAdd g) hz
    rw [he,mode_zero]
  rw [evalLaurent,tsum_eq_sum hs,Finset.sum_image (fun _ _ _ _ h=>hf h),ContinuousMap.sum_apply,Finset.sum_mul]
  unfold polynomialEval
  apply Finset.sum_congr rfl
  intro i _
  simp only [mode_apply,mul_smul_comm,mul_one,smul_smul]
  change (circleScalar t^r * fourier ((i.val:ℤ)-r) t) • coeff a ((i.val:ℤ)-r)=_
  rw [← circleScalar_pow,← fourier_add,show (r:ℤ)+(i.val-r)=(i.val:ℤ) by omega,circleScalar_pow]

omit [NormedAlgebra ℂ A] in
theorem continuous_coeff (k : ℤ) : Continuous fun a : Laurent A => coeff a k := by
  exact Ell1.continuous_eval _

theorem exists_uniform_laurentApprox_pointwise {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → C(LoopCircle,A)} (hf : Continuous f) {ε : ℝ} (hε : 0<ε) :
    ∃ (r : ℕ) (q : X → Laurent A), Continuous q ∧
      (∀ x, radius (q x) r) ∧ (∀ x t, ‖evalLaurent (q x) t-f x t‖<ε) ∧
      (∀ x y, f x=f y → q x=q y) := by
  obtain ⟨r,q,hq,hr,he,hrel⟩ := exists_uniform_laurentApprox hf hε
  exact ⟨r,q,hq,hr,fun x t=>(ContinuousMap.norm_coe_le_norm (evalLaurent (q x)-f x) t).trans_lt (he x),hrel⟩

end Bost.KTheory.Toeplitz
