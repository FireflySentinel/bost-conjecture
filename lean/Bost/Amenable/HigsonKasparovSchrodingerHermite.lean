module

public import Bost.Amenable.HigsonKasparovSchrodingerMultilinear

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff

namespace Bost.Amenable.HigsonKasparov.Schrodinger

variable {m : ℕ}

def occupation {k : ℕ} (f : Fin k → Fin m) : Fin m → ℕ := fun a => ∑ j,if f j=a then 1 else 0

theorem occupation_succ {k : ℕ} (f : Fin (k+1) → Fin m) :
    occupation f=up (f 0) (occupation (Fin.tail f)) := by
  funext a
  rw [occupation,Fin.sum_univ_succ]
  change (if f 0=a then 1 else 0)+occupation (Fin.tail f) a=_
  by_cases h : f 0=a
  · rw [← h,up_apply_self,ite_eq_left rfl,add_comm]
  · rw [ite_eq_right h,zero_add,up,Function.update_of_ne (Ne.symm h)]

theorem prod_factorial_up (α : Fin m → ℕ) (b : Fin m) :
    ∏ a,(up b α a).factorial=(α b+1)*∏ a,(α a).factorial := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase _ (fun a => (α a).factorial) (Finset.mem_univ b),up_apply_self,
    Nat.factorial_succ,mul_assoc]
  refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun a ha => ?_))
  rw [up,Function.update_of_ne (Finset.ne_of_mem_erase ha)]

theorem create_hermD (α : Fin m → ℕ) (b : Fin m) :
    create (unit b) (hermD α)=Real.sqrt (α b+1) • hermD (up b α) := by
  funext x
  have hd : fderiv ℝ (hermD α) x (unit b)=
      Real.sqrt ((α b:ℝ)/2)*hermD (dn b α) x-Real.sqrt (((α b:ℝ)+1)/2)*hermD (up b α) x := by
    rw [← ((contDiff_hermD α).differentiable (by simp) x).lineDeriv_eq_fderiv]
    exact (hasLineDerivAt_hermD α b x).lineDeriv
  have h2 : Real.sqrt 2*Real.sqrt 2=2 := Real.mul_self_sqrt zero_le_two
  have hs : Real.sqrt (((α b:ℝ)+1)/2)=Real.sqrt ((α b:ℝ)+1)/Real.sqrt 2 :=
    Real.sqrt_div' _ zero_le_two
  change (⟪unit b,x⟫_ℝ*hermD α x-fderiv ℝ (hermD α) x (unit b))/Real.sqrt 2=
    Real.sqrt ((α b:ℝ)+1)*hermD (up b α) x
  rw [inner_unit,coord_mul_hermD,hd,hs,div_eq_iff (Real.sqrt_ne_zero'.mpr two_pos)]
  field_simp
  linear_combination (-(Real.sqrt ((α b:ℝ)+1)*hermD (up b α) x))*h2

theorem bosonFn_unit : ∀ {k : ℕ} (f : Fin k → Fin m),
    bosonFn (unit ∘ f)=Real.sqrt (∏ a,(occupation f a).factorial : ℕ) • hermD (occupation f)
  | 0,f => by
    have h : occupation f=0 := by
      funext a
      simp [occupation]
    rw [h]
    simp [bosonFn,ground]
  | k+1,f => by
    have ht : Fin.tail (unit ∘ f)=unit ∘ Fin.tail f := rfl
    rw [bosonFn,ht,bosonFn_unit (Fin.tail f)]
    change create (unit (f 0)) _=_
    rw [create_smul_right _ _ ((contDiff_hermD _).differentiable (by simp)),create_hermD,smul_smul,
      occupation_succ f,prod_factorial_up,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),mul_comm]
    congr 2
    rw [Nat.cast_add,Nat.cast_one]

end Bost.Amenable.HigsonKasparov.Schrodinger
