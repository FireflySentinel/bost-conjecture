import Bost.An.Ops.Contract

/-! # Contraction by the simultaneous time translation -/
noncomputable section
namespace Bost.An.Gr
variable {A : Type*} [Ring A]

theorem ins_scalar (i : ℤ) (a : A) : ins i (scalar a) = 0 := by
  ext I
  simp [ins_apply,scalar_apply]

theorem ins_dv (i j : ℤ) : ins i (dv j : Gr A) = if i = j then 1 else 0 := by
  ext I
  by_cases he : I = ∅
  · subst I; split <;> simp_all [ins_apply,dv_apply,one_apply,Finset.filter_singleton]
  have hz : insert i I ≠ {j} ∨ i ∈ I := by
    by_cases hi : i ∈ I
    · exact .inr hi
    left
    intro h
    have hc := congrArg Finset.card h
    rw [Finset.card_insert_of_notMem hi,Finset.card_singleton] at hc
    exact he (Finset.card_eq_zero.mp (by omega))
  rw [ins_apply,dv_apply]
  rcases hz with hz|hz
  · rw [ite_eq_right hz,smul_zero]
    split <;> split <;> simp [one_apply,he]
  rw [ite_eq_left hz]
  split <;> simp [one_apply,he]

def interior (S : Finset ℤ) : Gr A →+ Gr A := ∑ i ∈ S, ins i

theorem interior_apply (S : Finset ℤ) (f : Gr A) : interior S f = ∑ i ∈ S, ins i f := by
  simp [interior]

theorem interior_mul (S : Finset ℤ) (f g : Gr A) :
    interior S (f*g) = interior S f * g + bar f * interior S g := by
  simp only [interior_apply,ins_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

@[simp] theorem interior_scalar (S : Finset ℤ) (a : A) : interior S (scalar a) = 0 := by
  simp [interior_apply,ins_scalar]

@[simp] theorem interior_one (S : Finset ℤ) : interior S (1:Gr A) = 0 := by
  rw [one_eq_scalar,interior_scalar]

theorem interior_dv (S : Finset ℤ) (i : ℤ) :
    interior S (dv i : Gr A) = if i ∈ S then 1 else 0 := by
  simp [interior_apply,ins_dv]

theorem interior_oneForm (S : Finset ℤ) (c : ℤ → A) :
    interior S (oneForm c) = scalar (∑ i ∈ S, c i) := by
  have h (i : ℤ) : ins i (oneForm c) = scalar (c i) := by
    ext I
    by_cases he : I = ∅
    · subst I; simp [ins_apply,oneForm_apply,scalar_apply,Finset.filter_singleton]
    rw [scalar_apply,ite_eq_right he,ins_apply]
    split
    · rfl
    next hi =>
      rw [oneForm_of_card_ne _ (by rw [Finset.card_insert_of_notMem hi]
                                   have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
                                   omega),smul_zero]
  rw [interior_apply]
  simp only [h]
  ext I
  simp only [sum_apply,scalar_apply]
  split <;> simp_all

end Bost.An.Gr
