import Bost.An.Grass

/-! # Interior product on exterior series -/
noncomputable section
namespace Bost.An.Gr
variable {A : Type*} [Ring A]

def ins (i : ℤ) : Gr A →+ Gr A where
  toFun f := ⟨fun I => if i ∈ I then 0 else
    (-1:ℤ)^((insert i I).filter (· < i)).card • f (insert i I)⟩
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [smul_add,ite_add_ite]

theorem ins_apply (i : ℤ) (f : Gr A) (I : Finset ℤ) :
    ins i f I = if i ∈ I then 0 else
      (-1:ℤ)^((insert i I).filter (· < i)).card • f (insert i I) := rfl

def omitAxis (i : ℤ) (f : Gr A) : Gr A := ⟨fun I => if i ∈ I then 0 else f I⟩

theorem omitAxis_apply (i : ℤ) (f : Gr A) (I : Finset ℤ) :
    omitAxis i f I = if i ∈ I then 0 else f I := rfl

theorem ins_dv_mul (i : ℤ) (f : Gr A) : ins i (dv i * f) = omitAxis i f := by
  ext I
  rw [ins_apply,omitAxis_apply]
  split
  · rfl
  next h =>
    rw [dv_mul_apply,ite_eq_left (Finset.mem_insert_self _ _),Finset.erase_insert h,
      smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul]

theorem dv_mul_ins (i : ℤ) (f : Gr A) : dv i * ins i f = f - omitAxis i f := by
  ext I
  rw [dv_mul_apply,sub_apply,omitAxis_apply]
  split
  next h =>
    rw [ins_apply,ite_eq_right (Finset.notMem_erase _ _),Finset.insert_erase h,smul_smul,
      ← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul,sub_zero]
  rw [sub_self]

theorem omitAxis_mul (i : ℤ) (f g : Gr A) :
    omitAxis i (f*g) = omitAxis i f * omitAxis i g := by
  ext I
  rw [omitAxis_apply]
  split
  next h =>
    rw [mul_apply]
    symm
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hi : i ∈ J
    · rw [omitAxis_apply,ite_eq_left hi,zero_mul,smul_zero]
    rw [omitAxis_apply _ g,ite_eq_left (Finset.mem_sdiff.mpr ⟨h,hi⟩),mul_zero,smul_zero]
  next h =>
    exact mul_congr (fun J hj => (ite_eq_right (fun a => h (hj a))).symm)
      (fun J hj => (ite_eq_right (fun a => h (hj a))).symm)

theorem omitAxis_ins (i : ℤ) (f : Gr A) : omitAxis i (ins i f) = ins i f := by
  ext I
  simp only [omitAxis_apply,ins_apply]
  split <;> rfl

theorem omitAxis_bar (i : ℤ) (f : Gr A) : omitAxis i (bar f) = bar (omitAxis i f) := by
  ext I
  simp only [omitAxis_apply,bar_apply]
  split <;> simp

theorem ins_omitAxis (i : ℤ) (f : Gr A) : ins i (omitAxis i f) = 0 := by
  ext I
  simp [ins_apply,omitAxis_apply]

theorem ins_mul (i : ℤ) (f g : Gr A) : ins i (f*g) = ins i f * g + bar f * ins i g := by
  have h : f*g = omitAxis i (f*g) + dv i * (ins i f * g + bar (omitAxis i f) * ins i g) := by
    rw [omitAxis_mul,mul_add,← mul_assoc,dv_mul_ins,← mul_assoc (dv i) (bar _),dv_mul,
      bar_bar,mul_assoc,dv_mul_ins]
    noncomm_ring
  rw [h,map_add,ins_omitAxis,zero_add,ins_dv_mul]
  have he : omitAxis i f = f - dv i * ins i f := by rw [dv_mul_ins]; abel
  have hg : omitAxis i g = g - dv i * ins i g := by rw [dv_mul_ins]; abel
  have hx : omitAxis i (omitAxis i f) = omitAxis i f := by
    ext I; simp only [omitAxis_apply]; split <;> rfl
  have hadd (a b : Gr A) : omitAxis i (a+b) = omitAxis i a + omitAxis i b := by
    ext I; simp only [omitAxis_apply,add_apply]; split <;> simp
  rw [hadd,omitAxis_mul,omitAxis_mul,omitAxis_ins,omitAxis_ins,omitAxis_bar,hx,he,hg,
    map_sub,map_mul,bar_dv,neg_mul,dv_mul i (bar (ins i f)),bar_bar]
  noncomm_ring

end Bost.An.Gr
