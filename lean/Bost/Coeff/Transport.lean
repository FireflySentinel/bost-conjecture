import Bost.KDefs

/-! # Transport between the objects of one orbit -/
noncomputable section
open scoped Classical
namespace Bost.Coeff
open Ell1
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {T : Type*} [MulAction G T] {o : T}

structure Transport (G : Type*) [Group G] {T : Type*} [MulAction G T] (o : T) where
  r : T → G
  act : ∀ x, r x • o = x
  root : r o = 1

def arrows (o : T) (h : ∀ x : T, ∃ g : G, x = g • o) : Transport G o where
  r x := if x = o then 1 else (h x).choose
  act x := by split_ifs with he
              · exact (one_smul G o).trans he.symm
              exact (h x).choose_spec.symm
  root := ite_eq_left rfl

def shift (g h : G) (a : Ell1 G 𝕜) : Ell1 G 𝕜 :=
  single g 1 * a * single h⁻¹ 1

theorem shift_apply (g h : G) (a : Ell1 G 𝕜) (k : G) :
    shift g h a k = a (g⁻¹*k*h) := by
  rw [shift,mul_single_apply,single_mul_apply,inv_inv,one_mul,mul_one,mul_assoc]

theorem shift_mul (g h k : G) (a b : Ell1 G 𝕜) :
    shift g h a * shift h k b = shift g k (a*b) := by
  have he : (single h⁻¹ 1 : Ell1 G 𝕜) * single h 1 = 1 := by
    rw [single_mul_single,inv_mul_cancel,one_mul,one_def]
  simp only [shift,mul_assoc]
  rw [← mul_assoc (single h⁻¹ 1) (single h 1),he,one_mul]

@[simp] theorem shift_zero (g h : G) : shift g h (0 : Ell1 G 𝕜) = 0 := by
  simp [shift]

@[simp] theorem shift_one (g : G) : shift g g (1 : Ell1 G 𝕜) = 1 := by
  rw [shift,mul_one,single_mul_single,mul_inv_cancel,one_mul,one_def]

@[simp] theorem shift_unit (a : Ell1 G 𝕜) : shift 1 1 a = a := by
  ext k; simp [shift_apply]

theorem shift_shift (g h i j : G) (a : Ell1 G 𝕜) :
    shift g h (shift i j a) = shift (g*i) (h*j) a := by
  ext k; simp [shift_apply,mul_assoc]

theorem shift_norm (g h : G) (a : Ell1 G 𝕜) : ‖shift g h a‖ = ‖a‖ := by
  have he (x y : G) (b : Ell1 G 𝕜) : ‖shift x y b‖ ≤ ‖b‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
      (norm_mul_le _ _) (norm_nonneg _)).trans_eq ?_)
    rw [norm_single,norm_single,norm_one,one_mul,mul_one]
  exact le_antisymm (he _ _ _) (by simpa [shift_shift] using he g⁻¹ h⁻¹ (shift g h a))

theorem shift_smul (g h : G) (a : Ell1 G 𝕜) (z : 𝕜) :
    shift g h (z • a) = z • shift g h a := by
  simp only [shift,mul_smul_comm,smul_mul_assoc]

theorem shift_add (g h : G) (a b : Ell1 G 𝕜) :
    shift g h (a+b) = shift g h a + shift g h b := by
  simp only [shift,mul_add,add_mul]

theorem shift_sum (g h : G) {ι : Type*} (s : Finset ι) (f : ι → Ell1 G 𝕜) :
    shift g h (∑ i ∈ s, f i) = ∑ i ∈ s, shift g h (f i) := by
  simp only [shift,Finset.mul_sum,Finset.sum_mul]

def Arrow (x y : T) (a : Ell1 G 𝕜) : Prop := ∀ g, a g ≠ 0 → x = g • y

theorem Arrow.shift {x y : T} {a : Ell1 G 𝕜} (ha : Arrow x y a) (g h : G) :
    Arrow (g • x) (h • y) (Coeff.shift g h a) := by
  intro k hk
  rw [shift_apply] at hk
  rw [ha _ hk,mul_smul,mul_smul,smul_inv_smul]

namespace Transport
variable (s : Transport G o)

theorem back (x : T) : (s.r x)⁻¹ • x = o := by
  simpa using congrArg ((s.r x)⁻¹ • ·) (s.act x).symm

theorem toRoot {x y : T} {a : Ell1 G 𝕜} (ha : Arrow x y a) :
    Arrow o o (shift (s.r x)⁻¹ (s.r y)⁻¹ a) := by
  simpa only [s.back] using ha.shift (s.r x)⁻¹ (s.r y)⁻¹

end Transport
end Bost.Coeff
