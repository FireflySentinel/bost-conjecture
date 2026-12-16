import Mathlib

/-! # Quantitative bounds for the polynomial idempotent -/
noncomputable section
namespace Bost.Proj

structure Scale where
  X : ℝ
  eight : 8 ≤ X

namespace Scale
variable (c : Scale)

def t := (c.X^800)⁻¹

theorem one : 1 ≤ c.X := by linarith [c.eight]
theorem two : 2 ≤ c.X := by linarith [c.eight]
theorem pos : 0 < c.X := zero_lt_one.trans_le c.one
theorem tp : 0 < c.t := inv_pos.mpr (pow_pos c.pos _)
theorem small : c.t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ c.one)

theorem grow {m n : ℕ} (h : m ≤ n) : c.X^m ≤ c.X^n :=
  pow_le_pow_right₀ c.one h

theorem plus (m n : ℕ) : c.X^m + c.X^n ≤ c.X^(max m n + 1) := by
  rw [pow_succ]
  calc
    _ ≤ c.X^(max m n) + c.X^(max m n) :=
      add_le_add (c.grow (le_max_left _ _)) (c.grow (le_max_right _ _))
    _ ≤ _ := by rw [← mul_two]; exact mul_le_mul_of_nonneg_left c.two (pow_nonneg c.pos.le _)

theorem plus_t (m n : ℕ) :
    c.X^m * c.t + c.X^n * c.t ≤ c.X^(max m n + 1) * c.t := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (c.plus m n) c.tp.le

theorem order {m n k : ℕ} (h : m + n*k ≤ 800) :
    c.X^m * c.t ≤ ((c.X^n)^k)⁻¹ := by
  rw [t,← pow_mul,← div_eq_mul_inv,div_le_iff₀ (pow_pos c.pos _),inv_mul_eq_div,
    le_div_iff₀ (pow_pos c.pos _),← pow_add]
  exact c.grow h

variable {E : Type*} [NormedAddCommGroup E] {A : Type*} [NormedRing A]

def Size (n : ℕ) (x : E) : Prop := ‖x‖ ≤ c.X^n
def Err (n : ℕ) (x y : E) : Prop := ‖x-y‖ ≤ c.X^n * c.t

variable {c} {m n k : ℕ} {u v w z : E} {x y a b : A}

theorem Size.le (h : c.Size m u) : ‖u‖ ≤ c.X^m := h
theorem Err.le (h : c.Err m u v) : ‖u-v‖ ≤ c.X^m*c.t := h

theorem Size.mono (h : c.Size m u) (hm : m ≤ n) : c.Size n u :=
  h.le.trans (c.grow hm)
theorem Err.mono (h : c.Err m u v) (hm : m ≤ n) : c.Err n u v :=
  h.le.trans (mul_le_mul_of_nonneg_right (c.grow hm) c.tp.le)

theorem Size.zero : c.Size n (0:E) := by
  rw [Size,norm_zero]; exact pow_nonneg c.pos.le _
theorem Size.unit (h : ‖u‖ ≤ 1) : c.Size 0 u := by simpa [Size] using h
theorem Size.first (h : ‖u‖ ≤ c.X) : c.Size 1 u := by simpa [Size] using h
theorem Err.first (h : ‖u-v‖ ≤ c.X*c.t) : c.Err 1 u v := by simpa [Err] using h
theorem Err.tiny (h : ‖u-v‖ ≤ c.t) : c.Err 0 u v := by simpa [Err] using h
theorem Err.refl (c : Scale) (n : ℕ) (u : E) : c.Err n u u := by
  rw [Err,sub_self,norm_zero]; exact mul_nonneg (pow_nonneg c.pos.le _) c.tp.le
theorem Err.exact (h : u = v) : c.Err n u v := h ▸ Err.refl c n u
theorem Err.symm (h : c.Err m u v) : c.Err m v u := by
  rw [Err,norm_sub_rev]; exact h
theorem Err.trans (h : c.Err m u v) (h' : c.Err n v w) :
    c.Err (max m n+1) u w :=
  (norm_sub_le_norm_sub_add_norm_sub u v w).trans
    ((add_le_add h.le h'.le).trans (c.plus_t m n))

theorem Size.add (h : c.Size m u) (h' : c.Size n v) : c.Size (max m n+1) (u+v) :=
  (norm_add_le _ _).trans ((add_le_add h.le h'.le).trans (c.plus m n))

theorem Size.sub (h : c.Size m u) (h' : c.Size n v) : c.Size (max m n+1) (u-v) :=
  (norm_sub_le _ _).trans ((add_le_add h.le h'.le).trans (c.plus m n))

theorem Size.mul (h : c.Size m x) (h' : c.Size n y) : c.Size (m+n) (x*y) := by
  rw [Size,pow_add]
  exact (norm_mul_le _ _).trans (mul_le_mul h.le h'.le (norm_nonneg _) (pow_nonneg c.pos.le _))

theorem Size.pow (h : c.Size m x) (hk : 0 < k) : c.Size (m*k) (x^k) := by
  rw [Size,pow_mul]
  exact (norm_pow_le' _ hk).trans (pow_le_pow_left₀ (norm_nonneg _) h.le _)

theorem Err.size (h : c.Err m u v) (h' : c.Size n v) : c.Size (max m n+1) u :=
  (norm_le_norm_sub_add u v).trans ((add_le_add
    (h.le.trans (mul_le_of_le_one_right (pow_nonneg c.pos.le _) c.small)) h'.le).trans (c.plus m n))

theorem Err.add (h : c.Err m u v) (h' : c.Err n w z) : c.Err (max m n+1) (u+w) (v+z) := by
  rw [Err,show u+w-(v+z) = (u-v)+(w-z) by abel]
  exact (norm_add_le _ _).trans ((add_le_add h.le h'.le).trans (c.plus_t m n))

theorem Err.sub (h : c.Err m u v) (h' : c.Err n w z) : c.Err (max m n+1) (u-w) (v-z) := by
  rw [Err,show u-w-(v-z) = (u-v)-(w-z) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add h.le h'.le).trans (c.plus_t m n))

theorem Err.lmul (h : c.Err m x y) (ha : c.Size n a) : c.Err (n+m) (a*x) (a*y) := by
  rw [Err,← mul_sub,pow_add,mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul ha.le h.le (norm_nonneg _) (pow_nonneg c.pos.le _))

theorem Err.rmul (h : c.Err m x y) (ha : c.Size n a) : c.Err (m+n) (x*a) (y*a) := by
  rw [Err,← sub_mul,pow_add,mul_right_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul h.le ha.le (norm_nonneg _)
    (mul_nonneg (pow_nonneg c.pos.le _) c.tp.le))

theorem Err.mul {l : ℕ} (h : c.Err m x y) (h' : c.Err n a b) (hx : c.Size k x)
    (hb : c.Size l b) : c.Err (max (k+n) (m+l)+1) (x*a) (y*b) :=
  (h'.lmul hx).trans (h.rmul hb)

theorem Size.smul [NormedSpace ℝ E] (h : c.Size m u) {r : ℝ} (hr : ‖r‖ ≤ 1) :
    c.Size m (r • u) := by
  rw [Size,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans h.le

theorem Err.smul [NormedSpace ℝ E] (h : c.Err m u v) {r : ℝ} (hr : ‖r‖ ≤ 1) :
    c.Err m (r • u) (r • v) := by
  rw [Err,← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans h.le

theorem Err.sub_zero (h : c.Err m u v) : c.Err m (u-v) 0 := by
  simpa [Err] using h.le

theorem Err.of_sub (h : c.Err m (u-v) 0) : c.Err m u v := by
  simpa [Err] using h.le

theorem Err.add_left (h : c.Err m u v) (w : E) : c.Err m (w+u) (w+v) := by
  rwa [Err,add_sub_add_left_eq_sub]

theorem Err.add_right (h : c.Err m u v) (w : E) : c.Err m (u+w) (v+w) := by
  rwa [Err,add_sub_add_right_eq_sub]

theorem Err.sub_right (h : c.Err m u v) (w : E) : c.Err m (u-w) (v-w) := by
  rw [Err,show u-w-(v-w) = u-v by abel]; exact h

theorem Err.sub_left (h : c.Err m u v) (w : E) : c.Err m (w-u) (w-v) := by
  rw [Err,show w-u-(w-v) = v-u by abel]; exact h.symm

end Scale
end Bost.Proj
