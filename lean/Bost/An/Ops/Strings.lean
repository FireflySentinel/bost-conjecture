import Bost.An.Ops.Kernels
import Bost.An.Univ

/-! # Action of the universal series on a fixed string of cuts
The sign for crossing a cut can be attached to its initial position
instead of to the length of the remaining string. This changes the
normalisation of odd kernels by a sign depending on the final cut.
-/
noncomputable section
namespace Bost.An.Kernel
open PowerSeries
abbrev Strings := ℕ → Gr ℝ
abbrev Op := Module.End ℤ Strings
variable {H : Type} [Group H] (C : Conn H) (b : ℤ → H) (v : ℤ → ℝ)

def E : Op where
  toFun f j := (-1 : ℤ)^j • f (j+1)
  map_add' _ _ := by funext j; simp [smul_add]
  map_smul' c f := by funext j; exact smul_comm ((-1:ℤ)^j) c (f (j+1))

def Y : Op where
  toFun f j := C.y b j (j+1) v * f (j+1)
  map_add' _ _ := by funext j; simp [mul_add]
  map_smul' c f := by funext j; exact mul_smul_comm c _ (f (j+1))

def H₀ : Op where
  toFun f j := (C.omega b j v - 1) * f j
  map_add' _ _ := by funext j; simp [mul_add]
  map_smul' c f := by funext j; exact mul_smul_comm c _ (f j)

theorem E_sq (f : Strings) (j : ℕ) : (E * E) f j = -f (j+2) := by
  change (-1 : ℤ)^j • (-1 : ℤ)^(j+1) • f (j+2) = _
  rw [smul_smul, ← pow_add, Odd.neg_one_pow ⟨j,by omega⟩,neg_smul,one_smul]

theorem k_eval (n j : ℕ) (f : Strings) :
    Univ.k E (Y C b v) (H₀ C b v) n f j = K C b v n j * f (j+n) := by
  induction n using Nat.strong_induction_on generalizing j f with
  | h n ih =>
    match n with
    | 0 => rw [Univ.k,K]; rfl
    | 1 =>
      rw [Univ.k,K, mul_assoc]
      change C.y b j (j+1) v * ((C.omega b (↑(j+1 : ℕ)) v - 1) * f (j+1)) = _
      simp
    | n+2 =>
      rw [Univ.k, K, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, Module.End.mul_apply,
        E_sq, LinearMap.sum_apply, Finset.sum_apply, sub_mul, Finset.sum_mul,
        ← sub_eq_add_neg, mul_assoc]
      congr 1
      · change C.y b j (j+1) v * (Univ.k E (Y C b v) (H₀ C b v) (n+1) f (j+1)) = _
        rw [ih (n+1) (by omega), Nat.cast_add, Nat.cast_one, show j+1+(n+1)=j+(n+2) by omega]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [Module.End.mul_apply, ih (min i n) (by omega), ih (n-i) (by omega),
          min_eq_left (by omega : i ≤ n), show j+2+i+(n-i) = j+(n+2) by omega,
          mul_assoc]
        simp

def wordW (n : ℕ) : Op := coeff n (Univ.W E (Y C b v) (H₀ C b v))

theorem W_eval (n j : ℕ) (f : Strings) :
    wordW C b v n f j = (-1 : ℤ)^(j+n+1) • (W C b v n j * f (j+n)) := by
  cases n with
  | zero =>
    rw [wordW, Univ.W, Univ.coeff_seg_zero, W]; simp
  | succ n =>
    rw [wordW, Univ.W, Univ.coeff_seg_succ, Univ.coeff_K, W]
    change (-1 : ℤ)^j • (Univ.k E (Y C b v) (H₀ C b v) n f (j+1)) = _
    rw [k_eval, Nat.cast_add,Nat.cast_one, show j+1+n = j+n.succ by omega,
       smul_mul_assoc, smul_smul, ← pow_add,
       show j+n.succ+1+n = j+((n+1)+(n+1)) by omega, pow_add,
       Even.neg_one_pow ⟨_,rfl⟩,mul_one]

theorem WW_eval (i k j : ℕ) (f : Strings) :
    (wordW C b v i * wordW C b v k) f j =
      (-1 : ℤ)^k • (W C b v i j * W C b v k (j+i) * f (j+(i+k))) := by
  rw [Module.End.mul_apply, W_eval, W_eval, mul_smul_comm, smul_smul,
    ← pow_add, show j+i+1+(j+i+k+1) = (j+i+1+(j+i+1))+k by omega,
    pow_add, Even.neg_one_pow ⟨_,rfl⟩, one_mul, Nat.cast_add, mul_assoc, Nat.add_assoc j i k]

end Bost.An.Kernel
