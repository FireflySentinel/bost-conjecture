import Bost.An.Ops.Move
import Bost.An.Ops.Terminal

/-! # Contraction on an interval containing the jumps -/
noncomputable section
namespace Bost.An.Kernel
open Gr
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H} (hb : Tame b) {S : Finset ℤ}

theorem interior_K (hs : hb.toFinset ⊆ S) (v : ℤ → ℝ) (n : ℕ) (l : ℤ)
    (h : ∀ i : ℤ, l ≤ i → i ≤ l+n → i ∈ S) : interior S (K C b v n l) = 0 := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => rw [K,map_sub,C.interior_omega hb hs (h l le_rfl (by omega)),interior_one,sub_zero]
    | 1 =>
      rw [K,interior_mul,C.interior_y hb hs (h l le_rfl (by omega)) (h (l+1) (by omega)
        (by omega)),map_sub,C.interior_omega hb hs (h (l+1) (by omega) (by omega)),interior_one]
      simp
    | n+2 =>
      rw [K,map_sub,interior_mul,C.interior_y hb hs (h l le_rfl (by omega))
        (h (l+1) (by omega) (by omega)),ih (n+1) (by omega) _ (fun i hi he => h i (by omega)
          (by omega)),zero_mul,mul_zero,add_zero,map_sum]
      rw [Finset.sum_eq_zero,sub_zero]
      intro i hi
      have := Finset.mem_range.mp hi
      rw [interior_mul,ih (min i n) (by omega) _ (fun j hj he => h j (by omega) (by omega)),
        ih (n-i) (by omega) _ (fun j hj he => h j (by omega) (by omega))]
      simp

theorem interior_W (hs : hb.toFinset ⊆ S) (v : ℤ → ℝ) (n : ℕ) (l : ℤ)
    (h : ∀ i : ℤ, l ≤ i → i ≤ l+n → i ∈ S) : interior S (W C b v n l) = 0 := by
  cases n with
  | zero => rw [W,map_zero]
  | succ n =>
    rw [W,map_zsmul,interior_K C hb hs v n _ (fun i hi he => h i (by omega) (by omega)),smul_zero]

theorem interior_terminal {l : ℤ} (hl : l ∈ S) {J : Finset ℤ} (hJ : J ⊆ S) :
    interior S (terminal l J) = 0 := by
  have aux (L : List ℤ) (h : ∀ i ∈ L, i ∈ S) :
      interior S ((L.map fun j => (dv j - dv l : Gr ℝ)).prod) = 0 := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.prod_cons,interior_mul,map_sub,interior_dv,interior_dv,
        ite_eq_left (h i (by simp)),ite_eq_left hl,ih (fun j hj => h j (by simp [hj]))]
      simp
  exact aux _ fun i hi => hJ (by simpa using hi)
end Bost.An.Kernel
