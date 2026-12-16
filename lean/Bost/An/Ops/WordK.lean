import Bost.An.Ops.Prepend

/-! # The K and W coefficients as iterated integrals -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops.Word
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable (C : Conn H) (p : H → A)

abbrev k (n : ℕ) := Univ.k (space.ops C p).e (space.ops C p).y (space.ops C p).h n
abbrev K (n : ℕ) : Field H := fun l y => Kernel.K C y.b y.v n l

theorem KK {n i : ℕ} (hi : i ≤ n)
    (ha : Word i (k C p i) (K C i))
    (hb : Word (n-i) (k C p (n-i)) (K C (n-i))) :
    Word n (k C p (min i n) * k C p (n-i))
      (fun l y => K C (min i n) l y * K C (n-i) (l+i) y) := by
  have hf : WordPast i (K C i) := fun l hl x hx => past_K C i hl x hx.ge
  have he := ha.mul hb hf 2 (fun l _ y => (Kernel.degree_K C y.tame y.v i l).parity)
  rw [min_eq_left hi]
  simp only [Nat.add_sub_of_le hi,Even.neg_one_pow (even_two.mul_left (n-i)),one_smul] at he
  exact he

theorem wordK (n : ℕ) : Word n (k C p n) (K C n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      unfold K
      simp only [k,Univ.k,Kernel.K]
      exact curvature C p
    | 1 =>
      unfold K
      simp only [k,Univ.k,Kernel.K]
      exact (curvature C p).prependY
    | n+2 =>
      have hq : Word n (∑ i ∈ Finset.range (n+1), k C p (min i n) * k C p (n-i))
          (fun l y => ∑ i ∈ Finset.range (n+1), K C (min i n) l y * K C (n-i) (l+i) y) := by
        refine sum fun i hi => ?_
        have := Finset.mem_range.mp hi
        exact KK C p (by omega) (ih i (by omega)) (ih (n-i) (by omega))
      have he := (ih (n+1) (by omega)).prependY.add hq.prependEE
      unfold K
      simp only [k,Univ.k,Kernel.K,sub_eq_add_neg]
      exact he

theorem wordW (n : ℕ) : Word n
    (coeff n (Univ.W (space.ops C p).e (space.ops C p).y (space.ops C p).h))
    (fun l y => Kernel.W C y.b y.v n l) := by
  cases n with
  | zero =>
    simp only [Univ.W,Univ.coeff_seg_zero,Kernel.W]
    exact zero C p 0
  | succ n =>
    simp only [Univ.W,Univ.coeff_seg_succ,Univ.coeff_K,Kernel.W]
    exact (wordK C p n).prependE

end Bost.An.Ops.Word
