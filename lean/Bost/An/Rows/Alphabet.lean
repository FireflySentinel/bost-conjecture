module

public import Bost.An.Ops.Weights
public import Bost.Regular

@[expose] public section

noncomputable section
open scoped ENNReal
namespace Bost.An.Rows
open Kernel

variable {H : Type*} {m : ℕ}

def pos (i : Fin m) : ℤ := i.val + 1

theorem pos_inj : Function.Injective (@pos m) := by
  intro i j h
  unfold pos at h
  exact Fin.ext (by omega)

theorem mem_future (i : Fin m) : pos i ∈ future m := by
  rw [future,Finset.mem_Ioc]
  unfold pos
  omega

theorem exists_pos (j : ℤ) (hj : j ∈ future m) : ∃ i : Fin m, pos i = j := by
  rw [future,Finset.mem_Ioc] at hj
  refine ⟨⟨(j-1).toNat,by omega⟩,?_⟩
  simp only [pos]
  omega

theorem future_prod {R : Type*} [CommMonoid R] (f : ℤ → R) (m : ℕ) :
    ∏ i ∈ future m, f i = ∏ i : Fin m, f (pos i) := by
  symm
  refine Finset.prod_bij (fun i _ => pos i) (fun i _ => mem_future i)
    (fun i _ j _ => @pos_inj m i j) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨i,hi⟩ := exists_pos _ hj
  exact ⟨i,Finset.mem_univ _,hi⟩

theorem future_sum {R : Type*} [AddCommMonoid R] (f : ℤ → R) (m : ℕ) :
    ∑ i ∈ future m, f i = ∑ i : Fin m, f (pos i) := by
  symm
  refine Finset.sum_bij (fun i _ => pos i) (fun i _ => mem_future i)
    (fun i _ j _ => @pos_inj m i j) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨i,hi⟩ := exists_pos _ hj
  exact ⟨i,Finset.mem_univ _,hi⟩

theorem all_letters (f : H → ℝ≥0∞) (k : ℕ) :
    ∑' g : Fin k → H, ∏ i, f (g i) = (∑' i, f i)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => H)).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [pow_succ',← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [ENNReal.tsum_mul_left,ih]

variable [Group H]

def size (L : WordLen H) (g : Fin m → H) : ℕ := ∑ i, L.len (g i)

def letters (A : H → ℝ≥0∞) (g : Fin m → H) : ℝ≥0∞ := ∏ i, A (g i)

def charge (L : WordLen H) (a : ℝ) (A : H → ℝ≥0∞) (g : Fin m → H) : ℝ≥0∞ :=
  ∏ i, (A (g i) * ENNReal.ofReal (L.weight a (g i)))

def quad (L : WordLen H) (g : Fin m → H) : ℝ := ∏ i, (1 + (L.len (g i) : ℝ))^2

theorem quad_one (L : WordLen H) (g : Fin m → H) : 1 ≤ quad L g := by
  exact Finset.one_le_prod₀ fun i _ =>
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem length_bound (L : WordLen H) {b : ℤ → H} {g : Fin (m+1) → H}
    (hb : ∀ i : Fin m, b (pos i + 1) = b (pos i) * g i.succ) :
    lengthFactor L b m ≤ quad L g := by
  rw [lengthFactor,future_prod,quad,Fin.prod_univ_succ]
  simp only [ell,hb,inv_mul_cancel_left]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem charge_eq (L : WordLen H) (a : ℝ) (A : H → ℝ≥0∞) (g : Fin m → H) :
    charge L a A g =
      letters A g * ENNReal.ofReal (Real.exp (a * size L g) * quad L g) := by
  rw [charge,Finset.prod_mul_distrib,← ENNReal.ofReal_prod_of_nonneg
    (fun i _ => (L.weight_pos a (g i)).le)]
  simp only [WordLen.weight,Finset.prod_mul_distrib,← Real.exp_sum,
    letters,quad,size,Nat.cast_sum,Finset.mul_sum]

theorem charge_sum {L : WordLen H} {a M : ℝ} {A : H → ℝ≥0∞} (h : Moment L a M A)
    (m : ℕ) : ∑' g : Fin m → H, charge L a A g ≤ (ENNReal.ofReal M)^m :=
  (all_letters (fun i => A i * ENNReal.ofReal (L.weight a i)) m).le.trans
    (pow_le_pow_left₀ (by positivity) h m)

theorem finite_words (L : WordLen H) (m k : ℕ) :
    {g : Fin m → H | size L g ≤ k}.Finite := by
  refine (Set.Finite.pi (fun _ : Fin m => L.finite_ball k)).subset ?_
  intro g hg i _
  exact (Finset.single_le_sum (f := fun i => L.len (g i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hg

end Bost.An.Rows
