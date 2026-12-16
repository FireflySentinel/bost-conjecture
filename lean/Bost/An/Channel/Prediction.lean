import Bost.An.Channel.Tests

/-! # A smooth distribution on the candidate strings -/
open Real
noncomputable section
namespace Bost.An.Ch.Tests
open Sample
variable {H : Type} [Group H] {L : WordLen H} {r m : ℕ} {r' N ε : ℝ} (T : Tests L r r')

def expTerm (N : ℝ) (w : Word L r m) (j : Bool × T.I) (P : H →₀ ℝ) :=
  exp ((Sample.sign j.1 * N) * (score L r P (T.y j.2) - T.obs w j.2))

def cost (N : ℝ) (w : Word L r m) (P : H →₀ ℝ) := ∑ j, T.expTerm N w j P

def part (N : ℝ) (m : ℕ) (P : H →₀ ℝ) := ∑ w : Word L r m, (T.cost N w P)⁻¹

def prob (N : ℝ) (w : Word L r m) (P : H →₀ ℝ) := (T.cost N w P)⁻¹ * (T.part N m P)⁻¹

theorem cost_pos (N : ℝ) (w : Word L r m) (P : H →₀ ℝ) : 0 < T.cost N w P :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨(true,T.idx 1),Finset.mem_univ _⟩

theorem part_pos (N : ℝ) (m : ℕ) (P : H →₀ ℝ) : 0 < T.part N m P :=
  Finset.sum_pos (fun w _ => inv_pos.mpr (T.cost_pos N w P)) ⟨fun _ => none,Finset.mem_univ _⟩

theorem prob_pos (N : ℝ) (w : Word L r m) (P : H →₀ ℝ) : 0 < T.prob N w P :=
  mul_pos (inv_pos.mpr (T.cost_pos N w P)) (inv_pos.mpr (T.part_pos N m P))

theorem prob_sum (N : ℝ) (m : ℕ) (P : H →₀ ℝ) : ∑ w : Word L r m, T.prob N w P = 1 := by
  unfold prob
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (T.part_pos N m P).ne'

theorem cost_lower (_hN : 0 ≤ N) (w : Word L r m) (P : H →₀ ℝ) (i : T.I) :
    exp (N * |T.obs w i - score L r P (T.y i)|) ≤ T.cost N w P := by
  have he (q : Bool) : T.expTerm N w (q,i) P ≤ T.cost N w P :=
    Finset.single_le_sum (f := fun j => T.expTerm N w j P) (fun _ _ => (exp_pos _).le)
      (Finset.mem_univ _)
  rcases le_total (T.obs w i) (score L r P (T.y i)) with h|h
  · simpa [expTerm,Sample.sign,abs_of_nonpos (sub_nonpos.mpr h)] using he true
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans (le_of_eq ?_) (he false)
    simp [expTerm,Sample.sign]; ring_nf

theorem part_inv (hN : 0 ≤ N) (P : H →₀ ℝ) (w : Word L r m)
    (hw : ∀ i, |T.obs w i - score L r P (T.y i)| ≤ ε) :
    (T.part N m P)⁻¹ ≤ (2*Fintype.card T.I:ℝ) * exp (N*ε) := by
  have h := Finset.single_le_sum (f := fun w : Word L r m => (T.cost N w P)⁻¹)
    (fun q _ => (inv_pos.mpr (T.cost_pos N q P)).le) (Finset.mem_univ w)
  have he := (inv_le_inv₀ (T.part_pos N m P) (inv_pos.mpr (T.cost_pos N w P))).mpr h
  rw [inv_inv] at he
  have hh (j : Bool × T.I) : T.expTerm N w j P ≤ exp (N*ε) := by
    apply exp_le_exp.mpr
    rw [mul_comm (Sample.sign _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hN
    refine (le_abs_self _).trans ?_
    rw [abs_mul,Sample.sign_abs,one_mul,abs_sub_comm]
    exact hw _
  exact he.trans ((Finset.sum_le_sum (fun j _ => hh j)).trans (le_of_eq (by simp)))

structure Good (N ε : ℝ) (m : ℕ) : Prop where
  pos : 0 ≤ N
  size : (0:ℝ) < m
  tests : 2*(Fintype.card T.I:ℝ) ≤ exp (m*ε^2/4)
  tail : (Fintype.card (Word L r m):ℝ) * ((2*Fintype.card T.I:ℝ) * exp (-(N*ε))) ≤ ε

theorem predict (hr : 1 ≤ r) (hε : 0 < ε) (hε' : ε ≤ 1) (hg : T.Good N ε m)
    {P : H →₀ ℝ} (hp : IsProb P) (i : T.I) :
    |(∑ w : Word L r m, T.prob N w P * T.obs w i) - score L r P (T.y i)| ≤ 3*ε := by
  obtain ⟨w,hw⟩ := T.witness hr hε hε' hg.size hg.tests hp
  let a := score L r P (T.y i)
  let b := (2*Fintype.card T.I:ℝ) * exp (-(N*ε))
  have h (q : Word L r m) : |T.prob N q P * (T.obs q i - a)| ≤ T.prob N q P * (2*ε) + b := by
    rw [abs_mul,abs_of_pos (T.prob_pos _ _ _)]
    by_cases he : |T.obs q i-a| ≤ 2*ε
    · exact (mul_le_mul_of_nonneg_left he (T.prob_pos _ _ _).le).trans
        (le_add_of_nonneg_right (by unfold b; positivity))
    have he' : exp (N*(2*ε)) ≤ T.cost N q P :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge he) hg.pos)).trans
        (T.cost_lower hg.pos q P i)
    have hx : |T.obs q i-a| ≤ 1 := by
      have ha : 0 ≤ a := score_nonneg hp _
      have ha' : a ≤ 1 := score_le_one hp _
      rw [abs_le]
      constructor <;> linarith [(T.obs_range q i).1,(T.obs_range q i).2]
    refine (mul_le_of_le_one_right (T.prob_pos _ _ _).le hx).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (T.prob_pos _ _ _).le (by positivity)))
    refine (mul_le_mul ((inv_le_inv₀ (T.cost_pos _ _ _) (exp_pos _)).mpr he')
      (T.part_inv hg.pos P w hw) (inv_pos.mpr (T.part_pos _ _ _)).le (by positivity)).trans ?_
    rw [mul_left_comm,← exp_neg,← exp_add,show -(N*(2*ε))+N*ε = -(N*ε) by ring]
  have he := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (fun q _ => h q))
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,T.prob_sum,
    one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he.trans ((add_le_add le_rfl hg.tail).trans (le_of_eq (by ring)))

end Bost.An.Ch.Tests
