import Bost.An.Channel.Select

/-! # Uniform simultaneous approximation by a finite string of samples -/
noncomputable section
namespace Bost.An.Sample
open Real
variable {X I : Type} [Fintype I] {S : Finset X} {p : X → ℝ} {t : ℝ}

theorem moment (hp : ∀ x, 0 ≤ p x) (hs : ∑ x ∈ S, p x = 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (Y : X → ℝ) (hy : ∀ x, |Y x| ≤ 1)
    (hm : ∑ x ∈ S, p x * Y x = 0) :
    ∑ x ∈ S, p x * exp (t * Y x) ≤ exp (t^2) := by
  have h (x : X) : exp (t * Y x) ≤ (1+t^2) + t * Y x := by
    have he : |t*Y x| ≤ t := by
      rw [abs_mul,abs_of_nonneg ht]; exact mul_le_of_le_one_right ht (hy x)
    have he' := sq_le_sq.mpr (he.trans (le_abs_self _))
    linarith [(le_abs_self _).trans (abs_exp_sub_one_sub_id_le (he.trans ht'))]
  refine (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x))).trans ?_
  simp_rw [mul_add, mul_left_comm (p _) t (Y _),Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hm,hs]
  linarith [add_one_le_exp (t^2)]

theorem choose (hp : ∀ x, 0 ≤ p x) (hs : ∑ x ∈ S, p x = 1) (F : X → ℝ)
    (c : ℝ) (hc : ∑ x ∈ S, p x * F x ≤ c) : ∃ x, F x ≤ c := by
  by_contra! h
  have hh : ∃ x ∈ S, 0 < p x := by
    by_contra! he
    linarith [Finset.sum_nonpos he]
  obtain ⟨x,hx,hp'⟩ := hh
  have he := Finset.sum_lt_sum (s := S) (f := fun x => p x*c) (g := fun x => p x*F x)
    (fun i _ => mul_le_mul_of_nonneg_left (h i).le (hp i))
    ⟨x,hx,mul_lt_mul_of_pos_left (h x) hp'⟩
  rw [← Finset.sum_mul,hs,one_mul] at he
  exact he.not_ge hc

theorem word (hp : ∀ x, 0 ≤ p x) (hs : ∑ x ∈ S, p x = 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (Y : I → X → ℝ) (hy : ∀ i x, |Y i x| ≤ 1) (hm : ∀ i, ∑ x ∈ S, p x*Y i x = 0) (m : ℕ) :
    ∃ w : Fin m → X, ∑ i, exp (t * ∑ k, Y i (w k)) ≤
      Fintype.card I * exp ((m:ℝ)*t^2) := by
  induction m with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    let a := fun i => exp (t * ∑ k, Y i (w k))
    let F := fun x => ∑ i, a i * exp (t*Y i x)
    have h : ∑ x ∈ S, p x * F x ≤ (∑ i, a i) * exp (t^2) := by
      unfold F
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      simp_rw [mul_left_comm (p _) (a i),← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (moment hp hs ht ht' _ (hy i) (hm i)) (exp_pos _).le
    obtain ⟨x,hx⟩ := choose hp hs F _ h
    refine ⟨Fin.cons x w,?_⟩
    have he : ∑ i, exp (t * ∑ k, Y i ((Fin.cons x w : Fin (m+1) → X) k)) = F x := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Fin.sum_univ_succ,mul_add,exp_add,a,mul_comm]
    rw [he,Nat.cast_succ,add_mul,one_mul,exp_add,← mul_assoc]
    exact hx.trans (mul_le_mul_of_nonneg_right hw (exp_pos _).le)

def sign (q : Bool) : ℝ := if q then 1 else -1

theorem sign_abs (q : Bool) : |sign q| = 1 := by cases q <;> norm_num [sign]

theorem approx (hp : ∀ x, 0 ≤ p x) (hs : ∑ x ∈ S, p x = 1)
    (Y : I → X → ℝ) (a : I → ℝ) (hy : ∀ i x, Y i x ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hm : ∀ i, ∑ x ∈ S, p x*Y i x = a i)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (m : ℕ) (hm' : (0:ℝ) < m)
    (hc : 2*(Fintype.card I:ℝ) ≤ exp (m * ε^2/4)) :
    ∃ w : Fin m → X, ∀ i, |(∑ k, Y i (w k))/(m:ℝ) - a i| ≤ ε := by
  let Z := fun (i : Bool × I) x => sign i.1 * (Y i.2 x - a i.2)
  have hz (i : Bool × I) (x : X) : |Z i x| ≤ 1 := by
    unfold Z
    rw [abs_mul,sign_abs,one_mul,abs_le]
    constructor <;> linarith [(hy i.2 x).1,(hy i.2 x).2,(ha i.2).1,(ha i.2).2]
  have hh (i : Bool × I) : ∑ x ∈ S, p x * Z i x = 0 := by
    unfold Z
    simp_rw [mul_left_comm (p _) (sign i.1),← Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,
      hm,← Finset.sum_mul,hs,one_mul,sub_self,mul_zero]
  obtain ⟨w,hw⟩ := word hp hs (half_pos hε).le (by linarith) Z hz hh m
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hw
  refine ⟨w,fun i => ?_⟩
  have h (q : Bool) : sign q * ((∑ k, Y i (w k)) - (m:ℝ)*a i) ≤ (m:ℝ)*ε := by
    have he := (Finset.single_le_sum (f := fun j => exp (ε/2 * ∑ k, Z j (w k)))
      (fun j _ => (exp_pos _).le) (Finset.mem_univ (q,i))).trans
      (hw.trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le))
    rw [← exp_add,exp_le_exp] at he
    simp only [Z,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at he
    apply le_of_mul_le_mul_left _ (half_pos hε)
    linarith
  have h₁ := h true
  have h₂ := h false
  norm_num [sign] at h₁ h₂
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hm',div_le_iff₀ hm']
  constructor <;> linarith

end Bost.An.Sample
