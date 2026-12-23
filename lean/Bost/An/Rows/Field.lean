module

public import Bost.An.Rows.Entry

@[expose] public section

noncomputable section
open Filter
open scoped unitInterval
namespace Bost.An.Rows
open Kernel

variable {H : Type*} [Group H] {L : WordLen H} {γ ζ ρ C δ : ℝ} {N e n : ℕ}
  {v : ℤ → ℝ} {b : ℤ → H} {s u : ℝ}

theorem log_le (A : ConnEst L γ ζ ρ N C e n) (hγ : 0 < γ)
    (hb : Tame b) (hv : Monotone v) {m : ℕ} (hl : len v 0 m ≤ 9) (τ : I) :
    (A.toConn.scale τ).logZ b 0 m v ≤ γ*n/10 := by
  simp only [len,zero_add] at hl
  have h : A.toConn.logZ b 0 m v ≤ γ*n/10 :=
    A.transport v b (v 0) (v m) hb hv (hv (by omega)) (by linarith)
  rw [Conn.scale_logZ]
  exact (mul_le_mul_of_nonneg_left h τ.2.1).trans
    (mul_le_of_le_one_left (by positivity) τ.2.2)

theorem move_eventually (γ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1000 * γ * n ≤ 1 / 9 * (n:ℝ)^(9/8:ℝ) * δ^2 := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop (9000 * γ / δ^2)] with n hn
  change 9000 * γ / δ^2 ≤ (n:ℝ)^(1/8:ℝ) at hn
  rw [div_le_iff₀ (by positivity)] at hn
  rw [show (9/8:ℝ) = 1/8+1 by norm_num,Real.rpow_add_of_nonneg (by positivity)
    (by norm_num) (by norm_num),Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) n)]

def Near (A : ConnEst L γ ζ ρ N C e n) (v : ℤ → ℝ) (b : ℤ → H) (s u δ : ℝ) :=
  0.72 < min (A.q v b s) (A.q v b u) ∧ ∀ h, |A.Yc v b s h - A.Yc v b u h| ≤ δ

theorem move_or_loss (A : ConnEst L γ ζ ρ N C e n)
    (hγ : 0 < γ) (hd : 0 < δ) (hn : 1000 * γ * n ≤ 1 / 9 * (n:ℝ)^(9/8:ℝ) * δ^2)
    (hb : Tame b) (hv : Monotone v) (h₀ : s+2 ≤ u) (h₁ : u ≤ s+9) :
    Near A v b s u δ ∨
    (∫ w in s..u, A.toConn.theta v b w) ≤ -(999*γ*n) := by
  by_cases h : min (A.q v b s) (A.q v b u) ≤ 0.72
  · exact .inr (A.transport_bad v b s u hb hv h₀ h₁ h)
  by_cases he : ∀ i, |A.Yc v b s i - A.Yc v b u i| ≤ δ
  · exact .inl ⟨not_le.mp h,he⟩
  right
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hf : (fun j => (A.Yc v b s j - A.Yc v b u j)^2).support.Finite := by
    refine ((A.Yc_card v b s hb hv).1.union (A.Yc_card v b u hb hv).1).subset ?_
    intro j hj
    by_contra hh
    simp [Set.mem_union,Function.mem_support] at hh
    simp [Function.mem_support,hh.1,hh.2] at hj
  have hw : δ^2 ≤ ∑ᶠ j, (A.Yc v b s j - A.Yc v b u j)^2 := by
    refine le_trans ?_ (single_le_finsum i hf (fun j => sq_nonneg _))
    simpa using pow_le_pow_left₀ hd.le hi.le 2
  apply (A.transport_move v b s u hb hv h₀ h₁).trans
  linarith [hn.trans (mul_le_mul_of_nonneg_left hw (by positivity)),
    mul_nonneg hγ.le (Nat.cast_nonneg (α:=ℝ) n)]

open Classical in
def atom (c : H) : EFin H := ⟨fun h => if h = c then 1 else 0,
  fun h => by by_cases hh : h = c <;> simp [hh], by
    refine (Set.finite_singleton c).subset ?_
    intro i hi
    by_contra h
    simp [Function.mem_support,show i ≠ c from h] at hi,
  by rw [finsum_eq_single _ c]; · simp
     intro i hi; simp [hi]⟩

omit [Group H] in
@[simp] theorem atom_card (c : H) : (atom c).val.support.ncard = 1 := by
  classical
  have h : (atom c).val.support = {c} := by
    ext i
    by_cases hi : i = c <;> simp [Function.mem_support,atom,hi]
  simp [h]

def centre (A : ConnEst L γ ζ ρ N C e n) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ)
    (hb : Tame b) (hv : Monotone v) (c : H) : EFin H :=
  if h : 0.70 < A.q v b s then
    ⟨A.Yc v b s,fun i => A.Yc_nonneg v b s i hb hv,
      (A.Yc_card v b s hb hv).1,A.Yc_prob v b s hb hv h⟩
  else atom c

theorem centre_card (A : ConnEst L γ ζ ρ N C e n)
    (hb : Tame b) (hv : Monotone v) (c : H) :
    (centre A v b s hb hv c).val.support.ncard ≤ N+1 := by
  by_cases h : 0.70 < A.q v b s
  · erw [centre,dite_eq_left h]
    exact (A.Yc_card v b s hb hv).2.trans (Nat.le_succ _)
  · erw [centre,dite_eq_right h]
    simp

theorem centre_good (A : ConnEst L γ ζ ρ N C e n)
    (hb : Tame b) (hv : Monotone v) (c : H) (h : 0.70 < A.q v b s) :
    (centre A v b s hb hv c).val = A.Yc v b s := by
  erw [centre,dite_eq_left h]

omit [Group H] in
theorem dist_support {x y : EFin H} (hx : x.val.support.ncard ≤ N)
    (hy : y.val.support.ncard ≤ N) (hd : 0 < δ) (h : ∀ i, |x.val i - y.val i| ≤ δ) :
    dist1 x y ≤ 2*N*δ := by
  classical
  let U := x.finite_supp.toFinset ∪ y.finite_supp.toFinset
  have hc : U.card ≤ 2*N := by
    have h₁ : x.finite_supp.toFinset.card ≤ N := by rwa [← Set.ncard_eq_toFinset_card _ x.finite_supp]
    have h₂ : y.finite_supp.toFinset.card ≤ N := by rwa [← Set.ncard_eq_toFinset_card _ y.finite_supp]
    exact (Finset.card_union_le _ _).trans (by omega)
  rw [dist1_eq_sum x y U (fun i hi => by simp [U,hi]) (fun i hi => by simp [U,hi])]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hd.le

end Bost.An.Rows
