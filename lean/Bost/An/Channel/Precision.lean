import Bost.An.Channel.ProbabilityDb

/-! # The string length and exponential parameter -/
open Real
noncomputable section
namespace Bost.An.Ch
variable {H : Type} [Group H] {r : ℕ} {L : WordLen H} {r' N ε t γ : ℝ}

structure Precision (T : Tests L r r') (N ε : ℝ) (m : ℕ)  : Prop extends T.Good N ε m where
  selector : (1+(ballF L (4*r)).card)*exp (-(N*ε)) ≤ ε
  edge : (ballF L (4*r)).card*exp (N*(-0.04)) ≤ 1

def rate (γ : ℝ) := 32*γ^2

theorem double {x a : ℝ} (hx : 1 ≤ x) (ha : a ≤ exp x) : 2*a ≤ exp (2*x) := by
  rw [two_mul x,exp_add]
  exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans
    (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp x]) (exp_pos _).le)

theorem precision (T : Tests L r r') (hγ : 1 ≤ γ) (hr : 1 ≤ r)
    (hL : ∀ k, k ≤ 22*r → ((ballF L k).card : ℝ) ≤ exp (γ*r))
    (ht : 1 ≤ t) (hc : (Fintype.card T.I : ℝ) ≤ exp (γ*t))
    (hε : 0 < ε) (hε' : ε ≤ 1/1000) :
    ∃ m, Precision T (rate γ*r*t*ε⁻¹^4) ε m := by
  let u := ε⁻¹
  let m := ⌈8*γ*t*u^2⌉₊
  let A := γ^2*r*t*u^2
  let N := rate γ*r*t*u^4
  have hu : 1 ≤ u := (one_le_inv₀ hε).mpr (by linarith)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hg : 0 < γ := by linarith
  have ht' : 0 < t := by linarith
  have hm : 8*γ*t*u^2 ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 9*γ*t*u^2 := by
    have h := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hγ ht) (one_le_pow₀ hu (n := 2))
    have he : (m:ℝ) < 8*γ*t*u^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hgt := one_le_mul_of_one_le_of_one_le hγ ht
  have hgr := one_le_mul_of_one_le_of_one_le hγ hr'
  have hus : 1 ≤ u^2 := one_le_pow₀ hu
  have ha : γ*t ≤ A := by
    unfold A
    convert le_mul_of_one_le_right (by positivity : 0 ≤ γ*t)
      (one_le_mul_of_one_le_of_one_le hgr hus) using 1
    ring
  have hb : γ*r ≤ A := by
    unfold A
    convert le_mul_of_one_le_right (by positivity : 0 ≤ γ*r)
      (one_le_mul_of_one_le_of_one_le hgt hus) using 1
    ring
  have hu' : u ≤ A := by
    unfold A
    have h := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hgt hgr) hu
    convert le_mul_of_one_le_right (by positivity : 0 ≤ u) h using 1
    ring
  have hA : 0 ≤ A := by linarith
  have hN : N*ε ≥ 32*A := by
    have he : N*ε = 32*A*u := by unfold N rate A u; field_simp
    rw [he]; exact le_mul_of_one_le_right (by positivity) hu
  have hN' : 0 ≤ N := by unfold N rate; positivity
  have hl : exp (-u) ≤ ε := by
    rw [exp_neg,← inv_inv ε]
    exact (inv_le_inv₀ (exp_pos _) (inv_pos.mpr hε)).mpr (by unfold u; linarith [add_one_le_exp ε⁻¹])
  have hc' := double hgt hc
  have hball (k : ℕ) (hk : k ≤ 22*r) : (1+(ballF L k).card:ℝ) ≤ exp (2*(γ*r)) := by
    have he : 1 ≤ exp (γ*r) := by linarith [add_one_le_exp (γ*r:ℝ)]
    exact le_trans (by linarith [hL k hk] : (1+(ballF L k).card:ℝ) ≤ 2*exp (γ*r)) (double hgr le_rfl)
  have hw : (Fintype.card (Tests.Word L r m):ℝ) ≤ exp (18*A) := by
    simp only [Tests.Word,Tests.Letter,Fintype.card_fun,Fintype.card_option,Fintype.card_coe,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    rw [add_comm]
    refine (pow_le_pow_left₀ (by positivity) (hball _ (by omega)) m).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    unfold A
    linarith [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 2*(γ*r))]
  refine ⟨m,⟨⟨hN',lt_of_lt_of_le (by positivity) hm,?_,?_⟩,?_,?_⟩⟩
  · refine hc'.trans (exp_le_exp.mpr ?_)
    have he := mul_le_mul_of_nonneg_right hm (sq_nonneg ε)
    rw [show 8*γ*t*u^2*ε^2 = 8*γ*t by unfold u; field_simp] at he
    linarith
  · change _ * (_ * exp (-(N*ε))) ≤ ε
    refine (mul_le_mul hw (mul_le_mul_of_nonneg_right hc' (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add]
    exact le_trans (exp_le_exp.mpr (by linarith)) hl
  · change _ * exp (-(N*ε)) ≤ ε
    refine (mul_le_mul_of_nonneg_right (hball _ (by omega)) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact le_trans (exp_le_exp.mpr (by linarith)) hl
  · change _ * exp (N*(-0.04)) ≤ 1
    refine (mul_le_mul_of_nonneg_right (hL _ (by omega)) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    nlinarith

end Bost.An.Ch
