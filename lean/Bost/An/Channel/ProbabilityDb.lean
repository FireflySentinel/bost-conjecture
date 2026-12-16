import Bost.An.Channel.Relative

/-! # A polynomial bound, independent of the number of strings -/
noncomputable section
namespace Bost.An.Ch.Tests
variable {H : Type} [Group H] {r : ℕ} {L : WordLen H} {r' : ℝ} (T : Tests L r r')

theorem prob_db (hr : 1 ≤ r) : ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ (B N : ℝ), 1 ≤ B → 0 ≤ N → N ≤ B →
    ∀ (m : ℕ) (w : Word L r m), Db 3 (C*B^e) (T.prob N w) (T.prob N w) := by
  obtain ⟨K,k,hK,h⟩ := Db.inv (H := H) 3
  have hK' : 0 < K := by linarith
  refine ⟨2^3*(K*(K*K^k)),3*k+3*k*k,by positivity,?_⟩
  intro B N hB hN hn m w
  have hB' : 0 < B := by linarith
  have hi (q : Word L r m) := Rel.sum (true,T.idx 1) (fun j => T.exp_rel hr hN q j 1 1)
  have hc (q : Word L r m) : Db 3 (B^3) (T.cost N q) (T.cost N q) := by
    apply Db.sum (f := T.expTerm N q) (g := T.expTerm N q) (fun j => (T.exp_rel hr hN q j 1 1).sm)
    intro j
    exact Db.expLin (Sm_score _) (dscore L r (T.y j.2)) (abs_dscore_le_one _)
      (fun g h P => Dd_score _ g h P) hB
      (show |Sample.sign j.1*N| ≤ B by rw [abs_mul,Sample.sign_abs,one_mul,abs_of_nonneg hN]; exact hn)
      (T.obs q j.2) 3
  have hd (q : Word L r m) := h _ _ (one_le_pow₀ hB) (hi q).sm (T.cost_pos N q) (hc q)
  have hp : Db 3 (K * (B^3)^k) (T.part N m) (T.part N m) :=
    Db.sum (fun q => (hi q).inv.sm) hd
  have hm := Rel.sum w (fun q => (hi q).inv)
  have hz := h _ _ (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (one_le_pow₀ hB)))
    hm.sm (T.part_pos N m) hp
  have hh := Db.mul (by positivity) (by positivity) (fun P _ => (hi w).inv.pos P |>.le)
    (fun P _ => hm.inv.pos P |>.le) (hi w).inv.sm hm.inv.sm (hd w) hz
  refine hh.weaken fun P _ => le_of_eq ?_
  simp only [prob,part,cost,pow_add,pow_mul,mul_pow]
  ring

end Bost.An.Ch.Tests
