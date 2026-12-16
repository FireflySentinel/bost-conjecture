import Bost.An.Channel.Fisher

/-! # Third order bounds uniform in the number of strings -/
noncomputable section
namespace Bost.An.Ch.Summary
open Tests
variable {H : Type} [Group H] {r m : ℕ} {L : WordLen H} {r' N ε : ℝ}

def Higher (S : Summary L r r' N ε m) (B : ℝ) := ∀ P, IsProb P → ∀ js : List (H × H),
    js.length ≤ 3 → ∑ᶠ o, |dirD S.Y (js.map fun j => jump j.1 j.2) P o| ≤ B

theorem higher_mono {S : Summary L r r' N ε m} {B C : ℝ} (h : S.Higher B)
    (hbc : B ≤ C) : S.Higher C := fun P hp js hj => (h P hp js hj).trans hbc

theorem higher (c : Cuts) (T : Tests L r r') (hr : 1 ≤ r) :
    ∃ (K : ℝ) (k : ℕ), 0 ≤ K ∧ ∀ (B N ε : ℝ) (m : ℕ), 1 ≤ B → N ≤ B →
    ∀ (he : 0 < ε) (he' : ε ≤ 1/1000) (hp : Precision T N ε m),
    Higher ⟨c,T,hr,he,he',hp⟩ (K*B^k) := by
  obtain ⟨A,a,hA,ha⟩ := sel_db L hr c.ha (by norm_num) (θ := 0.8) (by norm_num) 3
  obtain ⟨D,d,hD,hd⟩ := sel_db L hr c.hd (by norm_num) (θ := 0.66) (by norm_num) 3
  obtain ⟨W,w,hW,hw⟩ := T.prob_db hr
  let R := 1 + ((ballF L (4*r)).card:ℝ)
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨(A + 2^3*D*W)*R,a+(d+w),by positivity,?_⟩
  intro B N ε m hB hn he he' hp P hP js hj
  let S : Summary L r r' N ε m := ⟨c,T,hr,he,he',hp⟩
  let g := fun o => |dirD S.Y (js.map fun j => jump j.1 j.2) P o|
  let C := 2^3*(D*B^d*(W*B^w))
  have hB' := zero_le_one.trans hB
  have hC : 0 ≤ C := by unfold C; positivity
  change ∑ᶠ o, g o ≤ _
  refine finsum_bound (by positivity) (fun _ => abs_nonneg _) ?_
  intro U
  have h₁ (x : H) : g (x,none) ≤ A*B^a*selρ L r c.a N 0.8 P x :=
    dirD_le (Y := S.Y) (x,none) (ha B N hB hp.pos hn x) js hj P hP
  have h₂ (x : H) (q : Word L r m) : g (x,some q) ≤
      C * (selρ L r c.d N 0.66 P x * S.W x q P) := by
    have hh := Db.mul (by positivity) (by positivity)
      (fun P _ => selρ_nonneg L hr c.hd (N := N) (θ := 0.66) (by norm_num) P x)
      (fun P _ => (S.wpos P x q).le) (S.smD x) (S.smW x q) (hd B N hB hp.pos hn x)
      ((hw B N hB hp.pos hn m q).tr x⁻¹)
    exact dirD_le (Y := S.Y) (x,some q) hh js hj P hP
  have h₃ (x : H) : ∑ q, g (x,some q) ≤ C*selρ L r c.d N 0.66 P x := by
    refine (Finset.sum_le_sum (fun q _ => h₂ x q)).trans ?_
    rw [← Finset.mul_sum,← Finset.mul_sum,S.wsum,mul_one]
  rw [box,Finset.sum_product]
  simp only [Fintype.sum_option,Finset.sum_add_distrib]
  refine (add_le_add (Finset.sum_le_sum (fun x _ => h₁ x))
    (Finset.sum_le_sum (fun x _ => h₃ x))).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have hs := sum_selρ_le L hr c.ha (by norm_num) (θ := 0.8) (by norm_num) hp.pos hP U
  have ht := sum_selρ_le L hr c.hd (by norm_num) (θ := 0.66) (by norm_num) hp.pos hP U
  refine (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
    (mul_le_mul_of_nonneg_left ht hC)).trans ?_
  change A*B^a*R+C*R ≤ _
  have h₄ := pow_le_pow_right₀ hB (show a ≤ a+(d+w) by omega)
  have h₅ := pow_le_pow_right₀ hB (show d+w ≤ a+(d+w) by omega)
  unfold C
  linarith [mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ A*R),
    mul_le_mul_of_nonneg_left (show B^d*B^w ≤ B^(a+(d+w)) by rw [← pow_add]; exact h₅)
      (by positivity : 0 ≤ 2^3*D*W*R)]

end Bost.An.Ch.Summary
