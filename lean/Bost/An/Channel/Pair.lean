import Bost.An.Channel.Summary

/-! # Concentration and the cross pairing -/
open MeasureTheory
noncomputable section
namespace Bost.An.Ch.Summary
open Tests
variable {H : Type} [Group H] {r m : ℕ} {L : WordLen H} {r' N ε : ℝ}
  (S : Summary L r r' N ε m) {P : H →₀ ℝ} {U : Finset H}

def pred (U : Finset H) (V : Lab L r m → ℝ) (x : H) :=
  ∑ z ∈ U, ∑ w, S.testK x z w * V (z,some w)

def massA (U : Finset H) (V : Lab L r m → ℝ) := ∑ x ∈ U, V (x,none)

theorem pair_eq {V : Lab L r m → ℝ} (ht : ∀ l ∉ box L r m U, V l = 0) :
    pair S.K V V = ∑ x ∈ U, V (x,none) * S.pred U V x := by
  let B := box L r m U
  let G := fun i j => S.cross i j * V i * V j
  have hh : ∑ i ∈ B, ∑ j ∈ B, G i j = ∑ x ∈ U, V (x,none) * S.pred U V x := by
    simp only [B,box,Finset.sum_product,Fintype.sum_option,G,cross,zero_mul,Finset.sum_const_zero,
      zero_add,add_zero,pred,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro w _
    ring
  have hg (i j : Lab L r m) : S.K i j * V i * V j = G i j / 2 + G j i / 2 := by
    unfold K G; ring
  unfold pair
  rw [finsum_eq_sum_of_support_subset _ (s := B)]
  · have he (i : Lab L r m) : ∑ᶠ j, S.K i j * V i * V j = ∑ j ∈ B, S.K i j * V i * V j :=
      finsum_eq_sum_of_support_subset _ fun j hj => Classical.byContradiction fun h =>
        hj (by dsimp only; rw [ht j h,mul_zero])
    simp_rw [he,hg,Finset.sum_add_distrib,← Finset.sum_div]
    rw [Finset.sum_comm (f := fun i j => G j i),hh]
    ring
  · intro l hl
    by_contra h
    exact hl (by simp [ht l h])

theorem block_pred (hp : IsProb P) (x z : H) (hx : L.len (z⁻¹*x) ≤ 4*r) :
    |(∑ w, S.testK x z w * S.Y P (z,some w)) -
      S.D P z * score L r P (z*S.T.y (S.T.idx (z⁻¹*x)))| ≤ S.D P z * (3*ε) := by
  have h := S.T.predict S.hr S.hε (by linarith [S.hε']) S.prec.toGood (isProb_tr hp z⁻¹)
    (S.T.idx (z⁻¹*x))
  rw [score_tr',inv_inv] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (S.dnn P z))
  conv_rhs => rw [← abs_of_nonneg (S.dnn P z),← abs_mul,mul_sub,Finset.mul_sum]
  congr 2
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [testK,ite_eq_left hx,Y,W]; ring

theorem pred_upper (hp : IsProb P) (U : Finset H) (x : H) :
    S.pred U (S.Y P) x ≤ score L r' P x + 3*ε := by
  let a := score L r' P x + 3*ε
  have ha : 0 ≤ a := add_nonneg (score_nonneg hp _) (mul_nonneg (by norm_num) S.hε.le)
  refine le_trans ?_ (mul_le_of_le_one_left ha (S.dmass P U))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases he : L.len (z⁻¹*x) ≤ 4*r
  · have hh := (abs_le.mp (S.block_pred hp x z he)).2
    have ht := mul_le_mul_of_nonneg_left (S.T.upper P hp x z he) (S.dnn P z)
    linarith
  · simp only [testK,ite_eq_right he,zero_mul,Finset.sum_const_zero]
    exact mul_nonneg (S.dnn P z) ha

theorem pred_lower (hp : IsProb P) (ht : ∀ x ∉ U, S.A P x = 0 ∧ S.D P x = 0)
    (x : H) (hx : S.A P x ≠ 0) :
    score L r P x - 5*ε ≤ S.pred U (S.Y P) x := by
  have hy := sel_pos_score S.hr S.cuts.ha (by norm_num) hx
  have hr : (0:ℝ) < r := by exact_mod_cast S.hr
  have hq := hy.trans_le (score_le_qmax hr P x)
  have hh := sel_D S.hr S.cuts.hd (by norm_num) (by norm_num) S.prec.pos S.hε S.hε'
    S.prec.selector hp (by linarith) (T := U) (fun z hz => (ht z hz).2) x
  have hl (z : H) : S.D P z * min (score L r P z) (score L r P x) ≤
      (∑ w, S.testK x z w * S.Y P (z,some w)) + S.D P z * (3*ε) := by
    by_cases hd : S.D P z = 0
    · simp [Y,hd]
    have hz := sel_pos_score S.hr S.cuts.hd (by norm_num) hd
    have he : L.len (z⁻¹*x) ≤ 4*r := by exact_mod_cast
      (centres_close hr hp (y := z) (z := x) (by linarith) (by linarith))
    have h := (abs_le.mp (S.block_pred hp x z he)).1
    exact (mul_le_mul_of_nonneg_left (S.T.lower P hp x z he) (S.dnn P z)).trans (by linarith)
  have he := Finset.sum_le_sum (s := U) (fun z _ => hl z)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at he
  have hm := mul_le_of_le_one_left (by linarith [S.hε] : 0 ≤ 3*ε) (S.dmass P U)
  change score L r P x - 2 * ε ≤ ∑ z ∈ U, S.D P z * min (score L r P z) (score L r P x) at hh
  unfold pred; linarith

theorem own_lower (hp : IsProb P) (ht : ∀ x ∉ U, S.A P x = 0 ∧ S.D P x = 0) :
    phi L r P - 8*ε + 0.8 * massA U (S.Y P) ≤ pair S.K (S.Y P) (S.Y P) := by
  have hh := sel_A S.hr S.cuts.ha (by norm_num) (by norm_num) S.prec.pos S.hε S.prec.selector
    hp (T := U) (fun z hz => (ht z hz).1)
  have he (x : H) : S.A P x * (score L r P x - 0.8) ≤
      S.A P x * S.pred U (S.Y P) x + S.A P x * (5*ε) - 0.8*S.A P x := by
    by_cases hx : S.A P x = 0
    · simp [hx]
    linarith [mul_le_mul_of_nonneg_left (S.pred_lower hp ht x hx) (S.ann P x)]
  have hl := Finset.sum_le_sum (s := U) (fun x _ => he x)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at hl
  have hm := mul_le_of_le_one_left (by linarith [S.hε] : 0 ≤ 5*ε) (S.amass P U)
  rw [S.pair_eq (S.outside ht)]
  change phi L r P - 3*ε ≤ ∑ x ∈ U, S.A P x * (score L r P x - 0.8) at hh
  simp only [massA,Y]
  linarith

end Bost.An.Ch.Summary
