import Bost.An.Channel.Summary

/-! # Transfer estimates for the two families of labels -/
noncomputable section
namespace Bost.An.Ch.Summary
open Tests
variable {H : Type} [Group H] {r m : ℕ} {L : WordLen H} {r' N ε : ℝ}
  (S : Summary L r r' N ε m)

theorem finsum_bound {g : Lab L r m → ℝ} {B : ℝ} (hb : 0 ≤ B) (_hg : ∀ l, 0 ≤ g l)
    (hh : ∀ U : Finset H, ∑ l ∈ box L r m U, g l ≤ B) : ∑ᶠ l, g l ≤ B := by
  classical
  by_cases h : (Function.support g).Finite
  · let U := h.toFinset.image Prod.fst
    rw [finsum_eq_sum_of_support_subset _ (s := box L r m U)]
    · exact hh U
    · intro l hl
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨l,h.mem_toFinset.mpr hl,rfl⟩,Finset.mem_univ _⟩
  · rw [finsum_of_infinite_support h]; exact hb

theorem rel_mul {a a' w w' c : ℝ} (ha : 0 ≤ a) (hw : 0 < w) (hh : |w'| ≤ c*w) :
    (a'*w+a*w')^2 / (a*w) ≤ (2*(a'^2/a) + 2*c^2*a)*w := by
  rcases ha.eq_or_lt with h|h
  · subst a; simp
  have hx : w'^2 ≤ (c*w)^2 := sq_le_sq.mpr (hh.trans (le_abs_self _))
  rw [div_le_iff₀ (mul_pos h hw)]
  calc
    _ ≤ 2*(a'*w)^2 + 2*(a*w')^2 := by nlinarith [sq_nonneg (a'*w-a*w')]
    _ ≤ 2*(a'*w)^2 + 2*a^2*(c*w)^2 := by
      rw [mul_pow a w',← mul_assoc]; gcongr
    _ = _ := by field_simp

def FI (P : H →₀ ℝ) (g h : H) (l : Lab L r m) :=
  (Dd (jump g h) (fun P => S.Y P l) P)^2 / S.Y P l

theorem FI_sum (P : H →₀ ℝ) (g h z : H) :
    ∑ w, S.FI P g h (z,some w) ≤
      2*((Dd (jump g h) (fun P => S.D P z) P)^2/S.D P z) +
      2*(2*(N*((L.len (g⁻¹*h):ℝ)/r)))^2*S.D P z := by
  let c := 2*(N*((L.len (g⁻¹*h):ℝ)/r))
  have hr (w : Word L r m) : |Dd (jump g h) (S.W z w) P| ≤ c*S.W z w P := by
    have he := (S.T.prob_rel S.hr S.prec.pos w (z⁻¹*g) (z⁻¹*h)).bound (tr z⁻¹ P)
    unfold W
    rw [Dd_tr,tr_jump]
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,c] using he
  conv_rhs => rw [← mul_one (_+_),← S.wsum P z,Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  unfold FI
  simp only [Y]
  rw [Dd_mul (S.smD z) (S.smW z w)]
  exact rel_mul (S.dnn _ _) (S.wpos _ _ _) (hr w)

theorem fisher {P : H →₀ ℝ} (hp : IsProb P) (g h : H) :
    ∑ᶠ l, S.FI P g h l ≤ 32*(S.cuts.C+N^2)*((L.len (g⁻¹*h):ℝ)/r)^2 := by
  have hC := S.cuts.nn
  refine finsum_bound (by positivity) (fun l => div_nonneg (sq_nonneg _) (S.nn P l)) ?_
  intro U
  have ha : ∑ z ∈ U, S.FI P g h (z,none) ≤
      8*(S.cuts.C+N^2)*((L.len (g⁻¹*h):ℝ)/r)^2 :=
    sel_fisher S.hr S.cuts.ha (by norm_num) hC S.cuts.da S.prec.pos
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by norm_num) S.prec.pos))
      S.prec.edge hp g h U
  have hd : ∑ z ∈ U, (Dd (jump g h) (fun P => S.D P z) P)^2/S.D P z ≤
      8*(S.cuts.C+N^2)*((L.len (g⁻¹*h):ℝ)/r)^2 :=
    sel_fisher S.hr S.cuts.hd (by norm_num) hC S.cuts.dd S.prec.pos
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by norm_num) S.prec.pos))
      S.prec.edge hp g h U
  rw [box,Finset.sum_product]
  simp only [Fintype.sum_option,Finset.sum_add_distrib]
  have he := Finset.sum_le_sum (s := U) (fun z _ => S.FI_sum P g h z)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at he
  have hh := mul_le_of_le_one_right
    (by positivity : 0 ≤ 2*(2*(N*((L.len (g⁻¹*h):ℝ)/r)))^2) (S.dmass P U)
  linarith [mul_nonneg hC (sq_nonneg ((L.len (g⁻¹*h):ℝ)/r))]

end Bost.An.Ch.Summary
