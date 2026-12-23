module

public import Bost.IdemFix

@[expose] public section

noncomputable section

namespace Bost.LocallyCompact

variable {A : Type*} [NormedRing A] [CompleteSpace A]

def finiteCorrection (a : A) (b : ℕ) : A :=
  a + (a + a - 1) * ∑ n ∈ Finset.range (b+1), tc n • (a-a*a)^n

private theorem norm_hT_tail {y : A} (h : 4 * ‖y‖ < 1) (m : ℕ) :
    ‖hT y - ∑ n ∈ Finset.range m, tc n • y ^ n‖ ≤
      (4*‖y‖)^m / (1-4*‖y‖) := by
  let r := 4 * ‖y‖
  let f (n : ℕ) := tc n • y ^ n
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (norm_nonneg _)
  have hr' : r < 1 := h
  have hs : Summable (fun n : ℕ => ‖f n‖) := summable_norm_tc (y := y) h
  have hs' : Summable f := hs.of_norm
  have hsTail : Summable (fun n : ℕ => ‖f (n+m)‖) :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖f n‖) m).mpr hs
  have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr hr'
  have hmajor : Summable (fun n : ℕ => r ^ n * r ^ m) := hg.mul_right _
  have hle (n : ℕ) : ‖f (n+m)‖ ≤ r ^ n * r ^ m := by
    rw [← pow_add]
    exact norm_tc_term_le y _
  have hprefix : hT y = (∑ n ∈ Finset.range m, f n) + ∑' n, f (n+m) :=
    (hs'.sum_add_tsum_nat_add m).symm
  change ‖hT y - ∑ n ∈ Finset.range m, f n‖ ≤ r ^ m / (1-r)
  rw [hprefix, add_comm, add_sub_cancel_right]
  refine (norm_tsum_le_tsum_norm hsTail).trans ((hsTail.tsum_le_tsum hle hmajor).trans_eq ?_)
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr hr', div_eq_mul_inv, mul_comm]

theorem norm_idemFix_sub_finiteCorrection {a : A} (h : 4*‖a-a*a‖ < 1) (b : ℕ) :
    ‖idemFix a - finiteCorrection a b‖ ≤
      (2*‖a‖+‖(1:A)‖) * ((4*‖a-a*a‖)^(b+1)/(1-4*‖a-a*a‖)) := by
  let y := a-a*a
  have hsum := norm_hT_tail (y := y) h (b+1)
  have he : idemFix a - finiteCorrection a b = (a+a-1)*(hT y-∑ n ∈ Finset.range (b+1), tc n • y^n) := by
    unfold idemFix finiteCorrection
    rw [mul_sub]
    abel
  rw [he]
  have hb : ‖a+a-1‖ ≤ 2*‖a‖+‖(1:A)‖ := by
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le a a).trans_eq (by ring)) le_rfl)
  exact (norm_mul_le _ _).trans (mul_le_mul hb hsum (norm_nonneg _) (by positivity))

omit [CompleteSpace A] in
theorem norm_defect_le_near_idempotent {a p : A} (hp : p*p = p) :
    ‖a-a*a‖ ≤ (1+‖a‖+‖p‖)*‖a-p‖ := by
  have he : a-a*a = (a-p) - (a*(a-p)+(a-p)*p) := by
    conv_rhs => rw [show (a-p) - (a*(a-p)+(a-p)*p) = a-a*a+(p*p-p) by noncomm_ring]
    rw [hp, sub_self, add_zero]
  rw [he]
  calc
    _ ≤ ‖a-p‖ + (‖a*(a-p)‖+‖(a-p)*p‖) := (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖a-p‖ + (‖a‖*‖a-p‖+‖a-p‖*‖p‖) := add_le_add le_rfl (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = _ := by ring

omit [CompleteSpace A] in
theorem line_defect_identity [NormedAlgebra ℝ A] (a b : A) (t : ℝ) :
    let w := (1-t) • a+t • b
    w-w*w = (1-t) • (a-a*a)+t • (b-b*b)+(t*(1-t)) • (a-b)^2 := by
  dsimp only
  simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm, smul_sub]
  module

omit [CompleteSpace A] in
theorem norm_line_defect_le [NormedAlgebra ℝ A] (a b : A) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let w := (1-t) • a+t • b
    ‖w-w*w‖ ≤ max ‖a-a*a‖ ‖b-b*b‖ + ‖a-b‖^2/4 := by
  dsimp only
  have he := line_defect_identity a b t
  dsimp only at he
  rw [he]
  have h1 := sub_nonneg.mpr ht.2
  have hprod : 0 ≤ t*(1-t) := mul_nonneg ht.1 h1
  have hquarter : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  let d := max ‖a-a*a‖ ‖b-b*b‖
  calc
    _ ≤ ‖(1-t) • (a-a*a)‖ + ‖t • (b-b*b)‖ + ‖(t*(1-t)) • (a-b)^2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (1-t)*d+t*d+(1/4)*‖a-b‖^2 := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg ht.1,
        abs_of_nonneg hprod]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1))
        (mul_le_mul hquarter (by simpa only [pow_two] using norm_mul_le (a-b) (a-b))
          (norm_nonneg _) (by norm_num))
    _ = _ := by change (1-t)*d+t*d+_ = d+_; ring

theorem correctedLine [NormedAlgebra ℝ A] (a b : A)
    (h : 4*(max ‖a-a*a‖ ‖b-b*b‖ + ‖a-b‖^2/4) < 1) :
    ∃ p : C(Set.Icc (0:ℝ) 1,A),
      (∀ t, p t*p t = p t) ∧
      p ⟨0, by norm_num⟩ = idemFix a ∧ p ⟨1, by norm_num⟩ = idemFix b := by
  let w := fun t : Set.Icc (0:ℝ) 1 => (1-t.val) • a+t.val • b
  have hw : Continuous w := by unfold w; fun_prop
  have hsmall (t : Set.Icc (0:ℝ) 1) : 4*‖w t-w t*w t‖ < 1 :=
    (mul_le_mul_of_nonneg_left (norm_line_defect_le a b t.property) (by norm_num)).trans_lt h
  refine ⟨⟨fun t => idemFix (w t), continuous_idemFix_comp hw hsmall⟩,
    fun t => idemFix_mul_self (hsmall t), ?_, ?_⟩
  · change idemFix ((1-(0:ℝ)) • a+(0:ℝ) • b) = _
    simp
  · change idemFix ((1-(1:ℝ)) • a+(1:ℝ) • b) = _
    simp

theorem correctedFamily_path [NormedAlgebra ℝ A]
    (E : C(Set.Icc (0:ℝ) 1,A)) (hE : ∀ t, 4*‖E t-E t*E t‖ < 1)
    {a v p : A} (hp : p*p = p)
    (hterminal : 4*(max ‖v-v*v‖ ‖a-a*a‖ + ‖v-a‖^2/4) < 1)
    (hcut : 4*(max ‖a-a*a‖ ‖E ⟨1,by norm_num⟩-E ⟨1,by norm_num⟩*E ⟨1,by norm_num⟩‖ +
      ‖a-E ⟨1,by norm_num⟩‖^2/4) < 1)
    (hflat : 4*(max ‖E ⟨0,by norm_num⟩-E ⟨0,by norm_num⟩*E ⟨0,by norm_num⟩‖ ‖p-p*p‖ +
      ‖E ⟨0,by norm_num⟩-p‖^2/4) < 1) :
    ∃ H : C(Set.Icc (0:ℝ) 1,A),
      (∀ t, H t*H t = H t) ∧ H ⟨0,by norm_num⟩ = idemFix v ∧ H ⟨1,by norm_num⟩ = p := by
  obtain ⟨P,hP,hP₀,hP₁⟩ := correctedLine v a hterminal
  obtain ⟨Q,hQ,hQ₀,hQ₁⟩ := correctedLine a (E ⟨1,by norm_num⟩) hcut
  obtain ⟨L,hL,hL₀,hL₁⟩ := correctedLine (E ⟨0,by norm_num⟩) p hflat
  have hp' : idemFix p = p := idemFix_of_idem hp
  let e₀ := E ⟨0,by norm_num⟩
  let e₁ := E ⟨1,by norm_num⟩
  let Idem := {x : A // x*x = x}
  let iv : Idem := ⟨idemFix v, hP₀ ▸ hP ⟨0,by norm_num⟩⟩
  let ia : Idem := ⟨idemFix a, hP₁ ▸ hP ⟨1,by norm_num⟩⟩
  let i₀ : Idem := ⟨idemFix e₀, idemFix_mul_self (hE ⟨0,by norm_num⟩)⟩
  let i₁ : Idem := ⟨idemFix e₁, idemFix_mul_self (hE ⟨1,by norm_num⟩)⟩
  let ip : Idem := ⟨p,hp⟩
  let P' : Path iv ia :=
    ⟨⟨fun t => ⟨P t,hP t⟩,P.continuous.subtype_mk _⟩,Subtype.ext hP₀,Subtype.ext hP₁⟩
  let Q' : Path ia i₁ :=
    ⟨⟨fun t => ⟨Q t,hQ t⟩,Q.continuous.subtype_mk _⟩,Subtype.ext hQ₀,Subtype.ext hQ₁⟩
  let L' : Path i₀ ip :=
    ⟨⟨fun t => ⟨L t,hL t⟩,L.continuous.subtype_mk _⟩,Subtype.ext hL₀,Subtype.ext (hL₁.trans hp')⟩
  have hc := continuous_idemFix_comp E.continuous hE
  let E' : Path i₀ i₁ :=
    ⟨⟨fun t => ⟨idemFix (E t),idemFix_mul_self (hE t)⟩,hc.subtype_mk _⟩,rfl,rfl⟩
  let H := ((P'.trans Q').trans E'.symm).trans L'
  exact ⟨⟨fun t => (H t).1,continuous_subtype_val.comp H.continuous⟩,
    fun t => (H t).2, congrArg Subtype.val H.source, congrArg Subtype.val H.target⟩

end Bost.LocallyCompact
