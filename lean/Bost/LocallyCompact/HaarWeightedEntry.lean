module

public import Bost.LocallyCompact.HaarPathWeights
public import Bost.LocallyCompact.HaarDegreeBound
public import Bost.An.Ops.Minors

@[expose] public section

noncomputable section
open Bost.An Bost.An.Kernel

namespace Bost.LocallyCompact

theorem degreeWeighted_entry_le_of_degree (a : Gr ℝ) (m r₀ : ℕ) (I J : Finset ℤ)
    (hm : 0 < m) (hi : ∀ i ∈ I, i < 0) (hj : J ⊆ Finset.Ioo 0 (m:ℤ))
    {n ζ κ V V' D q gain B : ℝ} (hn : 1 ≤ n) (hζ : 0 < ζ) (hκ : 0 < κ) (hB : 0 ≤ B)
    (d : ℤ → ℝ) (hd : ∀ i ∈ I ∪ future m, 0 ≤ d i)
    (hpath : ∑ i ∈ I ∪ future m, d i ≤ V+D) (hfinal : V' ≤ D)
    (hq : q ≤ (κ/2)*(V+D)+gain) (hdeg : AtMost (m+r₀) a)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hdegreeFactor : ∀ k ≤ m+r₀,
      (1+(k:ℝ)/n)^((k:ℝ)/4) ≤ K₀^(m+1)*(1+(m:ℝ)/n)^((m:ℝ)/4))
    (hcoef : ∀ H ⊆ I ∪ future m,
      |a H| ≤ B*(ζ*n)^H.card*(1+(H.card:ℝ)/n)^((H.card:ℝ)/4)*(∏ i ∈ H, (1+d i))) :
    let C := 1+2/κ
    |entry a m I J| * ((ζ*n)^J.card/(ζ*n)^I.card)*Real.exp (κ*(V'-V))*Real.exp q ≤
      ((J.card+1:ℕ):ℝ)*(B*K₀*C^r₀)*((K₀*C*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*
        Real.exp ((2*κ)*D)*Real.exp gain := by
  classical
  dsimp only
  let C := 1+2/κ
  let r := ζ*n
  have hr : 0 < r := mul_pos hζ (zero_lt_one.trans_le hn)
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hcount : J.card ≤ m := by
    have h := Finset.card_le_card hj
    rw [Int.card_Ioo] at h
    omega
  by_cases hsmall : I.card+m-J.card ≤ m+r₀
  · have h₀ : (m:ℤ) ∉ J := fun h => lt_irrefl _ (Finset.mem_Ioo.mp (hj h)).2
    have hterm (K : Finset ℤ) (hk : K ∈ choices m J) :
        |a (I ∪ (future m \ K))| * (r^J.card/r^I.card)*Real.exp (κ*(V'-V))*Real.exp q ≤
          (B*K₀*C^r₀)*((K₀*C*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp ((2*κ)*D)*Real.exp gain := by
      let H := I ∪ (future m \ K)
      have hH : H ⊆ I ∪ future m := Finset.union_subset_union Finset.Subset.rfl Finset.sdiff_subset
      have h₁ : Disjoint I (future m) := Finset.disjoint_left.mpr fun j hI hF =>
        lt_asymm (hi j hI) (Finset.mem_Ioc.mp hF).1
      have hKF : K ⊆ future m := by
        refine (Finset.mem_powersetCard.mp hk).1.trans (Finset.insert_subset ?_ ?_)
        · exact Finset.mem_Ioc.mpr ⟨by omega,le_rfl⟩
        · exact fun j h => Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioo.mp (hj h)).1,(Finset.mem_Ioo.mp (hj h)).2.le⟩
      have hcard : H.card = I.card+m-J.card := by
        change (I ∪ (future m \ K)).card = _
        rw [Finset.card_union_of_disjoint (h₁.mono_right Finset.sdiff_subset),
          Finset.card_sdiff_of_subset hKF,future_card,(Finset.mem_powersetCard.mp hk).2]
        omega
      have hdegree : H.card ≤ m+r₀ := hcard.trans_le hsmall
      have hscale : r^H.card*(r^J.card/r^I.card) = r^m := by
        rw [← mul_div_assoc,← pow_add,show H.card+J.card = m+I.card by omega,pow_add]
        exact mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')
      have hp := transported_exponential_weight_with_gain H (I ∪ future m) hH d hd hκ hpath hfinal hq
      have hp' := hdegreeFactor H.card hdegree
      have hf (k : ℕ) : (1+(k:ℝ)/n)^((k:ℝ)/4) ≥ 0 := by positivity
      calc
        _ ≤ (B*r^H.card*(1+(H.card:ℝ)/n)^((H.card:ℝ)/4)*(∏ i ∈ H, (1+d i))) *
              (r^J.card/r^I.card)*Real.exp (κ*(V'-V))*Real.exp q := by
            gcongr
            exact hcoef H hH
        _ = B*r^m*(1+(H.card:ℝ)/n)^((H.card:ℝ)/4) *
              ((∏ i ∈ H, (1+d i)) * Real.exp (κ*(V'-V))*Real.exp q) := by
            rw [← hscale]
            ring
        _ ≤ B*r^m*(K₀^(m+1)*(1+(m:ℝ)/n)^((m:ℝ)/4)) *
              (C^(m+r₀)*Real.exp ((2*κ)*D)*Real.exp gain) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hp' (by positivity)) ?_ ?_ (by positivity)
            · exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ hC hdegree) (Real.exp_nonneg _)) (Real.exp_nonneg _))
            · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i hi => by linarith [hd i (hH hi)])
                (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = _ := by
            rw [show (m:ℝ)/4 = (1/4:ℝ)*(m:ℝ) by ring,Real.rpow_mul (by positivity),Real.rpow_natCast,
              pow_succ K₀,pow_add C m r₀]
            simp only [mul_pow]
            dsimp only [r]
            simp only [mul_pow]
            ring
    have hh := entry_le a m I hj hm hi
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (show 0 ≤ r^J.card/r^I.card by positivity))
      (Real.exp_nonneg (κ*(V'-V)))) (Real.exp_nonneg q)
    refine h.trans ?_
    simp only [Finset.sum_mul]
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const,choices_card m h₀,nsmul_eq_mul]
    ring
  · have hz := hdeg.entry_zero m hi (by omega : m+r₀+J.card < I.card+m)
    rw [hz,abs_zero,zero_mul,zero_mul,zero_mul]
    positivity

theorem degreeWeighted_entry_le (a : Gr ℝ) (m : ℕ) (I J : Finset ℤ)
    (hm : 0 < m) (hi : ∀ i ∈ I, i < 0) (hj : J ⊆ Finset.Ioo 0 (m:ℤ))
    {n ζ κ V V' D q gain B : ℝ} (hn : 1 ≤ n) (hζ : 0 < ζ) (hκ : 0 < κ) (hB : 0 ≤ B)
    (d : ℤ → ℝ) (hd : ∀ i, i ∈ I ∪ future m → 0 ≤ d i)
    (hpath : ∑ i ∈ I ∪ future m, d i ≤ V+D) (hfinal : V' ≤ D)
    (hq : q ≤ (κ/2)*(V+D)+gain) (hdeg : AtMost (m+3) a)
    (hcoef : ∀ H ⊆ I ∪ future m,
      |a H| ≤ B*(ζ*n)^H.card*(1+(H.card:ℝ)/n)^((H.card:ℝ)/4)*(∏ i ∈ H, (1+d i))) :
    let C := 1+2/κ
    |entry a m I J| * ((ζ*n)^J.card/(ζ*n)^I.card)*Real.exp (κ*(V'-V))*Real.exp q ≤
      ((J.card+1:ℕ):ℝ)*(B*8*C^3)*((8*C*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*
        Real.exp ((2*κ)*D)*Real.exp gain :=
  degreeWeighted_entry_le_of_degree a m 3 I J hm hi hj hn hζ hκ hB d hd hpath hfinal hq hdeg
    (by norm_num) (fun _ hk => degree_factor_le hn hk) hcoef

theorem degreeWeighted_row_le (a : Gr ℝ) (m : ℕ) (I : Finset ℤ)
    (hm : 0 < m) (hi : ∀ i ∈ I, i < 0)
    {n ζ κ V V' D q gain B : ℝ} (hn : 1 ≤ n) (hζ : 0 < ζ) (hκ : 0 < κ) (hB : 0 ≤ B)
    (d : ℤ → ℝ) (hd : ∀ i ∈ I ∪ future m, 0 ≤ d i)
    (hpath : ∑ i ∈ I ∪ future m, d i ≤ V+D) (hfinal : V' ≤ D)
    (hq : q ≤ (κ/2)*(V+D)+gain) (hdeg : AtMost (m+3) a)
    (hcoef : ∀ H ⊆ I ∪ future m,
      |a H| ≤ B*(ζ*n)^H.card*(1+(H.card:ℝ)/n)^((H.card:ℝ)/4)*(∏ i ∈ H, (1+d i))) :
    let C := 1+2/κ
    (∑ J ∈ (Finset.Ioo 0 (m:ℤ)).powerset,
      |entry a m I J| * ((ζ*n)^J.card/(ζ*n)^I.card)*Real.exp (κ*(V'-V))*Real.exp q) ≤
      (B*8*C^3)*((32*C*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp ((2*κ)*D)*Real.exp gain := by
  classical
  dsimp only
  let C := 1+2/κ
  let P := (B*8*C^3)*((8*C*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp ((2*κ)*D)*Real.exp gain
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hcard : (Finset.Ioo 0 (m:ℤ)).card ≤ m := by rw [Int.card_Ioo]; omega
  have hbound (J : Finset ℤ) (hj : J ∈ (Finset.Ioo 0 (m:ℤ)).powerset) :
      |entry a m I J| * ((ζ*n)^J.card/(ζ*n)^I.card)*Real.exp (κ*(V'-V))*Real.exp q ≤ (2:ℝ)^m*P := by
    have hJ := Finset.mem_powerset.mp hj
    have hc := (Finset.card_le_card hJ).trans hcard
    have h : ((J.card+1:ℕ):ℝ) ≤ 2^m := by exact_mod_cast (show J.card+1 ≤ 2^m by
      have := Nat.lt_two_pow_self (n := m); omega)
    refine (degreeWeighted_entry_le a m I J hm hi hJ hn hζ hκ hB d hd hpath hfinal hq hdeg hcoef).trans ?_
    calc
      _ = ((J.card+1:ℕ):ℝ)*P := by dsimp only [P,C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h hP
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_two]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcard)
    (show 0 ≤ (2:ℝ)^m*P by positivity)).trans_eq ?_
  dsimp only [P,C]
  simp only [mul_pow]
  rw [show (32:ℝ) = 2*2*8 by norm_num,mul_pow,mul_pow]
  ring

end Bost.LocallyCompact
