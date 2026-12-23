module

public import Bost.An.Scalar.Product
public import Bost.LocallyCompact.HaarDegreeBound

@[expose] public section

noncomputable section
open Bost.An Bost.An.Gr

namespace Bost.LocallyCompact

def haarExteriorWeight (n c : ℝ) (d : ℤ → ℝ) (I : Finset ℤ) : ℝ :=
  (c*n)^I.card*(1+(I.card:ℝ)/n)^((I.card:ℝ)/4)*(∏ j ∈ I, (1+d j))

theorem haarExteriorWeight_nonneg {n c : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c)
    (d : ℤ → ℝ) (hd : ∀ j, 0 ≤ d j) (I : Finset ℤ) : 0 ≤ haarExteriorWeight n c d I := by
  unfold haarExteriorWeight
  exact mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hc hn) _) (Real.rpow_nonneg (by positivity) _))
    (Finset.prod_nonneg fun j _ => by linarith [hd j])

theorem haarExteriorWeight_scale (n c e : ℝ) (d : ℤ → ℝ) (I : Finset ℤ) :
    haarExteriorWeight n (e*c) d I = e^I.card*haarExteriorWeight n c d I := by
  unfold haarExteriorWeight
  rw [mul_assoc e c n,mul_pow]
  ring

theorem haarExteriorWeight_mul_le {n c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (d : ℤ → ℝ) (hd : ∀ j, 0 ≤ d j) {I J : Finset ℤ} (hJ : J ⊆ I) :
    haarExteriorWeight n c d J*haarExteriorWeight n c d (I \ J) ≤ haarExteriorWeight n c d I := by
  have hbase (S : Finset ℤ) (hS : S ⊆ I) :
      (1+(S.card:ℝ)/n)^((S.card:ℝ)/4) ≤ (1+(I.card:ℝ)/n)^((S.card:ℝ)/4) := by
    have hcard : (S.card:ℝ) ≤ I.card := by exact_mod_cast Finset.card_le_card hS
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right hcard hn.le) 1) (by positivity)
  have hcard : J.card+(I \ J).card = I.card := by rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hJ
  have hreal : (J.card:ℝ)/4+((I \ J).card:ℝ)/4 = (I.card:ℝ)/4 := by
    rw [← add_div,← Nat.cast_add,hcard]
  unfold haarExteriorWeight
  calc
    _ ≤ ((c*n)^J.card*(1+(I.card:ℝ)/n)^((J.card:ℝ)/4)*(∏ j ∈ J, (1+d j))) *
        ((c*n)^(I \ J).card*(1+(I.card:ℝ)/n)^(((I \ J).card:ℝ)/4)*(∏ j ∈ I \ J, (1+d j))) := by
      have hp (S : Finset ℤ) : 0 ≤ ∏ j ∈ S, (1+d j) := Finset.prod_nonneg fun j _ => by linarith [hd j]
      refine mul_le_mul ?_ ?_ ?_ ?_
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbase J hJ) (by positivity)) (hp J)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbase _ Finset.sdiff_subset)
          (by positivity)) (hp _)
      · exact mul_nonneg (by positivity) (hp _)
      · exact mul_nonneg (by positivity) (hp J)
    _ = _ := by
      calc
        _ = ((c*n)^J.card*(c*n)^(I \ J).card) *
            ((1+(I.card:ℝ)/n)^((J.card:ℝ)/4)*(1+(I.card:ℝ)/n)^(((I \ J).card:ℝ)/4)) *
            ((∏ j ∈ I \ J, (1+d j))*(∏ j ∈ J, (1+d j))) := by ring
        _ = _ := by
          rw [← pow_add,hcard,← Real.rpow_add (by positivity),hreal,Finset.prod_sdiff hJ]

theorem abs_mul_le_haarExteriorWeight {n c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (d : ℤ → ℝ) (hd : ∀ j, 0 ≤ d j) {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (f g : Gr ℝ) (I : Finset ℤ)
    (hf : ∀ J ⊆ I, |f J| ≤ F*haarExteriorWeight n c d J)
    (hg : ∀ J ⊆ I, |g J| ≤ G*haarExteriorWeight n c d J) :
    |(f*g) I| ≤ (F*G)*haarExteriorWeight n (2*c) d I := by
  refine (abs_mul_apply_le f g I).trans ?_
  have h (J : Finset ℤ) (hJ : J ∈ I.powerset) :
      |f J| * |g (I \ J)| ≤ (F*G)*haarExteriorWeight n c d I := by
    have hsub := Finset.mem_powerset.mp hJ
    calc
      _ ≤ (F*haarExteriorWeight n c d J)*(G*haarExteriorWeight n c d (I \ J)) :=
        mul_le_mul (hf J hsub) (hg _ Finset.sdiff_subset) (abs_nonneg _)
          (mul_nonneg hF (haarExteriorWeight_nonneg hn.le hc d hd J))
      _ = (F*G)*(haarExteriorWeight n c d J*haarExteriorWeight n c d (I \ J)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (haarExteriorWeight_mul_le hn hc d hd hsub) (mul_nonneg hF hG)
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,haarExteriorWeight_scale]
  push_cast
  ring

theorem shortCoefficient_growth_le {A : ℝ} (hA : 0 ≤ A) {k : ℕ} (hk : 0 < k) :
    (A/Real.sqrt k)^k ≤ Real.exp (A^2/2) := by
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hs : ((A/Real.sqrt k)^k)^2 ≤ (Real.exp (A^2/2))^2 := by
    rw [pow_right_comm,div_pow,Real.sq_sqrt hk₀.le,← Real.exp_nat_mul]
    have he : (2:ℝ)*(A^2/2) = A^2 := by ring
    simp only [Nat.cast_ofNat,he]
    calc
      _ = (A^2)^k/(k:ℝ)^k := div_pow _ _ _
      _ ≤ (A^2)^k/(k.factorial:ℝ) := div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast k.factorial_pos) (by exact_mod_cast Nat.factorial_le_pow k)
      _ ≤ _ := Real.pow_div_factorial_le_exp (x := A^2) (sq_nonneg A) k
  exact (sq_le_sq₀ (by positivity) (Real.exp_nonneg _)).mp hs

theorem pulseCoefficient_growth_le {n c B : ℝ} (hn : 0 < n) (_ : 0 ≤ c) (hB : 0 ≤ B)
    (hsmall : B ≤ c^2*n*Real.sqrt n) (k : ℕ) :
    (B*Real.sqrt k)^k ≤ (c*n)^(2*k)*(1+((2*k:ℕ):ℝ)/n)^(((2*k:ℕ):ℝ)/4) := by
  let a := 1+((2*k:ℕ):ℝ)/n
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have he : Real.sqrt n*Real.sqrt k ≤ n*Real.sqrt a := by
    rw [← Real.sqrt_mul hn.le]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hn.le (Real.sqrt_nonneg a))).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt ha]
    dsimp only [a]
    push_cast
    have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    field_simp [hn.ne']
    nlinarith [mul_nonneg (sq_nonneg n) hk, pow_nonneg hn.le 3]
  have h : B*Real.sqrt k ≤ (c*n)^2*Real.sqrt a := by
    refine (mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
  refine (pow_le_pow_left₀ (by positivity) h k).trans_eq ?_
  unfold a
  rw [mul_pow,← pow_mul,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  congr 1
  push_cast
  ring

private theorem one_le_prod_cut (d : ℤ → ℝ) (hd : ∀ j, 0 ≤ d j) (I : Finset ℤ) :
    1 ≤ ∏ j ∈ I, (1+d j) := Finset.one_le_prod₀ fun j _ => by linarith [hd j]

theorem abs_short_wedge_le_haarExteriorWeight {α : Type*} (c : α → ℤ → ℝ) (s : List α)
    (t : α → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : (s.map t).sum ≤ 9)
    {n ζ B : ℝ} (hn : 0 < n) (hζ : 0 < ζ) (hB : 0 ≤ B) (hc : ∀ i j, |c i j| ≤ B*t i)
    (d : ℤ → ℝ) (hd : ∀ j, 0 ≤ d j) (I : Finset ℤ) :
    |Scalar.wedge c s I| ≤ Real.exp ((9*B/(ζ*n))^2/2)*haarExteriorWeight n ζ d I := by
  let E := Real.exp ((9*B/(ζ*n))^2/2)
  by_cases hz : Scalar.wedge c s I = 0
  · rw [hz,abs_zero]
    exact mul_nonneg (Real.exp_nonneg _) (haarExteriorWeight_nonneg hn.le hζ.le d hd I)
  have hcard := Scalar.wedge_card c s I hz
  by_cases he : s = []
  · have hI : I = ∅ := Finset.card_eq_zero.mp (by simpa only [he,List.length_nil] using hcard)
    simp only [he,hI,Scalar.wedge,List.map_nil,List.prod_nil,one_apply,ite_true,
      abs_one,haarExteriorWeight,Finset.card_empty,Nat.cast_zero,pow_zero,zero_div,add_zero,Real.one_rpow,
      Finset.prod_empty,mul_one]
    change 1 ≤ Real.exp ((9*B/(ζ*n))^2/2)
    exact Real.one_le_exp (div_nonneg (sq_nonneg (9*B/(ζ*n))) (by norm_num))
  have hlen := List.length_pos_iff.mpr he
  have h : (9*B/Real.sqrt s.length)^s.length ≤ E*(ζ*n)^s.length := by
    have h := shortCoefficient_growth_le (A := 9*B/(ζ*n)) (by positivity) hlen
    have heq : 9*B/Real.sqrt s.length = (9*B/(ζ*n)/Real.sqrt s.length)*(ζ*n) := by
      field_simp [(mul_pos hζ hn).ne']
    rw [heq,mul_pow]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine (Scalar.abs_short_le c s I t ht hs hB hc hz hlen).trans (h.trans ?_)
  rw [haarExteriorWeight,hcard]
  have hbase : 1 ≤ (1+(s.length:ℝ)/n)^((s.length:ℝ)/4) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  calc
    _ ≤ E*((ζ*n)^s.length*((1+(s.length:ℝ)/n)^((s.length:ℝ)/4)*(∏ j ∈ I, (1+d j)))) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hbase (one_le_prod_cut d hd I))) (Real.exp_nonneg _)
    _ = _ := by ring

theorem abs_endpoint_pairs_le_haarExteriorWeight (c : ℤ → ℤ → ℝ) (s : List ℤ)
    {n ζ B : ℝ} (hn : 0 < n) (hζ : 0 ≤ ζ) (hB : 0 ≤ B)
    (hsmall : B ≤ ζ^2*n*Real.sqrt n) (hc : ∀ i j, |c i j| ≤ B)
    (d : ℤ → ℝ) (hd : ∀ j, 0 ≤ d j) (I : Finset ℤ) :
    |Scalar.pairs c s I| ≤ haarExteriorWeight n ζ d I := by
  by_cases hz : Scalar.pairs c s I = 0
  · rw [hz,abs_zero]
    exact haarExteriorWeight_nonneg hn.le hζ d hd I
  obtain ⟨hcard,h⟩ := Scalar.abs_pairs_le c s I hB hc hz
  refine h.trans ((pulseCoefficient_growth_le hn hζ hB hsmall s.length).trans ?_)
  rw [haarExteriorWeight,hcard]
  exact le_mul_of_one_le_right (by positivity) (one_le_prod_cut d hd I)

theorem curvatureCoefficient_le_haarExteriorWeight {n ζ ε : ℝ} (hn : 0 < n)
    (hε : 0 ≤ ε) (hsmall : ε ≤ ζ) (d : ℤ → ℝ) (hd : ∀ i, 0 ≤ d i) (I : Finset ℤ) :
    (ε*n^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card*(∏ j ∈ I, (1+d j)) ≤ haarExteriorWeight n ζ d I := by
  unfold haarExteriorWeight
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => by linarith [hd j])
  have h : n^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ) = n*((I.card:ℝ)/n)^(1/4:ℝ) := by
    rw [Real.div_rpow (Nat.cast_nonneg _) hn.le]
    have hh : n^(3/4:ℝ)*n^(1/4:ℝ) = n := by rw [← Real.rpow_add hn]; norm_num
    calc
      _ = (n^(3/4:ℝ)*n^(1/4:ℝ))*((I.card:ℝ)^(1/4:ℝ)/n^(1/4:ℝ)) := by
        field_simp [(Real.rpow_pos_of_pos hn (1/4:ℝ)).ne']
      _ = _ := by rw [hh]
  rw [mul_assoc ε,h]
  have he : (1+(I.card:ℝ)/n)^((I.card:ℝ)/4) = ((1+(I.card:ℝ)/n)^(1/4:ℝ))^I.card := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [he,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hsmall hn.le)
    (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) (by norm_num))
      (by positivity) (mul_nonneg (hε.trans hsmall) hn.le)

theorem abs_transportExteriorProduct_le {α σ : Type*} (Y : α → ℤ → ℝ) (y : List α)
    (U : ℤ → ℤ → ℝ) (u : List ℤ) (Ω : σ → ℤ → ℤ → ℝ) (w : List σ)
    (t : α → ℝ) (ht : ∀ i, 0 ≤ t i) (ht' : (y.map t).sum ≤ 9)
    {n ζ B ε : ℝ} (hn : 0 < n) (hζ : 0 < ζ) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hsmall : B ≤ ζ^2*n*Real.sqrt n) (hεζ : ε ≤ ζ)
    (hY : ∀ i j, |Y i j| ≤ B*t i) (hU : ∀ i j, |U i j| ≤ B)
    (d : ℤ → ℝ) (hd : ∀ j, 0 ≤ d j) (I : Finset ℤ)
    (hΩ : ∀ J ⊆ I, J.card = 2*w.length →
      |(w.map fun s => twoForm (Ω s)).prod J| ≤
        (ε*n^(3/4:ℝ)*(J.card:ℝ)^(1/4:ℝ))^J.card*(∏ j ∈ J, (1+d j))) :
    |(Scalar.wedge Y y * (Scalar.pairs U u * (w.map fun s => twoForm (Ω s)).prod)) I| ≤
      Real.exp ((9*B/(ζ*n))^2/2)*haarExteriorWeight n (4*ζ) d I := by
  let E := Real.exp ((9*B/(ζ*n))^2/2)
  let f := Scalar.wedge Y y
  let g := Scalar.pairs U u
  let h := (w.map fun s => twoForm (Ω s)).prod
  have hf (J : Finset ℤ) : |f J| ≤ E*haarExteriorWeight n (2*ζ) d J := by
    refine (abs_short_wedge_le_haarExteriorWeight Y y t ht ht' hn hζ hB hY d hd J).trans ?_
    rw [haarExteriorWeight_scale]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (haarExteriorWeight_nonneg hn.le hζ.le d hd J)
      (one_le_pow₀ (by norm_num))) (Real.exp_nonneg _)
  have hg (J : Finset ℤ) : |g J| ≤ haarExteriorWeight n ζ d J :=
    abs_endpoint_pairs_le_haarExteriorWeight U u hn hζ.le hB hsmall hU d hd J
  have hh (J : Finset ℤ) (hJ : J ⊆ I) : |h J| ≤ haarExteriorWeight n ζ d J := by
    by_cases hc : J.card = 2*w.length
    · exact (hΩ J hJ hc).trans (curvatureCoefficient_le_haarExteriorWeight hn hε hεζ d hd J)
    · change |(w.map fun s => twoForm (Ω s)).prod J| ≤ _
      rw [prod_twoForm_of_card_ne Ω w hc,abs_zero]
      exact haarExteriorWeight_nonneg hn.le hζ.le d hd J
  have hgh (J : Finset ℤ) (hJ : J ⊆ I) : |(g*h) J| ≤ haarExteriorWeight n (2*ζ) d J := by
    simpa only [one_mul] using abs_mul_le_haarExteriorWeight hn hζ.le d hd zero_le_one zero_le_one g h J
      (fun T _ => by simpa only [one_mul] using hg T)
      (fun T hT => by simpa only [one_mul] using hh T (hT.trans hJ))
  simpa only [mul_one,show (2:ℝ)*(2*ζ) = 4*ζ by ring] using
    abs_mul_le_haarExteriorWeight hn (by positivity : 0 ≤ 2*ζ) d hd (Real.exp_nonneg _) zero_le_one
      f (g*h) I (fun J _ => hf J) (fun J hJ => by simpa only [one_mul] using hgh J hJ)

end Bost.LocallyCompact
