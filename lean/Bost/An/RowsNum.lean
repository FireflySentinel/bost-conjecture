import Bost.An.Interface

/-!
# Numerical estimates for the row sums
-/

open scoped BigOperators ENNReal
open MeasureTheory

noncomputable section

namespace Bost.An

/-- `𝒩(I) = ∏_{i∈I} (1 + N_i(I)/R)^{1/4}`. -/
def NN (n R : ℝ) (v : ℤ → ℝ) (I : Finset ℤ) : ℝ := ∏ i ∈ I, (1 + nbr n R v I i / R) ^ (1 / 4 : ℝ)

theorem Wt_eq {H : Type} [Group H] (L : WordLen H) (n R : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (I : Finset ℤ) :
    Wt L n R v b I = (∏ i ∈ I, ell L b i) * NN n R v I := by
  unfold Wt NN
  exact Finset.prod_mul_distrib

/-! ### The cut-off and the neighbour counts -/

private lemma vth_nonneg' (x : ℝ) : 0 ≤ vth x := le_max_left _ _

private lemma vth_le_one' (x : ℝ) : vth x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma vth_eq_one' {x : ℝ} (hx : x ≤ 2) : vth x = 1 := by
  unfold vth
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma lt_four_of_vth_ne_zero {x : ℝ} (h : vth x ≠ 0) : x < 4 := by
  by_contra hx
  apply h
  unfold vth
  rw [min_eq_right (by linarith [not_lt.1 hx]), max_eq_left (by linarith [not_lt.1 hx])]

private lemma continuous_vth' : Continuous vth := by
  unfold vth
  fun_prop

private lemma nbr_nonneg' (n R : ℝ) (v : ℤ → ℝ) (I : Finset ℤ) (i : ℤ) : 0 ≤ nbr n R v I i :=
  Finset.sum_nonneg fun _ _ => vth_nonneg' _

private lemma one_le_nbr_self (n R : ℝ) (v : ℤ → ℝ) (I : Finset ℤ) (i : ℤ) (hi : i ∈ I) :
    1 ≤ nbr n R v I i := by
  have h : vth (n * |v i - v i| / R) = 1 := vth_eq_one' (by simp)
  rw [← h]
  exact Finset.single_le_sum (f := fun j => vth (n * |v i - v j| / R)) (fun _ _ => vth_nonneg' _) hi

/-! ### Boxes of width `2R/n` -/

/-- The index of the box of width `2R/n` containing `x`. -/
private def box (n R x : ℝ) : ℤ := ⌊x * (n / (2 * R))⌋

private lemma vth_of_box_eq {n R x y : ℝ} (hn : 0 < n) (hR : 0 < R) (h : box n R x = box n R y) :
    vth (n * |x - y| / R) = 1 := by
  apply vth_eq_one'
  have h1 : |x * (n / (2 * R)) - y * (n / (2 * R))| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have hc : 0 < n / (2 * R) := by positivity
  rw [← sub_mul, abs_mul, abs_of_pos hc] at h1
  have : n * |x - y| / R = 2 * (|x - y| * (n / (2 * R))) := by field_simp
  linarith

private lemma box_near {n R x y : ℝ} (hn : 0 < n) (hR : 0 < R) (h : vth (n * |x - y| / R) ≠ 0) :
    box n R y ∈ Finset.Icc (box n R x - 2) (box n R x + 2) := by
  have h4 := lt_four_of_vth_ne_zero h
  have hc : 0 < n / (2 * R) := by positivity
  have : n * |x - y| / R = 2 * |x * (n / (2 * R)) - y * (n / (2 * R))| := by
    rw [← sub_mul, abs_mul, abs_of_pos hc]; field_simp
  rw [this] at h4
  have h2 : |x * (n / (2 * R)) - y * (n / (2 * R))| < 2 := by linarith
  rw [abs_lt] at h2
  have e : ∀ a : ℝ, ⌊a + 2⌋ = ⌊a⌋ + 2 := fun a => by exact_mod_cast Int.floor_add_intCast a 2
  have h5 : box n R x ≤ box n R y + 2 := by
    unfold box
    rw [← e]
    exact Int.floor_le_floor (by linarith [h2.2])
  have h6 : box n R y ≤ box n R x + 2 := by
    unfold box
    rw [← e]
    exact Int.floor_le_floor (by linarith [h2.1])
  rw [Finset.mem_Icc]
  omega

/-- The reciprocals of the box populations, summed over the points of five consecutive boxes. -/
private lemma sum_inv_fiber_le {ι : Type*} (I : Finset ι) (β : ι → ℤ) (c : ℤ) :
    ∑ i ∈ I with β i ∈ Finset.Icc (c - 2) (c + 2),
      (((I.filter fun j => β j = β i).card : ℝ))⁻¹ ≤ 5 := by
  set s := I.filter fun i => β i ∈ Finset.Icc (c - 2) (c + 2) with hs
  have hmap : ∀ i ∈ s, β i ∈ Finset.Icc (c - 2) (c + 2) := fun i hi => (Finset.mem_filter.1 hi).2
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have h1 : ∀ d ∈ Finset.Icc (c - 2) (c + 2),
      ∑ i ∈ s with β i = d, (((I.filter fun j => β j = β i).card : ℝ))⁻¹ ≤ 1 := by
    intro d _
    have : ∀ i ∈ s.filter (fun i => β i = d), (((I.filter fun j => β j = β i).card : ℝ))⁻¹
        = (((I.filter fun j => β j = d).card : ℝ))⁻¹ := by
      intro i hi
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hsub : s.filter (fun i => β i = d) ⊆ I.filter (fun j => β j = d) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    calc _ ≤ ((I.filter fun j => β j = d).card : ℝ) *
            (((I.filter fun j => β j = d).card : ℝ))⁻¹ := by
          gcongr
      _ ≤ 1 := mul_inv_le_one
  refine (Finset.sum_le_sum h1).trans ?_
  have hc : (Finset.Icc (c - 2) (c + 2)).card = 5 := by
    rw [Int.card_Icc]
    have : c + 2 + 1 - (c - 2) = 5 := by ring
    rw [this]; rfl
  simp [hc]

private lemma sum_near_div_fiber_le {ι κ : Type*} (I : Finset ι) (J : Finset κ) (β : ι → ℤ)
    (γ : κ → ℤ) :
    ∑ i ∈ I, ((J.filter fun j => γ j ∈ Finset.Icc (β i - 2) (β i + 2)).card : ℝ) /
      ((I.filter fun k => β k = β i).card : ℝ) ≤ 5 * J.card := by
  have h1 : ∀ i ∈ I, ((J.filter fun j => γ j ∈ Finset.Icc (β i - 2) (β i + 2)).card : ℝ) /
      ((I.filter fun k => β k = β i).card : ℝ)
      = ∑ j ∈ J, if β i ∈ Finset.Icc (γ j - 2) (γ j + 2)
          then (((I.filter fun k => β k = β i).card : ℝ))⁻¹ else 0 := by
    intro i _
    have e : (J.filter fun j => β i ∈ Finset.Icc (γ j - 2) (γ j + 2))
        = J.filter fun j => γ j ∈ Finset.Icc (β i - 2) (β i + 2) := by
      refine Finset.filter_congr fun j _ => ?_
      simp only [Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, e, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  calc _ ≤ ∑ j ∈ J, (5 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_filter]
        exact sum_inv_fiber_le I β (γ j)
    _ = 5 * J.card := by simp [mul_comm]

private lemma nbr_le_card_near {n R : ℝ} (hn : 0 < n) (hR : 0 < R) (v : ℤ → ℝ) (J : Finset ℤ)
    (i : ℤ) :
    nbr n R v J i ≤ ((J.filter fun j =>
      box n R (v j) ∈ Finset.Icc (box n R (v i) - 2) (box n R (v i) + 2)).card : ℝ) := by
  unfold nbr
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · exact vth_le_one' _
  · exact le_of_eq (by_contra fun hne => h (box_near hn hR hne))

private lemma card_box_le_nbr {n R : ℝ} (hn : 0 < n) (hR : 0 < R) (v : ℤ → ℝ) (I : Finset ℤ) (i : ℤ) :
    ((I.filter fun k => box n R (v k) = box n R (v i)).card : ℝ) ≤ nbr n R v I i := by
  unfold nbr
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · exact (vth_of_box_eq hn hR h.symm).ge
  · exact vth_nonneg' _

/-! ### Weights of disjoint unions -/

private lemma prod_union_le {n R : ℝ} (hn : 0 < n) (hR : 0 < R) (v : ℤ → ℝ) (I J : Finset ℤ)
    (hd : Disjoint I J) :
    ∏ i ∈ I, (1 + nbr n R v (I ∪ J) i / R) ≤
      Real.exp (5 * J.card) * ∏ i ∈ I, (1 + nbr n R v I i / R) := by
  have hsum : ∑ i ∈ I, nbr n R v J i / nbr n R v I i ≤ 5 * J.card := by
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (sum_near_div_fiber_le I J (fun i => box n R (v i)) (fun j => box n R (v j)))
    have hp : (0 : ℝ) < (I.filter fun k => box n R (v k) = box n R (v i)).card := by
      have : 0 < (I.filter fun k => box n R (v k) = box n R (v i)).card :=
        Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
      exact_mod_cast this
    exact div_le_div₀ (Nat.cast_nonneg _) (nbr_le_card_near hn hR v J i) hp
      (card_box_le_nbr hn hR v I i)
  have h1 : ∀ i ∈ I, 1 + nbr n R v (I ∪ J) i / R ≤
      (1 + nbr n R v I i / R) * Real.exp (nbr n R v J i / nbr n R v I i) := by
    intro i hi
    have ha := one_le_nbr_self n R v I i hi
    have hb := nbr_nonneg' n R v J i
    have hu : nbr n R v (I ∪ J) i = nbr n R v I i + nbr n R v J i := Finset.sum_union hd
    rw [hu]
    set a := nbr n R v I i
    set b := nbr n R v J i
    have ha0 : 0 < a := by linarith
    calc 1 + (a + b) / R ≤ (1 + a / R) * (1 + b / a) := by
          have : (1 + a / R) * (1 + b / a) = 1 + (a + b) / R + b / a := by field_simp; ring
          have : 0 ≤ b / a := by positivity
          linarith
      _ ≤ (1 + a / R) * Real.exp (b / a) := by
          gcongr
          rw [add_comm]; exact Real.add_one_le_exp _
  refine (Finset.prod_le_prod₀ (fun i _ => ?_) h1).trans ?_
  · have := nbr_nonneg' n R v (I ∪ J) i; positivity
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hsum) (Finset.prod_nonneg fun i _ => ?_)
  have := nbr_nonneg' n R v I i; positivity

private lemma one_add_nbr_nonneg {n R : ℝ} (hR : 0 < R) (v : ℤ → ℝ) (K : Finset ℤ) (i : ℤ) :
    0 ≤ 1 + nbr n R v K i / R := by
  have := nbr_nonneg' n R v K i; positivity

private lemma NN_nonneg' {n R : ℝ} (hR : 0 < R) (v : ℤ → ℝ) (I : Finset ℤ) : 0 ≤ NN n R v I :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (one_add_nbr_nonneg hR _ _ _) _

private lemma prod_rpow_union_le {n R : ℝ} (hn : 0 < n) (hR : 0 < R) (v : ℤ → ℝ) (I J : Finset ℤ)
    (hd : Disjoint I J) :
    ∏ i ∈ I, (1 + nbr n R v (I ∪ J) i / R) ^ (1 / 4 : ℝ) ≤ Real.exp 2 ^ J.card * NN n R v I := by
  unfold NN
  have h0 : ∀ K : Finset ℤ, ∀ i, 0 ≤ 1 + nbr n R v K i / R := one_add_nbr_nonneg hR v
  rw [Real.finsetProd_rpow _ _ (fun i _ => h0 _ i), Real.finsetProd_rpow _ _ (fun i _ => h0 _ i)]
  calc _ ≤ (Real.exp (5 * J.card) * ∏ i ∈ I, (1 + nbr n R v I i / R)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => h0 _ i)
          (prod_union_le hn hR v I J hd) (by norm_num)
    _ = Real.exp (5 * J.card * (1 / 4)) * (∏ i ∈ I, (1 + nbr n R v I i / R)) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => h0 _ i),
          ← Real.exp_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => h0 _ i) _)
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
        linarith

/-- The neighbourhood weight of a disjoint union is submultiplicative up to an exponential factor. -/
theorem NN_union : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n R : ℝ) (v : ℤ → ℝ) (I J : Finset ℤ), 0 < n → 1 ≤ R →
    Disjoint I J → NN n R v (I ∪ J) ≤ C ^ (I.card + J.card) * NN n R v I * NN n R v J := by
  refine ⟨Real.exp 2, Real.one_le_exp (by norm_num), fun n R v I J hn hR hd => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 := prod_rpow_union_le hn hR0 v I J hd
  have h2 := prod_rpow_union_le hn hR0 v J I hd.symm
  rw [Finset.union_comm J I] at h2
  have e : NN n R v (I ∪ J) = (∏ i ∈ I, (1 + nbr n R v (I ∪ J) i / R) ^ (1 / 4 : ℝ)) *
      ∏ i ∈ J, (1 + nbr n R v (I ∪ J) i / R) ^ (1 / 4 : ℝ) := Finset.prod_union hd
  rw [e]
  refine (mul_le_mul h1 h2 ?_ ?_).trans_eq ?_
  · exact Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (one_add_nbr_nonneg hR0 _ _ _) _
  · exact mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (NN_nonneg' hR0 _ _)
  · rw [pow_add]; ring

/-- Enlarging the set in which neighbours are counted. -/
theorem NN_le_of_subset (n R : ℝ) (v : ℤ → ℝ) (I J : Finset ℤ) (_hn : 0 < n) (hR : 1 ≤ R) (h : I ⊆ J) :
    NN n R v I ≤ ∏ i ∈ I, (1 + nbr n R v J i / R) ^ (1 / 4 : ℝ) := by
  have hR0 : 0 < R := by linarith
  unfold NN
  refine Finset.prod_le_prod₀
    (fun i _ => Real.rpow_nonneg (one_add_nbr_nonneg hR0 _ _ _) _) (fun i _ => ?_)
  refine Real.rpow_le_rpow (one_add_nbr_nonneg hR0 _ _ _) ?_ (by norm_num)
  have : nbr n R v I i ≤ nbr n R v J i :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => vth_nonneg' _
  gcongr

theorem NN_mono (n R : ℝ) (v : ℤ → ℝ) (I J : Finset ℤ) (hn : 0 < n) (hR : 1 ≤ R) (h : I ⊆ J) :
    NN n R v I ≤ NN n R v J := by
  have hR0 : 0 < R := by linarith
  refine (NN_le_of_subset n R v I J hn hR h).trans ?_
  unfold NN
  rw [← Finset.prod_sdiff h]
  refine le_mul_of_one_le_left
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (one_add_nbr_nonneg hR0 _ _ _) _) ?_
  refine Finset.one_le_prod₀ fun i _ => Real.one_le_rpow ?_ (by norm_num)
  have := nbr_nonneg' n R v J i
  have : 0 ≤ nbr n R v J i / R := by positivity
  linarith

/-! ### Boxes ranked one variable at a time -/

/-- The number of indices `j ≤ k` whose time lies in the box of the `k`-th time. -/
private def boxRank (n R : ℝ) {m : ℕ} (t : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ j, if j ≤ k ∧ box n R (t j) = box n R (t k) then (1 : ℝ) else 0

private def boxProd (n R : ℝ) {m : ℕ} (t : Fin m → ℝ) : ℝ :=
  ∏ k, (1 + boxRank n R t k / R) ^ (1 / 4 : ℝ)

private lemma boxRank_nonneg (n R : ℝ) {m : ℕ} (t : Fin m → ℝ) (k : Fin m) : 0 ≤ boxRank n R t k :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma boxProd_nonneg {n R : ℝ} (hR : 0 < R) {m : ℕ} (t : Fin m → ℝ) : 0 ≤ boxProd n R t :=
  Finset.prod_nonneg fun k _ => Real.rpow_nonneg (by
    have := boxRank_nonneg n R t k; positivity) _

private lemma pow_card_le_prod_rank {ι : Type*} [LinearOrder ι] (R : ℝ) (hR : 0 < R)
    (F : Finset ι) :
    (1 + F.card / R) ^ F.card ≤
      Real.exp F.card * ∏ k ∈ F, (1 + ((F.filter (· ≤ k)).card : ℝ) / R) := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have e1 : (insert a s).filter (· ≤ a) = insert a s := by
      refine Finset.filter_true_of_mem fun x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [le_rfl, (hlt x hx).le]
    have e2 : ∀ k ∈ s, (insert a s).filter (· ≤ k) = s.filter (· ≤ k) := by
      intro k hk
      rw [Finset.filter_insert, ite_eq_right (not_le.2 (hlt k hk))]
    have e3 : ∏ k ∈ s, (1 + (((insert a s).filter (· ≤ k)).card : ℝ) / R)
        = ∏ k ∈ s, (1 + ((s.filter (· ≤ k)).card : ℝ) / R) :=
      Finset.prod_congr rfl fun k hk => by rw [e2 k hk]
    rw [Finset.prod_insert ha, e1, e3, Finset.card_insert_of_notMem ha]
    set p := s.card with hp
    set Q := ∏ k ∈ s, (1 + ((s.filter (· ≤ k)).card : ℝ) / R) with hQ
    have hstep : (1 + ((p + 1 : ℕ) : ℝ) / R) ^ p ≤ Real.exp 1 * (1 + p / R) ^ p := by
      have hRp : 0 < R + p := by positivity
      have h1 : 1 + ((p + 1 : ℕ) : ℝ) / R ≤ (1 + p / R) * Real.exp (1 / (R + p)) := by
        have h2 := Real.add_one_le_exp (1 / (R + p))
        have h3 : 1 + ((p + 1 : ℕ) : ℝ) / R = (1 + p / R) * (1 / (R + p) + 1) := by
          push_cast; field_simp; ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      calc (1 + ((p + 1 : ℕ) : ℝ) / R) ^ p ≤ ((1 + p / R) * Real.exp (1 / (R + p))) ^ p :=
            pow_le_pow_left₀ (by positivity) h1 p
        _ = (1 + p / R) ^ p * Real.exp (p * (1 / (R + p))) := by rw [mul_pow, Real.exp_nat_mul]
        _ ≤ (1 + p / R) ^ p * Real.exp 1 := by
            gcongr
            rw [mul_one_div, div_le_one hRp]; linarith
        _ = _ := mul_comm _ _
    have hpos : 0 ≤ 1 + ((p + 1 : ℕ) : ℝ) / R := by positivity
    calc (1 + ((p + 1 : ℕ) : ℝ) / R) ^ (p + 1)
        = (1 + ((p + 1 : ℕ) : ℝ) / R) ^ p * (1 + ((p + 1 : ℕ) : ℝ) / R) := pow_succ _ _
      _ ≤ (Real.exp 1 * (Real.exp p * Q)) * (1 + ((p + 1 : ℕ) : ℝ) / R) := by
          refine mul_le_mul_of_nonneg_right (hstep.trans ?_) hpos
          exact mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = Real.exp ((p + 1 : ℕ) : ℝ) * ((1 + ((p + 1 : ℕ) : ℝ) / R) * Q) := by
          push_cast; rw [Real.exp_add]; ring

private lemma prod_fiber_le {m : ℕ} (R : ℝ) (hR : 0 < R) (β : Fin m → ℤ) :
    ∏ i, (1 + ((Finset.univ.filter fun j => β j = β i).card : ℝ) / R) ≤
      Real.exp m *
        ∏ k, (1 + ((Finset.univ.filter fun j => j ≤ k ∧ β j = β k).card : ℝ) / R) := by
  have hmap : ∀ i ∈ (Finset.univ : Finset (Fin m)), β i ∈ Finset.univ.image β :=
    fun i hi => Finset.mem_image_of_mem β hi
  rw [← Finset.prod_fiberwise_of_maps_to hmap, ← Finset.prod_fiberwise_of_maps_to hmap]
  have hm : (m : ℝ) = ∑ b ∈ Finset.univ.image β, ((Finset.univ.filter fun i => β i = b).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ.image β)
      (f := β) (fun i hi => hmap i hi)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [hm, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun b _ => Finset.prod_nonneg fun i _ => by positivity)
    (fun b _ => ?_)
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => β i = b),
        (1 + ((Finset.univ.filter fun j => β j = β i).card : ℝ) / R)
      = (1 + (Finset.univ.filter fun i => β i = b).card / R) ^
          (Finset.univ.filter fun i => β i = b).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have h2 : ∏ k ∈ Finset.univ.filter (fun i => β i = b),
        (1 + ((Finset.univ.filter fun j => j ≤ k ∧ β j = β k).card : ℝ) / R)
      = ∏ k ∈ Finset.univ.filter (fun i => β i = b),
        (1 + (((Finset.univ.filter fun i => β i = b).filter (· ≤ k)).card : ℝ) / R) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have : (Finset.univ.filter fun j => j ≤ k ∧ β j = β k)
        = (Finset.univ.filter fun i => β i = b).filter (· ≤ k) := by
      ext j
      simp [(Finset.mem_filter.1 hk).2, and_comm]
    rw [this]
  rw [h1, h2]
  exact pow_card_le_prod_rank R hR _

private lemma prod_nbr_le {n R : ℝ} (hn : 0 < n) (hR : 0 < R) {m : ℕ} (t : Fin m → ℝ) :
    ∏ i, (1 + (∑ j, vth (n * |t i - t j| / R)) / R) ≤
      Real.exp (6 * m) * ∏ k, (1 + boxRank n R t k / R) := by
  obtain ⟨β, hβ⟩ : ∃ β : Fin m → ℤ, β = fun i => box n R (t i) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin m → ℝ,
      p = fun i => ((Finset.univ.filter fun j => β j = β i).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin m → ℝ, q = fun i =>
      ((Finset.univ.filter fun j => β j ∈ Finset.Icc (β i - 2) (β i + 2)).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Fin m → ℝ, N = fun i => ∑ j, vth (n * |t i - t j| / R) := ⟨_, rfl⟩
  have hp1 : ∀ i, 1 ≤ p i := fun i => by
    have : 0 < (Finset.univ.filter fun j => β j = β i).card :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
    rw [hp]; exact Nat.one_le_cast.2 this
  have hNq : ∀ i, N i ≤ q i := by
    intro i
    simp only [hN, hq, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · exact vth_le_one' _
    · refine le_of_eq (by_contra fun hne => h ?_)
      rw [hβ]; exact box_near hn hR hne
  have hsum : ∑ i, q i / p i ≤ 5 * m := by
    have := sum_near_div_fiber_le (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin m)) β β
    rw [hp, hq]
    simpa using this
  have hN0 : ∀ i, 0 ≤ N i := fun i => by
    rw [hN]; exact Finset.sum_nonneg fun j _ => vth_nonneg' _
  have h1 : ∀ i, 1 + N i / R ≤ (1 + p i / R) * Real.exp (q i / p i) := by
    intro i
    have ha : 0 < p i := by linarith [hp1 i]
    have hq0 : 0 ≤ q i := (hN0 i).trans (hNq i)
    calc 1 + N i / R ≤ 1 + (p i + q i) / R := by
          gcongr; linarith [hNq i]
      _ ≤ (1 + p i / R) * (1 + q i / p i) := by
          have : (1 + p i / R) * (1 + q i / p i) = 1 + (p i + q i) / R + q i / p i := by
            field_simp; ring
          have : 0 ≤ q i / p i := by positivity
          linarith
      _ ≤ _ := by
          gcongr
          rw [add_comm]; exact Real.add_one_le_exp _
  have h2 : ∏ i, (1 + p i / R) ≤ Real.exp m * ∏ k, (1 + boxRank n R t k / R) := by
    have e : ∀ k, boxRank n R t k
        = ((Finset.univ.filter fun j => j ≤ k ∧ β j = β k).card : ℝ) := by
      intro k
      rw [hβ]
      exact Finset.sum_boole _ _
    simp only [e, hp]
    exact prod_fiber_le R hR β
  have h3 : ∀ i, 0 ≤ 1 + p i / R := fun i => by
    have := hp1 i
    have : 0 ≤ p i := by linarith
    positivity
  have key : ∏ i, (1 + N i / R) ≤ Real.exp (6 * m) * ∏ k, (1 + boxRank n R t k / R) := by
    calc ∏ i, (1 + N i / R) ≤ ∏ i, (1 + p i / R) * Real.exp (q i / p i) :=
          Finset.prod_le_prod₀ (fun i _ => by have := hN0 i; positivity) fun i _ => h1 i
      _ = (∏ i, (1 + p i / R)) * Real.exp (∑ i, q i / p i) := by
          rw [Finset.prod_mul_distrib, Real.exp_sum]
      _ ≤ (Real.exp m * ∏ k, (1 + boxRank n R t k / R)) * Real.exp (5 * m) :=
          mul_le_mul h2 (Real.exp_le_exp.2 hsum) (Real.exp_nonneg _)
            ((Finset.prod_nonneg fun i _ => h3 i).trans h2)
      _ = _ := by
          rw [mul_right_comm, ← Real.exp_add]
          congr 2
          ring
  rw [hN] at key
  exact key

private lemma prod_rpow_nbr_le {n R : ℝ} (hn : 0 < n) (hR : 0 < R) {m : ℕ} (t : Fin m → ℝ) :
    ∏ i, (1 + (∑ j, vth (n * |t i - t j| / R)) / R) ^ (1 / 4 : ℝ) ≤
      Real.exp 2 ^ m * boxProd n R t := by
  have h0 : ∀ i, 0 ≤ 1 + (∑ j, vth (n * |t i - t j| / R)) / R := fun i => by
    have : 0 ≤ ∑ j, vth (n * |t i - t j| / R) := Finset.sum_nonneg fun j _ => vth_nonneg' _
    positivity
  have h1 : ∀ k, 0 ≤ 1 + boxRank n R t k / R := fun k => by
    have := boxRank_nonneg n R t k; positivity
  unfold boxProd
  rw [Real.finsetProd_rpow _ _ (fun i _ => h0 i), Real.finsetProd_rpow _ _ (fun i _ => h1 i)]
  refine (Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => h0 i) (prod_nbr_le hn hR t)
    (by norm_num)).trans ?_
  rw [Real.mul_rpow (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => h1 i), ← Real.exp_mul,
    ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => h1 i) _)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  linarith

private lemma boxProd_snoc (n R : ℝ) {m : ℕ} (u : Fin m → ℝ) (s : ℝ) :
    boxProd n R (Fin.snoc u s : Fin (m + 1) → ℝ) = boxProd n R u *
      (1 + (1 + ∑ j, if box n R (u j) = box n R s then (1 : ℝ) else 0) / R) ^ (1 / 4 : ℝ) := by
  unfold boxProd
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    refine congrArg (fun x : ℝ => (1 + x / R) ^ (1 / 4 : ℝ)) ?_
    unfold boxRank
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, (Fin.castSucc_lt_last k).not_ge]
  · refine congrArg (fun x : ℝ => (1 + x / R) ^ (1 / 4 : ℝ)) ?_
    unfold boxRank
    rw [Fin.sum_univ_castSucc, add_comm]
    simp [Fin.snoc_castSucc, Fin.le_last]

private lemma measurable_box (n R : ℝ) : Measurable (box n R) := by
  unfold box
  exact Int.measurable_floor.comp (measurable_id.mul_const _)

private lemma measurable_boxProd (n R : ℝ) {m : ℕ} :
    Measurable fun t : Fin m → ℝ => boxProd n R t := by
  unfold boxProd boxRank
  refine Finset.measurable_prod _ fun k _ => ?_
  refine Measurable.pow_const (Measurable.const_add (Measurable.div_const ?_ _) _) _
  refine Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  exact measurableSet_eq_fun ((measurable_box n R).comp (measurable_pi_apply j))
    ((measurable_box n R).comp (measurable_pi_apply k))

private lemma volume_box_le {n R : ℝ} (hn : 0 < n) (hR : 0 < R) (z : ℤ) :
    volume {s : ℝ | box n R s = z} ≤ ENNReal.ofReal (2 * R / n) := by
  have hc : 0 < n / (2 * R) := by positivity
  have hsub : {s : ℝ | box n R s = z} ⊆
      Set.Ico ((z : ℝ) / (n / (2 * R))) (((z : ℝ) + 1) / (n / (2 * R))) := by
    intro s hs
    have h := Int.floor_eq_iff.1 (show ⌊s * (n / (2 * R))⌋ = z from hs)
    exact ⟨(div_le_iff₀ hc).2 h.1, (lt_div_iff₀ hc).2 h.2⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Ico]
  congr 1
  field_simp
  ring

/-- The integral in the last variable. -/
private lemma lintegral_box_le {n R : ℝ} (hn : 0 < n) (hR : 1 ≤ R) (_hRn : R ≤ n) {m M : ℕ}
    (hmM : m ≤ M) (u : Fin m → ℝ) :
    ∫⁻ s in Set.Icc (0 : ℝ) 9, ENNReal.ofReal
        ((1 + (1 + ∑ j, if box n R (u j) = box n R s then (1 : ℝ) else 0) / R) ^ (1 / 4 : ℝ))
      ≤ ENNReal.ofReal (18 * (1 + M / n) ^ (1 / 4 : ℝ)) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + M / n := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    have : (0 : ℝ) ≤ M / n := by positivity
    rw [hB]; linarith
  have hB0 : 0 < B := by linarith
  rw [← hB]
  obtain ⟨c0, hc0⟩ : ∃ c : ℝ, c = B ^ (1 / 4 : ℝ) * (3 / 4 + (1 + 1 / R) / (4 * B)) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = B ^ (1 / 4 : ℝ) / (4 * B * R) := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by rw [hc0]; positivity
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hA : ∀ j, MeasurableSet {s : ℝ | box n R s = box n R (u j)} := fun j =>
    measurableSet_eq_fun (measurable_box n R) measurable_const
  have hpt : ∀ s : ℝ, ENNReal.ofReal
        ((1 + (1 + ∑ j, if box n R (u j) = box n R s then (1 : ℝ) else 0) / R) ^ (1 / 4 : ℝ))
      ≤ ENNReal.ofReal c0 + ∑ j, ENNReal.ofReal c1 *
          Set.indicator {s : ℝ | box n R s = box n R (u j)} 1 s := by
    intro s
    have hsum : ∑ j, ENNReal.ofReal c1 *
          Set.indicator {s : ℝ | box n R s = box n R (u j)} 1 s
        = ENNReal.ofReal (c1 * ∑ j, if box n R (u j) = box n R s then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : box n R (u j) = box n R s
        · rw [Set.indicator_of_mem (show s ∈ {s : ℝ | box n R s = box n R (u j)} from h.symm),
            ite_eq_left h]
          simp
        · rw [Set.indicator_of_notMem
              (show s ∉ {s : ℝ | box n R s = box n R (u j)} from fun h' => h h'.symm), ite_eq_right h]
          simp
      · intro j _
        exact mul_nonneg hc10 (by split_ifs <;> norm_num)
    have hS : 0 ≤ ∑ j, if box n R (u j) = box n R s then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
    rw [hsum, ← ENNReal.ofReal_add hc00 (mul_nonneg hc10 hS)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = ∑ j, if box n R (u j) = box n R s then (1 : ℝ) else 0 :=
      ⟨_, rfl⟩
    rw [← hSd] at hS ⊢
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 + (1 + S) / R := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    rw [← hx]
    have young := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 4) (w₂ := 3 / 4)
      (p₁ := x / B) (p₂ := 1) (by norm_num) (by norm_num) (by positivity) zero_le_one (by norm_num)
    rw [Real.one_rpow, mul_one, Real.div_rpow hx0 hB0.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hB0 _)] at young
    refine young.trans_eq ?_
    rw [hc0, hc1, hx]
    field_simp
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_finsetSum _ (fun j _ => by
    exact (measurable_one.indicator (hA j)).const_mul _), lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc]
  have hj : ∀ j, ∫⁻ s in Set.Icc (0 : ℝ) 9, ENNReal.ofReal c1 *
        Set.indicator {s : ℝ | box n R s = box n R (u j)} 1 s
      ≤ ENNReal.ofReal (c1 * (2 * R / n)) := by
    intro j
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one (hA j),
      ENNReal.ofReal_mul hc10]
    gcongr
    exact (Measure.restrict_apply_le _ _).trans (volume_box_le hn hR0 _)
  refine (add_le_add le_rfl (Finset.sum_le_sum fun j _ => hj j)).trans ?_
  have h2R : 0 ≤ c1 * (2 * R / n) := mul_nonneg hc10 (by positivity)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul hc00,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ← ENNReal.ofReal_add (mul_nonneg hc00 (by norm_num)) (mul_nonneg (Nat.cast_nonneg m) h2R)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hX : 0 < B ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hB0 _
  have e : c0 * (9 - 0) + m * (c1 * (2 * R / n))
      = B ^ (1 / 4 : ℝ) * (27 / 4 + (9 + 9 / R + 2 * (m / n)) / (4 * B)) := by
    rw [hc0, hc1]; field_simp; ring
  rw [e, mul_comm (18 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hX.le
  have h9 : 9 / R ≤ 9 := by
    rw [div_le_iff₀ hR0]; linarith
  have hm : (m : ℝ) / n ≤ M / n := by gcongr
  have : (9 + 9 / R + 2 * (m / n)) / (4 * B) ≤ 9 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

private lemma lintegral_boxProd_le {n R : ℝ} (hn : 0 < n) (hR : 1 ≤ R) (hRn : R ≤ n) (M : ℕ) :
    ∀ m : ℕ, m ≤ M →
    ∫⁻ t, ENNReal.ofReal (boxProd n R t)
        ∂(Measure.pi fun _ : Fin m => volume.restrict (Set.Icc (0 : ℝ) 9))
      ≤ ENNReal.ofReal (18 * (1 + M / n) ^ (1 / 4 : ℝ)) ^ m
  | 0, _ => by simp [boxProd]
  | m + 1, h => by
    have hR0 : 0 < R := by linarith
    have ih := lintegral_boxProd_le hn hR hRn M m (by omega)
    have e := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => volume.restrict (Set.Icc (0 : ℝ) 9)) (Fin.last m)).symm
    rw [← e.lintegral_comp (measurable_boxProd n R).ennreal_ofReal]
    have hp : ∀ p : ℝ × (Fin m → ℝ), ENNReal.ofReal (boxProd n R
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm p))
        = ENNReal.ofReal (boxProd n R p.2) * ENNReal.ofReal
          ((1 + (1 + ∑ j, if box n R (p.2 j) = box n R p.1 then (1 : ℝ) else 0) / R)
            ^ (1 / 4 : ℝ)) := by
      intro p
      have : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm p
          = (Fin.snoc p.2 p.1 : Fin (m + 1) → ℝ) := by
        show Fin.insertNth (α := fun _ => ℝ) (Fin.last m) p.1 p.2 = _
        exact Fin.insertNth_last' _ _
      rw [this, boxProd_snoc, ENNReal.ofReal_mul (boxProd_nonneg hR0 _)]
    simp only [hp]
    have hmeas : Measurable fun p : ℝ × (Fin m → ℝ) => ENNReal.ofReal (boxProd n R p.2) *
        ENNReal.ofReal
          ((1 + (1 + ∑ j, if box n R (p.2 j) = box n R p.1 then (1 : ℝ) else 0) / R)
            ^ (1 / 4 : ℝ)) := by
      refine ((measurable_boxProd n R).comp measurable_snd).ennreal_ofReal.mul ?_
      refine Measurable.ennreal_ofReal (Measurable.pow_const
        (Measurable.const_add (Measurable.div_const (Measurable.const_add ?_ _) _) _) _)
      refine Finset.measurable_sum _ fun j _ => ?_
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_eq_fun
        ((measurable_box n R).comp ((measurable_pi_apply j).comp measurable_snd))
        ((measurable_box n R).comp measurable_fst)
    rw [lintegral_prod_symm' _ hmeas]
    refine le_trans (lintegral_mono (g := fun u : Fin m → ℝ => ENNReal.ofReal (boxProd n R u) *
      ENNReal.ofReal (18 * (1 + M / n) ^ (1 / 4 : ℝ))) fun u => ?_) ?_
    · simp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact lintegral_box_le hn hR hRn (by omega) u
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, pow_succ]
      exact mul_le_mul_left ih _

/-- The ordered region is one of `m!` essentially disjoint copies in the cube. -/
private lemma lintegral_ordered_le {m : ℕ} (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hsymm : ∀ (σ : Equiv.Perm (Fin m)) t, f (t ∘ σ) = f t) (a b : ℝ) :
    (m.factorial : ℝ≥0∞) * ∫⁻ t in {t : Fin m → ℝ | Monotone t ∧ ∀ i, t i ∈ Set.Icc a b}, f t ≤
      ∫⁻ t in Set.univ.pi (fun _ : Fin m => Set.Icc a b), f t := by
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin m → ℝ), S = {t | Monotone t ∧ ∀ i, t i ∈ Set.Icc a b} :=
    ⟨_, rfl⟩
  rw [← hS]
  have hSm : MeasurableSet S := by
    have : S = {t | Monotone t} ∩ Set.univ.pi (fun _ => Set.Icc a b) := by
      rw [hS]; ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi]
    rw [this]
    exact isClosed_monotone.measurableSet.inter (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  obtain ⟨T, hT⟩ : ∃ T : Equiv.Perm (Fin m) → (Fin m → ℝ) → (Fin m → ℝ),
      T = (fun (π : Equiv.Perm (Fin m)) (t : Fin m → ℝ) => t ∘ π) := ⟨_, rfl⟩
  have hTmp : ∀ σ, MeasurePreserving (T σ) volume volume := by
    intro σ
    rw [hT]
    exact (volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) σ).symm _
  have hint : ∀ σ, ∫⁻ t in T σ ⁻¹' S, f t = ∫⁻ t in S, f t := by
    intro σ
    rw [← (hTmp σ).setLIntegral_comp_preimage hSm hf]
    refine lintegral_congr fun t => ?_
    rw [hT]
    exact (hsymm σ t).symm
  have hnull : volume {t : Fin m → ℝ | ¬ Function.Injective t} = 0 := by
    have hsub : {t : Fin m → ℝ | ¬ Function.Injective t} ⊆
        ⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j), {t : Fin m → ℝ | t i = t j} := by
      intro t ht
      simp only [Set.mem_ofPred_eq, Function.not_injective_iff] at ht
      obtain ⟨i, j, h1, h2⟩ := ht
      simp only [Set.mem_iUnion]
      exact ⟨i, j, h2, h1⟩
    refine measure_mono_null hsub ?_
    simp only [measure_iUnion_null_iff]
    intro i j hij
    obtain ⟨W, hWd⟩ : ∃ W : Submodule ℝ (Fin m → ℝ), W = LinearMap.ker
        ((LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j) := ⟨_, rfl⟩
    have hW : W ≠ ⊤ := by
      intro h
      have : (Pi.single i 1 : Fin m → ℝ) ∈ W := h ▸ Submodule.mem_top
      rw [hWd] at this
      simp [hij.symm] at this
    have e : {t : Fin m → ℝ | t i = t j} = (W : Set (Fin m → ℝ)) := by
      ext t
      simp [hWd, sub_eq_zero]
    rw [e]
    exact Measure.addHaar_submodule volume W hW
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun σ => T σ ⁻¹' S) := by
    intro σ τ hne
    refine measure_mono_null (fun t ht => ?_) hnull
    intro hinj
    apply hne
    obtain ⟨h1, h2⟩ := ht
    rw [hS, hT] at h1 h2
    have h3 := Tuple.unique_monotone h1.1 h2.1
    exact Equiv.ext fun x => hinj (congrFun h3 x)
  have hsub : (⋃ σ, T σ ⁻¹' S) ⊆ Set.univ.pi (fun _ : Fin m => Set.Icc a b) := by
    refine Set.iUnion_subset fun σ t ht i _ => ?_
    rw [hS, hT] at ht
    have := ht.2 (σ.symm i)
    simpa using this
  calc (m.factorial : ℝ≥0∞) * ∫⁻ t in S, f t
      = ∑ σ : Equiv.Perm (Fin m), ∫⁻ t in T σ ⁻¹' S, f t := by
        simp [hint, Fintype.card_perm]
    _ = ∫⁻ t in ⋃ σ, T σ ⁻¹' S, f t := by
        rw [lintegral_iUnion₀ (fun σ => (hSm.preimage (hTmp σ).measurable).nullMeasurableSet)
          hdisj, tsum_fintype]
    _ ≤ _ := lintegral_mono_set hsub

/-- The integral of `𝒩` over the ordered simplex of times. -/
theorem integral_NN : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n R : ℝ) (m : ℕ), 1 ≤ R → R ≤ n →
    ∫ t in {t : Fin m → ℝ | Monotone t ∧ ∀ i, t i ∈ Set.Icc (0 : ℝ) 9},
        ∏ i, (1 + (∑ j, vth (n * |t i - t j| / R)) / R) ^ (1 / 4 : ℝ) ≤
      C ^ m / m.factorial * (1 + m / n) ^ ((m : ℝ) / 4) := by
  refine ⟨18 * Real.exp 2, ?_, fun n R m hR hRn => ?_⟩
  · have : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    linarith
  have hR0 : 0 < R := by linarith
  have hn : 0 < n := by linarith
  obtain ⟨f, hf⟩ : ∃ f : (Fin m → ℝ) → ℝ, f = fun t =>
      ∏ i, (1 + (∑ j, vth (n * |t i - t j| / R)) / R) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hfa : ∀ t : Fin m → ℝ,
      ∏ i, (1 + (∑ j, vth (n * |t i - t j| / R)) / R) ^ (1 / 4 : ℝ) = f t := fun t => by rw [hf]
  simp only [hfa]
  have hfc : Continuous f := by
    rw [hf]
    refine continuous_finsetProd _ fun i _ =>
      Continuous.rpow_const ?_ (fun _ => Or.inr (by norm_num))
    refine continuous_const.add ((continuous_finsetSum _ fun j _ =>
      continuous_vth'.comp ?_).div_const _)
    fun_prop
  have hf0 : ∀ t, 0 ≤ f t := fun t => by
    rw [hf]
    refine Finset.prod_nonneg fun i _ => Real.rpow_nonneg ?_ _
    have : 0 ≤ ∑ j, vth (n * |t i - t j| / R) := Finset.sum_nonneg fun j _ => vth_nonneg' _
    positivity
  have hfsymm : ∀ (σ : Equiv.Perm (Fin m)) t, f (t ∘ σ) = f t := by
    intro σ t
    simp only [hf, Function.comp_apply]
    rw [← Equiv.prod_comp σ (fun i => (1 + (∑ j, vth (n * |t i - t j| / R)) / R) ^ (1 / 4 : ℝ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Equiv.sum_comp σ (fun j => vth (n * |t (σ i) - t j| / R))]
  have hord := lintegral_ordered_le (fun t => ENNReal.ofReal (f t)) hfc.measurable.ennreal_ofReal
    (fun σ t => by rw [hfsymm]) 0 9
  have hcube : ∫⁻ t in Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 9), ENNReal.ofReal (f t)
      ≤ ENNReal.ofReal ((18 * Real.exp 2) ^ m * (1 + m / n) ^ ((m : ℝ) / 4)) := by
    have hres : volume.restrict (Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 9))
        = Measure.pi fun _ : Fin m => volume.restrict (Set.Icc (0 : ℝ) 9) := by
      rw [volume_pi, Measure.restrict_pi_pi]
    rw [hres]
    calc _ ≤ ∫⁻ t, ENNReal.ofReal (Real.exp 2 ^ m) * ENNReal.ofReal (boxProd n R t)
            ∂(Measure.pi fun _ : Fin m => volume.restrict (Set.Icc (0 : ℝ) 9)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul (by positivity), hf]
          exact ENNReal.ofReal_le_ofReal (prod_rpow_nbr_le hn hR0 t)
      _ = ENNReal.ofReal (Real.exp 2 ^ m) * ∫⁻ t, ENNReal.ofReal (boxProd n R t)
            ∂(Measure.pi fun _ : Fin m => volume.restrict (Set.Icc (0 : ℝ) 9)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp 2 ^ m) *
            ENNReal.ofReal (18 * (1 + m / n) ^ (1 / 4 : ℝ)) ^ m := by
          gcongr
          exact lintegral_boxProd_le hn hR hRn m m le_rfl
      _ = _ := by
          have h1 : (0 : ℝ) ≤ 1 + m / n := by positivity
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast h1,
            show (1 / 4 : ℝ) * m = m / 4 by ring]
          ring
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
    hfc.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos hfac, ENNReal.ofReal_natCast,
    ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast m.factorial_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
  exact hord.trans hcube

/-! ### The entropy bound and monotonicity of `L_k` -/

private lemma pow_shift_le (R : ℝ) (hR : 0 ≤ R) (u w : ℕ) :
    (R + u + w) ^ u ≤ (R + u) ^ u * Real.exp w := by
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h; simp
  · have hu : (0 : ℝ) < R + u := by
      have : (0 : ℝ) < u := by exact_mod_cast h
      linarith
    have h1 : R + u + w ≤ (R + u) * Real.exp (w / (R + u)) := by
      have := Real.add_one_le_exp (w / (R + u))
      calc R + u + w = (R + u) * (w / (R + u) + 1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hu.le
    calc (R + u + w) ^ u ≤ ((R + u) * Real.exp (w / (R + u))) ^ u :=
          pow_le_pow_left₀ (by positivity) h1 u
      _ = (R + u) ^ u * Real.exp (u * (w / (R + u))) := by rw [mul_pow, Real.exp_nat_mul]
      _ ≤ _ := by
        gcongr
        rw [← mul_div_assoc, div_le_iff₀ hu]
        have : (0 : ℝ) ≤ w := Nat.cast_nonneg _
        nlinarith

private lemma pow_add_le' (R : ℝ) (hR : 0 ≤ R) (u w : ℕ) :
    (R + u + w) ^ (u + w) ≤ Real.exp (u + w) * ((R + u) ^ u * (R + w) ^ w) := by
  have h1 := pow_shift_le R hR u w
  have h2 := pow_shift_le R hR w u
  rw [add_right_comm] at h2
  rw [pow_add]
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
  rw [Real.exp_add]; ring

private lemma rpow_pow_comm' {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (k : ℕ) : (x ^ a) ^ k = (x ^ k) ^ a := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]

private lemma Lk_pow (n : ℝ) (hn : 0 ≤ n) (k : ℕ) :
    Lk n k ^ k = (n ^ (3 / 4 : ℝ)) ^ k * ((k : ℝ) ^ k * (1 + k / n) ^ k) ^ (1 / 4 : ℝ) := by
  have h1 : (0 : ℝ) ≤ 1 + k / n := by positivity
  unfold Lk
  rw [mul_pow, mul_pow, Real.mul_rpow (by positivity) (by positivity),
    rpow_pow_comm' (Nat.cast_nonneg k), rpow_pow_comm' h1, mul_assoc]

/-- Entropy bound for the scale factors. -/
theorem Lk_mul_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℝ) (k m q : ℕ), 1 ≤ n → q ≤ m →
    Lk n (k + m - q) ^ (k + m - q) * Lk n q ^ q ≤ C ^ (k + m) * (Lk n k ^ k * Lk n m ^ m) := by
  refine ⟨Real.exp 1, Real.one_le_exp zero_le_one, fun n k m q hn hq => ?_⟩
  have hn0 : 0 < n := by linarith
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, P = fun j : ℕ => (j : ℝ) ^ j * (1 + j / n) ^ j := ⟨_, rfl⟩
  have hP0 : ∀ j, 0 ≤ P j := fun j => by rw [hP]; positivity
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = k + m - q := ⟨_, rfl⟩
  have hhq : h + q = k + m := by omega
  rw [← hh]
  have hmono : ∀ a b : ℕ, a ≤ b → P a ≤ (b : ℝ) ^ a * (1 + b / n) ^ a := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only [hP]
    gcongr
  have h1 : P h * P q ≤ P (h + q) := by
    refine (mul_le_mul (hmono h (h + q) (by omega)) (hmono q (h + q) (by omega)) (hP0 _)
      (by positivity)).trans_eq ?_
    simp only [hP, pow_add]; ring
  have h2 : P (k + m) ≤ Real.exp (2 * (k + m)) * (P k * P m) := by
    have a := pow_add_le' 0 le_rfl k m
    have b := pow_add_le' n hn0.le k m
    simp only [zero_add] at a
    have b' : (1 + ((k + m : ℕ) : ℝ) / n) ^ (k + m) ≤
        Real.exp (k + m) * ((1 + k / n) ^ k * (1 + m / n) ^ m) := by
      have e : ∀ x : ℝ, 1 + x / n = (n + x) / n := fun x => by field_simp
      simp only [e, div_pow]
      rw [div_mul_div_comm, ← pow_add, ← mul_div_assoc]
      gcongr
      push_cast
      rw [← add_assoc]; exact b
    have a' : ((k + m : ℕ) : ℝ) ^ (k + m) ≤ Real.exp (k + m) * ((k : ℝ) ^ k * (m : ℝ) ^ m) := by
      push_cast; exact a
    simp only [hP]
    refine (mul_le_mul a' b' (by positivity) (by positivity)).trans_eq ?_
    rw [show (2 : ℝ) * (k + m) = (k + m) + (k + m) by ring, Real.exp_add ((k : ℝ) + m) (k + m)]
    ring
  have h3 : P h * P q ≤ Real.exp (2 * (k + m)) * (P k * P m) := h1.trans (by rw [hhq]; exact h2)
  have eL : ∀ j, Lk n j ^ j = (n ^ (3 / 4 : ℝ)) ^ j * (P j) ^ (1 / 4 : ℝ) := fun j => by
    rw [Lk_pow n hn0.le j, hP]
  rw [eL h, eL q, eL k, eL m]
  have hc : 0 ≤ (n ^ (3 / 4 : ℝ)) ^ (k + m) := by positivity
  calc _ = (n ^ (3 / 4 : ℝ)) ^ (k + m) * (P h * P q) ^ (1 / 4 : ℝ) := by
        rw [← hhq, pow_add, Real.mul_rpow (hP0 _) (hP0 _)]; ring
    _ ≤ (n ^ (3 / 4 : ℝ)) ^ (k + m) *
          (Real.exp (2 * (k + m)) * (P k * P m)) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg (hP0 _) (hP0 _)) h3 (by norm_num)) hc
    _ ≤ _ := by
        rw [Real.mul_rpow (Real.exp_nonneg _) (mul_nonneg (hP0 _) (hP0 _)), ← Real.exp_mul,
          Real.exp_one_pow, Real.mul_rpow (hP0 _) (hP0 _), pow_add (n ^ (3 / 4 : ℝ))]
        have : Real.exp (2 * (k + m) * (1 / 4)) ≤ Real.exp ((k + m : ℕ) : ℝ) := by
          apply Real.exp_le_exp.2
          push_cast
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          linarith
        have h4 := hP0 k
        have h5 := hP0 m
        refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this
          (by positivity)) (by positivity)) (le_of_eq ?_)
        ring

/-! ### Convergence and tail bounds -/

/-- Majorant of the row sum at order `m`. -/
def rowTerm (K ζ n : ℝ) (m : ℕ) : ℝ :=
  (K * ζ) ^ m * Lk n m ^ m / m.factorial * (1 + m / n) ^ ((m : ℝ) / 4)

/-- Summability, exponential bound, and the tail beyond the square of the scale. -/
theorem rowTerm_sum (K ε : ℝ) (hK : 1 ≤ K) (hε : 0 < ε) : ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ (ζ : ℝ) (n : ℕ),
    0 < ζ → ζ ≤ ζ₀ → 1 ≤ n →
      Summable (rowTerm K ζ n) ∧ ∑' m, rowTerm K ζ n m ≤ 3 * Real.exp (ε * n) ∧
      ∑' m, (if n ^ 2 < m then rowTerm K ζ n m else 0) ≤ 2 * (1 / 2 : ℝ) ^ (n ^ 2) := by
  have hK0 : 0 < K := by linarith
  have hmin : 0 < min 1 ε := lt_min one_pos hε
  refine ⟨min 1 ε / (16 * K), by positivity, fun ζ n hζ hζ0 hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hKζ : K * ζ ≤ min 1 ε / 16 := by
    have := mul_le_mul_of_nonneg_left hζ0 hK0.le
    refine this.trans_eq ?_
    field_simp
  have hKζ0 : 0 ≤ K * ζ := (mul_pos hK0 hζ).le
  have hterm : ∀ m, 0 ≤ rowTerm K ζ n m := fun m => by
    unfold rowTerm Lk; positivity
  have hb : ∀ m, rowTerm K ζ n m ≤ (1 / 2) ^ m * Real.exp (ε * n) ∧
      (n ≤ m → rowTerm K ζ n m ≤ (1 / 2) ^ m) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨?_, fun h => absurd h (by omega)⟩
      have : 1 ≤ Real.exp (ε * n) := Real.one_le_exp (by positivity)
      simpa [rowTerm] using this
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = n / m := ⟨_, rfl⟩
    have hx0 : 0 < x := by rw [hx]; positivity
    have hnx : (n : ℝ) = x * m := by rw [hx]; field_simp
    obtain ⟨b, hbdef⟩ : ∃ b : ℝ,
        b = Real.exp 1 * (K * ζ) * (x ^ (3 / 4 : ℝ) * Real.sqrt (1 + 1 / x)) := ⟨_, rfl⟩
    have hb0 : 0 ≤ b := by rw [hbdef]; positivity
    have h1 : rowTerm K ζ n m ≤ b ^ m := by
      have e1 : rowTerm K ζ n m
          = (K * ζ * Lk n m * (1 + m / n) ^ (1 / 4 : ℝ)) ^ m / m.factorial := by
        unfold rowTerm
        have h0 : (0 : ℝ) ≤ 1 + m / n := by positivity
        have : (1 + (m : ℝ) / n) ^ ((m : ℝ) / 4) = ((1 + (m : ℝ) / n) ^ (1 / 4 : ℝ)) ^ m := by
          rw [← Real.rpow_mul_natCast h0]; ring_nf
        rw [this, mul_pow (K * ζ * Lk n m), mul_pow (K * ζ)]
        ring
      have e2 : K * ζ * Lk n m * (1 + m / n) ^ (1 / 4 : ℝ) * Real.exp 1 = b * m := by
        have hw : 1 + (m : ℝ) / n = 1 + 1 / x := by rw [hx]; field_simp
        have hs : (1 + 1 / x) ^ (1 / 4 : ℝ) * (1 + 1 / x) ^ (1 / 4 : ℝ) = Real.sqrt (1 + 1 / x) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
        have hp : (n : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) * m := by
          rw [hnx, Real.mul_rpow hx0.le hm0.le, mul_assoc, ← Real.rpow_add hm0]; norm_num
        unfold Lk
        rw [hbdef, hw, ← hs]
        calc _ = (K * ζ) * ((n : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) *
              ((1 + 1 / x) ^ (1 / 4 : ℝ) * (1 + 1 / x) ^ (1 / 4 : ℝ)) * Real.exp 1 := by ring
          _ = _ := by rw [hp]; ring
      have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
      rw [e1, div_le_iff₀ hfac]
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = K * ζ * Lk n m * (1 + m / n) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
      rw [← hy] at e2 ⊢
      have h3 : (m : ℝ) ^ m ≤ Real.exp m * m.factorial := by
        have := Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm0.le m
        rwa [div_le_iff₀ hfac] at this
      have h4 : y ^ m * Real.exp m = b ^ m * (m : ℝ) ^ m := by
        rw [← mul_pow b, ← e2, mul_pow, Real.exp_one_pow]
      refine le_of_mul_le_mul_right ?_ (Real.exp_pos m)
      rw [h4, mul_assoc, mul_comm (m.factorial : ℝ)]
      exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hb0 m)
    have he : Real.exp 1 * (K * ζ) ≤ 3 * (min 1 ε / 16) :=
      mul_le_mul Real.exp_one_lt_three.le hKζ hKζ0 (by norm_num)
    have he0 : 0 ≤ Real.exp 1 * (K * ζ) := mul_nonneg (Real.exp_nonneg _) hKζ0
    have hsmall : x ≤ 1 → b ≤ 1 / 2 := by
      intro hx1
      have h5 : x ^ (3 / 4 : ℝ) * Real.sqrt (1 + 1 / x)
          = x ^ (1 / 4 : ℝ) * Real.sqrt (x + 1) := by
        have : x ^ (3 / 4 : ℝ) = x ^ (1 / 4 : ℝ) * Real.sqrt x := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
        rw [this, mul_assoc, ← Real.sqrt_mul hx0.le]
        congr 2
        field_simp
      have h6 : x ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by norm_num)
      have h7 : Real.sqrt (x + 1) ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith
      have h8 : x ^ (1 / 4 : ℝ) * Real.sqrt (x + 1) ≤ 1 * (3 / 2) :=
        mul_le_mul h6 h7 (Real.sqrt_nonneg _) zero_le_one
      rw [hbdef, h5]
      refine (mul_le_mul he h8 (by positivity) (by positivity)).trans ?_
      have := min_le_left 1 ε
      linarith
    have hlarge : 1 ≤ x → b ≤ Real.exp (ε * x) / 2 := by
      intro hx1
      have h6 : x ^ (3 / 4 : ℝ) ≤ x := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (show (3 / 4 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at this
      have h7 : Real.sqrt (1 + 1 / x) ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx1
        linarith
      have h8 : x ^ (3 / 4 : ℝ) * Real.sqrt (1 + 1 / x) ≤ x * (3 / 2) :=
        mul_le_mul h6 h7 (Real.sqrt_nonneg _) hx0.le
      have h9 : b ≤ 3 * (min 1 ε / 16) * (x * (3 / 2)) := by
        rw [hbdef]
        exact mul_le_mul he h8 (by positivity) (by positivity)
      have h10 : min 1 ε * x ≤ ε * x := mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le
      have h11 := Real.add_one_le_exp (ε * x)
      have h12 : 0 ≤ min 1 ε * x := mul_nonneg hmin.le hx0.le
      nlinarith
    have hhalf : n ≤ m → rowTerm K ζ n m ≤ (1 / 2) ^ m := by
      intro h
      have : x ≤ 1 := by
        rw [hx, div_le_one hm0]; exact_mod_cast h
      exact h1.trans (pow_le_pow_left₀ hb0 (hsmall this) m)
    refine ⟨?_, hhalf⟩
    rcases le_or_gt n m with h | h
    · refine (hhalf h).trans (le_mul_of_one_le_right (by positivity) ?_)
      exact Real.one_le_exp (by positivity)
    · have : 1 ≤ x := by
        rw [hx, one_le_div hm0]; exact_mod_cast h.le
      refine (h1.trans (pow_le_pow_left₀ hb0 (hlarge this) m)).trans_eq ?_
      rw [div_pow, ← Real.exp_nat_mul, hnx, one_div_pow]
      rw [show (m : ℝ) * (ε * x) = ε * (x * m) by ring]
      ring
  have hg : Summable fun m : ℕ => (1 / 2 : ℝ) ^ m * Real.exp (ε * n) :=
    summable_geometric_two.mul_right _
  have hs : Summable (rowTerm K ζ n) := hg.of_nonneg_of_le hterm fun m => (hb m).1
  refine ⟨hs, ?_, ?_⟩
  · refine (hs.tsum_le_tsum (fun m => (hb m).1) hg).trans ?_
    rw [tsum_mul_right, tsum_geometric_two]
    have := (Real.exp_pos (ε * n)).le
    linarith
  · obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun m => if n ^ 2 < m then rowTerm K ζ n m else 0 :=
      ⟨_, rfl⟩
    have hfa : ∀ m, (if n ^ 2 < m then rowTerm K ζ n m else 0) = f m := fun m => by rw [hf]
    simp only [hfa]
    have hf0 : ∀ m, 0 ≤ f m := fun m => by
      rw [hf]; dsimp only; split_ifs; exacts [hterm m, le_rfl]
    have hfs : Summable f := hs.of_nonneg_of_le hf0 (fun m => by
      rw [hf]; dsimp only; split_ifs; exacts [le_rfl, hterm m])
    rw [← hfs.sum_add_tsum_nat_add (n ^ 2)]
    have h0 : ∑ i ∈ Finset.range (n ^ 2), f i = 0 := Finset.sum_eq_zero fun i hi => by
      have := Finset.mem_range.1 hi
      rw [hf]; dsimp only; rw [ite_eq_right (by omega)]
    rw [h0, zero_add]
    have hg2 : Summable fun i : ℕ => (1 / 2 : ℝ) ^ i * (1 / 2) ^ (n ^ 2) :=
      summable_geometric_two.mul_right _
    refine (((summable_nat_add_iff (n ^ 2)).2 hfs).tsum_le_tsum (fun i => ?_) hg2).trans_eq ?_
    · rw [hf]; dsimp only
      split_ifs with h
      · have : n ≤ i + n ^ 2 := by
          have := Nat.le_self_pow two_ne_zero n
          omega
        rw [← pow_add]
        exact (hb _).2 this
      · positivity
    · rw [tsum_mul_right, tsum_geometric_two]

/-! ### The small factors -/

/-- The factor coming from the one-forms `y_i`. -/
theorem small_factor (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) : ∃ (c : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ a : ℕ, 1 ≤ a →
    (C * (n : ℝ) ^ (9 / 8 : ℝ) / Real.sqrt a) ^ a ≤
      Real.exp (c * (n : ℝ) ^ (1 / 2 : ℝ)) * (ε * Lk n a) ^ a := by
  refine ⟨(C / ε) ^ (4 / 3 : ℝ), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn a ha
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (C / ε) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hkey : C * (n : ℝ) ^ (9 / 8 : ℝ) / Real.sqrt a
      = (ε * ((n : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ))) * (z / a) ^ (3 / 4 : ℝ) := by
    have h1 : z ^ (3 / 4 : ℝ) = C / ε * (n : ℝ) ^ (3 / 8 : ℝ) := by
      have hCe : 0 ≤ C / ε := by positivity
      rw [hz, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hCe,
        ← Real.rpow_mul hn0.le]
      norm_num
    have h2 : (n : ℝ) ^ (9 / 8 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have h3 : (a : ℝ) ^ (3 / 4 : ℝ) = (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt a := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha0]; norm_num
    rw [Real.div_rpow hz0 ha0.le, h1, h2, h3]
    have : (a : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
    have : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha0).ne'
    field_simp
  have h4 : ((z / a) ^ (3 / 4 : ℝ)) ^ a ≤ Real.exp z := by
    have hza : 0 ≤ z / a := by positivity
    rw [rpow_pow_comm' hza]
    have h5 : (z / a) ^ a ≤ Real.exp z := by
      rw [div_pow]
      refine le_trans ?_ (Real.pow_div_factorial_le_exp z hz0 a)
      gcongr
      exact_mod_cast Nat.factorial_le_pow a
    calc ((z / a) ^ a) ^ (3 / 4 : ℝ) ≤ (Real.exp z) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h5 (by norm_num)
      _ = Real.exp (z * (3 / 4)) := by rw [← Real.exp_mul]
      _ ≤ Real.exp z := Real.exp_le_exp.2 (by linarith)
  have h6 : (n : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ) ≤ Lk n a := by
    unfold Lk
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ?_ (by norm_num))
    have : (0 : ℝ) ≤ a / n := by positivity
    linarith
  rw [hkey, mul_pow, mul_comm (Real.exp _), ← hz]
  have h7 : 0 ≤ ε * ((n : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ)) := by positivity
  have h8 : ε * ((n : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ)) ≤ ε * Lk n a :=
    mul_le_mul_of_nonneg_left h6 hε.le
  exact mul_le_mul (pow_le_pow_left₀ h7 h8 a) h4 (by positivity) (pow_nonneg (h7.trans h8) a)

/-- The factor coming from `dt_i ∧ β`. -/
theorem small_factor' (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) : ∀ᶠ n : ℕ in Filter.atTop, ∀ a : ℕ, 1 ≤ a →
    (C * (n : ℝ) ^ (9 / 8 : ℝ) * Real.sqrt a) ^ a ≤ (ε * Lk n (2 * a)) ^ (2 * a) := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop (C / ε ^ 2), Filter.eventually_ge_atTop 1] with n hn hn1 a ha
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  simp only [Function.comp_apply] at hn
  rw [pow_mul]
  have hC0 : 0 ≤ C * (n : ℝ) ^ (9 / 8 : ℝ) * Real.sqrt a := by positivity
  refine pow_le_pow_left₀ hC0 ?_ a
  have hL : (n : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ) ≤ Lk n (2 * a) := by
    unfold Lk
    push_cast
    have h1 : (0 : ℝ) ≤ 2 * a / n := by positivity
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 1 + 2 * a / n) (by norm_num)))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow ha0.le (by linarith) (by norm_num)
  have h2 : ((n : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ)) ^ 2
      = (n : ℝ) ^ (9 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt a := by
    rw [mul_pow, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_mul_natCast ha0.le,
      ← Real.rpow_add hn0, Real.sqrt_eq_rpow]
    norm_num
  calc C * (n : ℝ) ^ (9 / 8 : ℝ) * Real.sqrt a
      = ε ^ 2 * ((n : ℝ) ^ (9 / 8 : ℝ) * (C / ε ^ 2) * Real.sqrt a) := by field_simp
    _ ≤ ε ^ 2 * ((n : ℝ) ^ (9 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt a) := by gcongr
    _ = (ε * ((n : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ^ (1 / 4 : ℝ))) ^ 2 := by rw [mul_pow, h2]
    _ ≤ (ε * Lk n (2 * a)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL hε.le) 2

end Bost.An
