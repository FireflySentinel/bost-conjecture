import Bost.An.Interface
import Bost.An.Pf.Prod
import Bost.An.Pf.Sums

/-!
# Products of curvatures at different times

`M_s = (Hilbert–Schmidt part) + (banded part)`; both parts are put into one Hilbert space, so that no
expansion into types is necessary.  `abs_prod_curv_le` has the shape of `ConnEst.curv`.
-/

open scoped BigOperators RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace Bost.An

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem foldr_eq_prod (L : List (Gr ℝ)) : L.foldr (· * ·) 1 = L.prod := (List.prod_eq_foldr).symm

theorem foldr_eq_prod' (L : List (Gr ℝ)) : L.foldr (fun x y => x * y) 1 = L.prod :=
  foldr_eq_prod L

/-- (8.2): products of different banded antisymmetric matrices. -/
theorem abs_prod_raw_le {σ : Type*} (ss : List σ) (I : Finset ℤ) (hI : I.card = 2 * ss.length)
    (N : σ → ℤ → ℤ → ℝ) (c m : ℤ → ℝ) (hN : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, N s i j = -N s j i)
    (hc : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, |N s i j| ≤ c i) (hm0 : ∀ i ∈ I, 0 < m i)
    (hm : ∀ s ∈ ss, ∀ i ∈ I, ((I.filter fun j => N s i j ≠ 0).card : ℝ) ≤ m i) :
    |(ss.map fun s => Gr.twoForm (N s)).prod I| ≤
      √I.card ^ I.card * ∏ i ∈ I, (√(c i) * m i ^ (1 / 4 : ℝ)) := by
  set d : ℤ → ℝ := fun i => √(c i) * m i ^ (1 / 4 : ℝ) * 1 with hd
  have hd0 : ∀ i ∈ I, 0 ≤ d i := fun i hi => by
    have := (hm0 i hi).le
    positivity
  have hz : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, d i * d j = 0 → N s i j = 0 := by
    intro s hs i hi j hj h
    have key : ∀ i ∈ I, ∀ j ∈ I, d i = 0 → N s i j = 0 := fun i hi j hj h => by
      have h1 : m i ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hm0 i hi) _).ne'
      have h2 : √(c i) = 0 := by
        simp only [hd, mul_one] at h
        exact (mul_eq_zero.1 h).resolve_right h1
      have h3 := hc s hs i hi j hj
      exact abs_nonpos_iff.1 (h3.trans (Real.sqrt_eq_zero'.1 h2))
    rcases mul_eq_zero.1 h with h | h
    · exact key i hi j hj h
    · rw [hN s hs i hi j hj, key j hj i hi h, neg_zero]
  have h := abs_prod_twoForm_le ss I hI (rawVec I d) (fun s => rawForm I d (N s))
    (fun _ => I.card / (4 * 1 ^ 4)) (fun _ _ => by positivity)
    (fun s hs => hsq_rawForm I (N s) c m one_pos (hN s hs) (hc s hs) hm0 (hm s hs)) N
    (fun s hs i hi j hj _ => by
      rw [rawForm_rawVec I d (N s) hi hj (hz s hs i hi j hj),
        rawForm_rawVec I d (N s) hj hi (hz s hs j hj i hi), hN s hs j hj i hi]
      ring)
  refine h.trans ?_
  rw [mul_comm]
  have h1 : ∏ i ∈ I, ‖rawVec I d i‖ = ∏ i ∈ I, (√(c i) * m i ^ (1 / 4 : ℝ)) :=
    Finset.prod_congr rfl fun i hi => by
      rw [norm_rawVec I d hi, abs_of_nonneg (hd0 i hi)]
      simp only [hd, mul_one]
  rw [h1, List.map_const', List.prod_replicate]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i hi => by
    have := (hm0 i hi).le
    positivity)
  conv_rhs => rw [hI, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [sq, hI]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  have : (0 : ℝ) ≤ ((2 * ss.length : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Products of sums of a Hilbert–Schmidt form and a banded matrix. -/
theorem abs_prod_mixed_le {σ : Type*} (ss : List σ) (I : Finset ℤ) (hI : I.card = 2 * ss.length)
    (X : ℤ → E) (B : σ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hB : ∀ s ∈ ss, HSq (B s) (κ ^ 2))
    (N : σ → ℤ → ℤ → ℝ) (c m : ℤ → ℝ) (hN : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, N s i j = -N s j i)
    (hc : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, |N s i j| ≤ c i) (hm0 : ∀ i ∈ I, 0 < m i)
    (hm : ∀ s ∈ ss, ∀ i ∈ I, ((I.filter fun j => N s i j ≠ 0).card : ℝ) ≤ m i)
    (M : σ → ℤ → ℤ → ℝ) (hM : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, i < j →
      M s i j = B s (X i) (X j) - B s (X j) (X i) + N s i j) :
    |(ss.map fun s => Gr.twoForm (M s)).prod I| ≤ (κ + 1) ^ I.card *
      ∏ i ∈ I, ((I.card : ℝ) ^ (1 / 4 : ℝ) * ‖X i‖ +
        (I.card : ℝ) ^ (1 / 2 : ℝ) * (√(c i) * m i ^ (1 / 4 : ℝ))) := by
  rcases Nat.eq_zero_or_pos I.card with h0 | h0
  · have hs : ss = [] := List.length_eq_zero_iff.1 (by omega)
    have hI0 : I = ∅ := Finset.card_eq_zero.1 h0
    subst hs; subst hI0
    simp [Gr.one_apply]
  have hk : (0 : ℝ) < I.card := by exact_mod_cast h0
  set k : ℝ := (I.card : ℝ) with hkdef
  set t : ℝ := k ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hk _
  have ht2 : t ^ 2 = √k := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hk.le, Real.sqrt_eq_rpow]; norm_num
  have ht4 : t ^ 4 = k := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2, Real.sq_sqrt hk.le]
  set d : ℤ → ℝ := fun i => √(c i) * m i ^ (1 / 4 : ℝ) * t ^ 2 with hd
  have hd0 : ∀ i ∈ I, 0 ≤ d i := fun i hi => by
    have := (hm0 i hi).le
    positivity
  have hz : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, d i * d j = 0 → N s i j = 0 := by
    intro s hs i hi j hj h
    have key : ∀ i ∈ I, ∀ j ∈ I, d i = 0 → N s i j = 0 := fun i hi j hj h => by
      have h1 : m i ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hm0 i hi) _).ne'
      have h2 : √(c i) = 0 := by
        simp only [hd] at h
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (pow_pos ht0 2).ne')).resolve_right h1
      have h3 := hc s hs i hi j hj
      exact abs_nonpos_iff.1 (h3.trans (Real.sqrt_eq_zero'.1 h2))
    rcases mul_eq_zero.1 h with h | h
    · exact key i hi j hj h
    · rw [hN s hs i hi j hj, key j hj i hi h, neg_zero]
  have h := abs_prod_twoForm_le ss I hI (fun i => pairVec (t • X i) (rawVec I d i))
    (fun s => pairForm ((t ^ 2)⁻¹ • B s) (rawForm I d (N s)))
    (fun _ => ((t ^ 2)⁻¹) ^ 2 * κ ^ 2 + I.card / (4 * (t ^ 2) ^ 4)) (fun _ _ => by positivity)
    (fun s hs => hsq_pairForm (by positivity) (by positivity) ((hB s hs).smul _)
      (hsq_rawForm I (N s) c m (by positivity) (hN s hs) (hc s hs) hm0 (hm s hs))) M
    (fun s hs i hi j hj hij => by
      simp only [pairForm_pairVec]
      rw [rawForm_rawVec I d (N s) hi hj (hz s hs i hi j hj),
        rawForm_rawVec I d (N s) hj hi (hz s hs j hj i hi), hN s hs j hj i hi, hM s hs i hi j hj hij]
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
      field_simp
      ring)
  refine h.trans ?_
  rw [mul_comm, List.map_const', List.prod_replicate]
  have h1 : √I.card * √(((t ^ 2)⁻¹) ^ 2 * κ ^ 2 + I.card / (4 * (t ^ 2) ^ 4)) ≤ κ + 1 := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← hkdef]
    have : k * (((t ^ 2)⁻¹) ^ 2 * κ ^ 2 + k / (4 * (t ^ 2) ^ 4)) = κ ^ 2 + 1 / 4 := by
      rw [← ht4]; field_simp
    rw [this]
    nlinarith
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
    have hmi := (hm0 i hi).le
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_pairVec_sq, norm_smul, norm_rawVec I d hi, abs_of_nonneg (hd0 i hi), Real.norm_eq_abs,
      abs_of_pos ht0]
    have h3 : k ^ (1 / 2 : ℝ) = t ^ 2 := by rw [ht2, Real.sqrt_eq_rpow]
    have h4 : d i = k ^ (1 / 2 : ℝ) * (√(c i) * m i ^ (1 / 4 : ℝ)) := by
      rw [h3]; simp only [hd]; ring
    rw [← h4]
    have := mul_nonneg (mul_nonneg ht0.le (norm_nonneg (X i))) (hd0 i hi)
    nlinarith

theorem vth_nonneg (x : ℝ) : 0 ≤ vth x := le_max_left _ _

theorem vth_of_le {x : ℝ} (hx : x ≤ 2) : vth x = 1 := by
  unfold vth
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem nbr_nonneg (n R : ℝ) (v : ℤ → ℝ) (I : Finset ℤ) (i : ℤ) : 0 ≤ nbr n R v I i :=
  Finset.sum_nonneg fun _ _ => vth_nonneg _

theorem one_le_nbr (n R : ℝ) (v : ℤ → ℝ) {I : Finset ℤ} {i : ℤ} (hi : i ∈ I) :
    1 ≤ nbr n R v I i := by
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j => vth (n * |v i - v j| / R))
    (fun _ _ => vth_nonneg _) hi)
  rw [vth_of_le (by simp)]

theorem card_le_nbr (n R : ℝ) (v : ℤ → ℝ) (I : Finset ℤ) (i : ℤ) (P : ℤ → Prop) [DecidablePred P]
    (h : ∀ j ∈ I, P j → n * |v i - v j| / R ≤ 2) : ((I.filter P).card : ℝ) ≤ nbr n R v I i := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun j hj => ?_
  split_ifs with hP
  · rw [vth_of_le (h j hj hP)]; simp
  · exact vth_nonneg _

theorem one_le_ell {H : Type} [Group H] (L : WordLen H) (b : ℤ → H) (i : ℤ) : 1 ≤ ell L b i := by
  unfold ell
  have : (0 : ℝ) ≤ L.len ((b i)⁻¹ * b (i + 1)) := Nat.cast_nonneg _
  linarith

theorem Lk_nonneg {n : ℝ} (hn : 0 ≤ n) (k : ℕ) : 0 ≤ Lk n k := by unfold Lk; positivity

theorem Lk_mono {n : ℝ} (hn : 0 < n) {k k' : ℕ} (h : k ≤ k') : Lk n k ≤ Lk n k' := by
  unfold Lk
  have : (k : ℝ) ≤ k' := by exact_mod_cast h
  gcongr

variable {H : Type} [Group H]

/-- The curvature bound.  `X`, `B` carry the smooth layers and the last layer,
`N` is the raw layer. -/
theorem abs_prod_curv_le (L : WordLen H) {n R : ℝ} (hn : 0 < n) (hR : 1 ≤ R) (v : ℤ → ℝ) (b : ℤ → H)
    {σ : Type*} (ss : List σ) (I : Finset ℤ) (hI : I.card = 2 * ss.length)
    (X : ℤ → E) {ε : ℝ} (hε : 0 ≤ ε) (hX : ∀ i ∈ I, ‖X i‖ ≤ ε * n ^ (3 / 4 : ℝ) * ell L b i)
    (B : σ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hB : ∀ s ∈ ss, HSq (B s) (κ ^ 2))
    (N : σ → ℤ → ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hN : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, N s i j = -N s j i)
    (hc : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, |N s i j| ≤ C * n / R * ell L b i)
    (hm : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, N s i j ≠ 0 → n * |v i - v j| / R ≤ 2)
    (M : σ → ℤ → ℤ → ℝ) (hM : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, i < j →
      M s i j = B s (X i) (X j) - B s (X j) (X i) + N s i j) :
    |((ss.map fun s => Gr.twoForm (M s)).foldr (· * ·) 1 : Gr ℝ) I| ≤
      ((κ + 1) * (ε + √C * R ^ (-(1 / 4) : ℝ)) * Lk n I.card) ^ I.card * Wt L n R v b I := by
  have hR0 : 0 < R := by linarith
  rw [foldr_eq_prod]
  refine (abs_prod_mixed_le ss I hI X B hκ hB N (fun i => C * n / R * ell L b i)
    (fun i => nbr n R v I i) hN hc (fun i hi => one_pos.trans_le (one_le_nbr n R v hi))
    (fun s hs i hi => card_le_nbr n R v I i _ (hm s hs i hi)) M hM).trans ?_
  rw [mul_assoc, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Wt, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by
    have := nbr_nonneg n R v I i
    positivity) fun i hi => ?_
  set k : ℝ := (I.card : ℝ) with hk
  set l := ell L b i with hl
  set m := nbr n R v I i with hmdef
  have hl1 : 1 ≤ l := one_le_ell L b i
  have hm1 : 1 ≤ m := one_le_nbr n R v hi
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set w := (1 + m / R) ^ (1 / 4 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by have : 0 ≤ m / R := by positivity
                                           linarith) (by norm_num)
  have hL : Lk n I.card = n ^ (3 / 4 : ℝ) * k ^ (1 / 4 : ℝ) * (1 + k / n) ^ (1 / 4 : ℝ) := rfl
  have e1 : k ^ (1 / 4 : ℝ) * ‖X i‖ ≤ ε * Lk n I.card * (l * w) := by
    have h1 : 1 ≤ (1 + k / n) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by have : 0 ≤ k / n := by positivity
                           linarith) (by norm_num)
    calc k ^ (1 / 4 : ℝ) * ‖X i‖ ≤ k ^ (1 / 4 : ℝ) * (ε * n ^ (3 / 4 : ℝ) * l) :=
          mul_le_mul_of_nonneg_left (hX i hi) (by positivity)
      _ = ε * (n ^ (3 / 4 : ℝ) * k ^ (1 / 4 : ℝ) * 1) * (l * 1) := by ring
      _ ≤ ε * (n ^ (3 / 4 : ℝ) * k ^ (1 / 4 : ℝ) * (1 + k / n) ^ (1 / 4 : ℝ)) * (l * w) := by gcongr
  have e2 : k ^ (1 / 2 : ℝ) * (√(C * n / R * l) * m ^ (1 / 4 : ℝ)) ≤
      √C * R ^ (-(1 / 4) : ℝ) * Lk n I.card * (l * w) := by
    have a1 : √(C * n / R * l) ≤ √C * (n ^ (1 / 2 : ℝ) * R ^ (-(1 / 2) : ℝ)) * l := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_mul hC,
        Real.rpow_neg hR0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_assoc √C]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have a2 : m ^ (1 / 4 : ℝ) ≤ R ^ (1 / 4 : ℝ) * w := by
      rw [hw, ← Real.mul_rpow hR0.le (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [mul_add, mul_div_cancel₀ _ hR0.ne']
      linarith
    have a3 : k ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) ≤
        n ^ (3 / 4 : ℝ) * k ^ (1 / 4 : ℝ) * (1 + k / n) ^ (1 / 4 : ℝ) := by
      have b1 : k ^ (1 / 2 : ℝ) = k ^ (1 / 4 : ℝ) * k ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg hk0 (by norm_num) (by norm_num)]; norm_num
      have b2 : n ^ (3 / 4 : ℝ) = n ^ (1 / 2 : ℝ) * n ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hn]; norm_num
      have b3 : k ^ (1 / 4 : ℝ) ≤ n ^ (1 / 4 : ℝ) * (1 + k / n) ^ (1 / 4 : ℝ) := by
        rw [← Real.mul_rpow hn.le (by positivity)]
        refine Real.rpow_le_rpow hk0 ?_ (by norm_num)
        rw [mul_add, mul_div_cancel₀ _ hn.ne']
        linarith
      calc k ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)
          = n ^ (1 / 2 : ℝ) * k ^ (1 / 4 : ℝ) * k ^ (1 / 4 : ℝ) := by rw [b1]; ring
        _ ≤ n ^ (1 / 2 : ℝ) * k ^ (1 / 4 : ℝ) * (n ^ (1 / 4 : ℝ) * (1 + k / n) ^ (1 / 4 : ℝ)) := by
            gcongr
        _ = _ := by rw [b2]; ring
    have a4 : R ^ (-(1 / 2) : ℝ) * R ^ (1 / 4 : ℝ) = R ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_add hR0]; norm_num
    calc k ^ (1 / 2 : ℝ) * (√(C * n / R * l) * m ^ (1 / 4 : ℝ))
        ≤ k ^ (1 / 2 : ℝ) * ((√C * (n ^ (1 / 2 : ℝ) * R ^ (-(1 / 2) : ℝ)) * l) *
            (R ^ (1 / 4 : ℝ) * w)) := by gcongr
      _ = √C * (R ^ (-(1 / 2) : ℝ) * R ^ (1 / 4 : ℝ)) * (k ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)) *
            (l * w) := by ring
      _ ≤ √C * R ^ (-(1 / 4) : ℝ) * (n ^ (3 / 4 : ℝ) * k ^ (1 / 4 : ℝ) *
            (1 + k / n) ^ (1 / 4 : ℝ)) * (l * w) := by rw [a4]; gcongr
  calc _ ≤ ε * Lk n I.card * (l * w) + √C * R ^ (-(1 / 4) : ℝ) * Lk n I.card * (l * w) :=
        add_le_add e1 e2
    _ = _ := by ring

end Bost.An
