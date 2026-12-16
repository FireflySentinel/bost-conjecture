import Bost.An.Pf.Curv

/-!
# Products in the weights `(c L_k)^k W(I)`

Submultiplicativity of the weight, and the expansion of a product of sums by types and subsets.
-/

open scoped BigOperators

noncomputable section

namespace Bost.An

variable {H : Type} [Group H]

theorem Wt_nonneg (L : WordLen H) {n R : ℝ} (hR : 0 ≤ R) (v : ℤ → ℝ) (b : ℤ → H) (I : Finset ℤ) :
    0 ≤ Wt L n R v b I :=
  Finset.prod_nonneg fun i _ => by
    have := nbr_nonneg n R v I i
    have := one_le_ell L b i
    positivity

theorem Wt_mul_le (L : WordLen H) {n R : ℝ} (hR : 0 ≤ R) (v : ℤ → ℝ) (b : ℤ → H) {I J : Finset ℤ}
    (hJ : J ⊆ I) : Wt L n R v b J * Wt L n R v b (I \ J) ≤ Wt L n R v b I := by
  have key : ∀ J ⊆ I, Wt L n R v b J ≤
      ∏ i ∈ J, (ell L b i * (1 + nbr n R v I i / R) ^ (1 / 4 : ℝ)) := fun J hJ => by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have := nbr_nonneg n R v J i
      have := one_le_ell L b i
      positivity
    · have h1 := nbr_nonneg n R v J i
      have h2 : nbr n R v J i ≤ nbr n R v I i :=
        Finset.sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ => vth_nonneg _
      have h3 := one_le_ell L b i
      gcongr
  refine (mul_le_mul (key J hJ) (key _ Finset.sdiff_subset) (Wt_nonneg L hR v b _)
    ((Wt_nonneg L hR v b _).trans (key J hJ))).trans (le_of_eq ?_)
  rw [mul_comm, Wt]
  exact Finset.prod_sdiff hJ

/-- The weight `(c L_k)^k W(I)`, `k = |I|`. -/
def wgt (L : WordLen H) (n R : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (c : ℝ) (I : Finset ℤ) : ℝ :=
  (c * Lk n I.card) ^ I.card * Wt L n R v b I

theorem wgt_nonneg (L : WordLen H) {n R : ℝ} (hn : 0 ≤ n) (hR : 0 ≤ R) (v : ℤ → ℝ) (b : ℤ → H)
    {c : ℝ} (hc : 0 ≤ c) (I : Finset ℤ) : 0 ≤ wgt L n R v b c I :=
  mul_nonneg (pow_nonneg (mul_nonneg hc (Lk_nonneg hn _)) _) (Wt_nonneg L hR v b I)

theorem wgt_mul_le (L : WordLen H) {n R : ℝ} (hn : 0 < n) (hR : 0 ≤ R) (v : ℤ → ℝ) (b : ℤ → H)
    {c : ℝ} (hc : 0 ≤ c) {I J : Finset ℤ} (hJ : J ⊆ I) :
    wgt L n R v b c J * wgt L n R v b c (I \ J) ≤ wgt L n R v b c I := by
  have key : ∀ J ⊆ I, (c * Lk n J.card) ^ J.card ≤ (c * Lk n I.card) ^ J.card := fun J hJ =>
    pow_le_pow_left₀ (mul_nonneg hc (Lk_nonneg hn.le _))
      (mul_le_mul_of_nonneg_left (Lk_mono hn (Finset.card_le_card hJ)) hc) _
  have h0 : ∀ k, 0 ≤ c * Lk n k := fun k => mul_nonneg hc (Lk_nonneg hn.le k)
  have hcard : J.card + (I \ J).card = I.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hJ
  calc wgt L n R v b c J * wgt L n R v b c (I \ J)
      = ((c * Lk n J.card) ^ J.card * (c * Lk n (I \ J).card) ^ (I \ J).card) *
          (Wt L n R v b J * Wt L n R v b (I \ J)) := by unfold wgt; ring
    _ ≤ ((c * Lk n I.card) ^ J.card * (c * Lk n I.card) ^ (I \ J).card) * Wt L n R v b I :=
        mul_le_mul
          (mul_le_mul (key J hJ) (key _ Finset.sdiff_subset) (pow_nonneg (h0 _) _)
            (pow_nonneg (h0 _) _))
          (Wt_mul_le L hR v b hJ)
          (mul_nonneg (Wt_nonneg L hR v b _) (Wt_nonneg L hR v b _))
          (mul_nonneg (pow_nonneg (h0 _) _) (pow_nonneg (h0 _) _))
    _ = wgt L n R v b c I := by rw [← pow_add, hcard]; rfl

theorem abs_mul_apply_le (f g : Gr ℝ) (I : Finset ℤ) :
    |(f * g) I| ≤ ∑ J ∈ I.powerset, |f J| * |g (I \ J)| := by
  rw [Gr.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => le_of_eq ?_)
  rw [zsmul_eq_mul, abs_mul, abs_mul]
  simp

/-- A product of two forms bounded by the weight; the choice of the subset costs `2^|I|`. -/
theorem abs_mul_le_wgt (L : WordLen H) {n R : ℝ} (hn : 0 < n) (hR : 0 ≤ R) (v : ℤ → ℝ) (b : ℤ → H)
    {c : ℝ} (hc : 0 ≤ c) {F G : ℝ} (hF : 0 ≤ F) {f g : Gr ℝ} {I : Finset ℤ}
    (hf : ∀ J ⊆ I, |f J| ≤ F * wgt L n R v b c J) (hg : ∀ J ⊆ I, |g J| ≤ G * wgt L n R v b c J) :
    |(f * g) I| ≤ 2 ^ I.card * (F * G * wgt L n R v b c I) := by
  refine (abs_mul_apply_le f g I).trans ?_
  have h0 := fun J => wgt_nonneg L hn.le hR v b hc J
  by_cases hG : 0 ≤ G
  · have : ∀ J ∈ I.powerset, |f J| * |g (I \ J)| ≤ F * G * wgt L n R v b c I := fun J hJ => by
      have hJ' := Finset.mem_powerset.1 hJ
      calc |f J| * |g (I \ J)| ≤ (F * wgt L n R v b c J) * (G * wgt L n R v b c (I \ J)) :=
            mul_le_mul (hf J hJ') (hg _ Finset.sdiff_subset) (abs_nonneg _) (mul_nonneg hF (h0 _))
        _ = F * G * (wgt L n R v b c J * wgt L n R v b c (I \ J)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (wgt_mul_le L hn hR v b hc hJ') (mul_nonneg hF hG)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast; rfl
  · exfalso
    have h1 := (abs_nonneg _).trans (hg ∅ (Finset.empty_subset _))
    have h2 : wgt L n R v b c ∅ = 1 := by simp [wgt, Wt]
    rw [h2, mul_one] at h1
    exact hG h1

/-- Expansion of `∏ (A_s + B_s)` by types. -/
theorem prod_add_expand {σ : Type*} (A B : σ → Gr ℝ) (ss : List σ)
    (hcomm : ∀ s ∈ ss, ∀ t ∈ ss, Commute (B s) (A t)) :
    ∃ T : List (List σ × List σ), T.length = 2 ^ ss.length ∧
      (∀ p ∈ T, p.1.Sublist ss ∧ p.2.Sublist ss) ∧
      (ss.map fun s => A s + B s).prod =
        (T.map fun p => (p.1.map A).prod * (p.2.map B).prod).sum := by
  induction ss with
  | nil => exact ⟨[([], [])], by simp, by simp, by simp⟩
  | cons s ss ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih fun t ht u hu => hcomm t (by simp [ht]) u (by simp [hu])
    refine ⟨T.map (fun p => (s :: p.1, p.2)) ++ T.map fun p => (p.1, s :: p.2), ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_map, List.length_map, h1, List.length_cons]; ring
    · intro p hp
      rw [List.mem_append, List.mem_map, List.mem_map] at hp
      rcases hp with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨(h2 r hr).1.cons_cons s, (h2 r hr).2.cons s⟩
      · exact ⟨(h2 r hr).1.cons s, (h2 r hr).2.cons_cons s⟩
    · rw [List.map_cons, List.prod_cons, h3, add_mul, List.map_append, List.sum_append,
        ← List.sum_map_mul_left, ← List.sum_map_mul_left, List.map_map, List.map_map]
      congr 1
      · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
        simp [mul_assoc]
      · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
        have hc : Commute (B s) (p.1.map A).prod := Commute.list_prod_right _ _ fun x hx => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
          exact hcomm s (by simp) t (by simp [(h2 p hp).1.subset ht])
        simp only [Function.comp_apply, List.map_cons, List.prod_cons]
        rw [← mul_assoc, hc.eq, mul_assoc]

theorem abs_list_sum_apply_le (T : List (Gr ℝ)) (I : Finset ℤ) {D : ℝ} (h : ∀ f ∈ T, |f I| ≤ D) :
    |T.sum I| ≤ T.length * D := by
  induction T with
  | nil => simp
  | cons f T ih =>
    rw [List.sum_cons, Gr.add_apply, List.length_cons]
    push_cast
    have h1 := h f (by simp)
    have h2 := ih fun g hg => h g (by simp [hg])
    have := abs_add_le (f I) (T.sum I)
    linarith

/-- Products of sums of two types of commuting forms, each type being bounded by the weight. -/
theorem abs_prod_add_le (L : WordLen H) {n R : ℝ} (hn : 0 < n) (hR : 0 ≤ R) (v : ℤ → ℝ) (b : ℤ → H)
    {c : ℝ} (hc : 0 ≤ c) {σ : Type*} (A B : σ → Gr ℝ) (ss : List σ) (I : Finset ℤ)
    (hcomm : ∀ s ∈ ss, ∀ t ∈ ss, Commute (B s) (A t)) {F G : ℝ} (hF : 0 ≤ F)
    (hA : ∀ l : List σ, l.Sublist ss → ∀ J ⊆ I, |(l.map A).prod J| ≤ F * wgt L n R v b c J)
    (hB : ∀ l : List σ, l.Sublist ss → ∀ J ⊆ I, |(l.map B).prod J| ≤ G * wgt L n R v b c J) :
    |(ss.map fun s => A s + B s).prod I| ≤
      2 ^ ss.length * 2 ^ I.card * (F * G * wgt L n R v b c I) := by
  obtain ⟨T, h1, h2, h3⟩ := prod_add_expand A B ss hcomm
  rw [h3]
  refine (abs_list_sum_apply_le _ I (D := 2 ^ I.card * (F * G * wgt L n R v b c I)) ?_).trans
    (le_of_eq ?_)
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    exact abs_mul_le_wgt L hn hR v b hc hF (hA _ (h2 p hp).1) (hB _ (h2 p hp).2)
  · rw [List.length_map, h1]; push_cast; ring

/-- A product of two-forms is homogeneous. -/
theorem prod_twoForm_of_card_ne {σ : Type*} (M : σ → ℤ → ℤ → ℝ) (ss : List σ) {I : Finset ℤ}
    (hI : I.card ≠ 2 * ss.length) : (ss.map fun s => Gr.twoForm (M s)).prod I = 0 := by
  induction ss generalizing I with
  | nil =>
    have : I ≠ ∅ := fun h => hI (by simp [h])
    simp [Gr.one_apply, this]
  | cons s ss ih =>
    rw [List.map_cons, List.prod_cons, Gr.mul_apply]
    refine Finset.sum_eq_zero fun J hJ => ?_
    by_cases h : J.card = 2
    · rw [ih (I := I \ J) ?_, mul_zero, smul_zero]
      have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hJ)
      rw [List.length_cons] at hI
      omega
    · rw [Gr.twoForm_of_card_ne _ h, zero_mul, smul_zero]

/-- Products of `twoForm (M_s + M'_s)` when both types are bounded by `(c L_k)^k W`: the total is
bounded by `(3 c L_k)^k W`. -/
theorem abs_prod_twoForm_add_le (L : WordLen H) {n R : ℝ} (hn : 0 < n) (hR : 0 ≤ R) (v : ℤ → ℝ)
    (b : ℤ → H) {c : ℝ} (hc : 0 ≤ c) {σ : Type*} (M M' : σ → ℤ → ℤ → ℝ) (ss : List σ)
    (I : Finset ℤ) (hI : I.card = 2 * ss.length)
    (hA : ∀ l : List σ, l.Sublist ss → ∀ J ⊆ I, J.card = 2 * l.length →
      |(l.map fun s => Gr.twoForm (M s)).prod J| ≤ (c * Lk n J.card) ^ J.card * Wt L n R v b J)
    (hB : ∀ l : List σ, l.Sublist ss → ∀ J ⊆ I, J.card = 2 * l.length →
      |(l.map fun s => Gr.twoForm (M' s)).prod J| ≤ (c * Lk n J.card) ^ J.card * Wt L n R v b J) :
    |(ss.map fun s => Gr.twoForm fun i j => M s i j + M' s i j).prod I| ≤
      (3 * c * Lk n I.card) ^ I.card * Wt L n R v b I := by
  have h0 := fun J => wgt_nonneg L hn.le hR v b hc J
  have key : ∀ M : σ → ℤ → ℤ → ℝ, (∀ l : List σ, l.Sublist ss → ∀ J ⊆ I, J.card = 2 * l.length →
      |(l.map fun s => Gr.twoForm (M s)).prod J| ≤ (c * Lk n J.card) ^ J.card * Wt L n R v b J) →
      ∀ l : List σ, l.Sublist ss → ∀ J ⊆ I,
        |(l.map fun s => Gr.twoForm (M s)).prod J| ≤ 1 * wgt L n R v b c J := fun M h l hl J hJ => by
    by_cases hc : J.card = 2 * l.length
    · rw [one_mul]; exact h l hl J hJ hc
    · rw [prod_twoForm_of_card_ne M l hc, abs_zero, one_mul]; exact h0 J
  have h := abs_prod_add_le L hn hR v b hc (fun s => Gr.twoForm (M s)) (fun s => Gr.twoForm (M' s))
    ss I (fun s _ t _ => Gr.even_commute (Gr.Central.of_comm _) (Gr.bar_twoForm _) _) zero_le_one
    (key M hA) (key M' hB)
  simp only [← Gr.twoForm_add] at h
  refine h.trans ?_
  have e1 : (2 : ℝ) ^ ss.length * 2 ^ I.card ≤ 3 ^ I.card := by
    rw [hI, pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [one_mul, one_mul, mul_assoc 3 c, mul_pow 3, mul_assoc (3 ^ I.card)]
  exact mul_le_mul_of_nonneg_right e1 (h0 I)

end Bost.An
