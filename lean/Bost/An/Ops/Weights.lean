import Bost.An.Ops.Minors
import Bost.An.RowsNum

/-! # The row weights in the fixed-seam chart -/
noncomputable section
namespace Bost.An.Kernel
open Gr

variable {H : Type} [Group H]

def Z (L : WordLen H) (n R ζ : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (I : Finset ℤ) :=
  (ζ * Lk n I.card)^I.card * Wt L n R v b I

def lengthFactor (L : WordLen H) (b : ℤ → H) (m : ℕ) :=
  ∏ i ∈ future m, (ell L b i)^2

variable {n R ζ : ℝ} {v : ℤ → ℝ} {I J T : Finset ℤ}

theorem nn_one (hR : 1 ≤ R) : 1 ≤ NN n R v I := by
  apply Finset.one_le_prod₀
  intro i hi
  refine Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg ?_ (by linarith))) (by norm_num)
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem wt_one (L : WordLen H) (b : ℤ → H) (hR : 1 ≤ R) : 1 ≤ Wt L n R v b I := by
  rw [Wt_eq]
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (Nat.cast_nonneg _)) (nn_one hR)

theorem Z_pos (L : WordLen H) (b : ℤ → H) (hn : 0 < n) (hR : 1 ≤ R) (hζ : 0 < ζ) :
    0 < Z L n R ζ v b I := by
  unfold Z
  refine mul_pos ?_ (lt_of_lt_of_le zero_lt_one (wt_one L b hR))
  by_cases h : I.card = 0
  · rw [h,pow_zero]; exact zero_lt_one
  have := Nat.pos_of_ne_zero h
  unfold Lk
  positivity

theorem nn_pair (hn : 0 < n) (hR : 1 ≤ R) (hI : I ⊆ T) (hJ : J ⊆ T)
    (hc : (I ∩ J).card ≤ 1) :
    NN n R v I * NN n R v J ≤ NN n R v T * 2^T.card := by
  let f (i : ℤ) := (1 + nbr n R v T i / R)^(1/4:ℝ)
  have h₁ (i : ℤ) : 1 ≤ f i := by
    refine Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg ?_ (by linarith))) (by norm_num)
    exact Finset.sum_nonneg fun _ _ => le_max_left _ _
  have h₀ (i : ℤ) : 0 ≤ f i := zero_le_one.trans (h₁ i)
  have h₂ (i : ℤ) : f i ≤ 2^T.card := by
    have hs : nbr n R v T i ≤ T.card := by
      simpa [nbr] using (Finset.sum_le_sum (s := T) (f := fun j => vth (n * |v i - v j| / R))
        (g := fun _ => (1:ℝ)) (fun _ _ => max_le zero_le_one (min_le_left _ _)))
    have hw : 1 ≤ 1 + nbr n R v T i / R := by
      refine le_add_of_nonneg_right (div_nonneg ?_ (by linarith))
      exact Finset.sum_nonneg fun _ _ => le_max_left _ _
    calc
      _ ≤ 1 + nbr n R v T i / R := Real.rpow_le_self_of_one_le hw (by norm_num)
      _ ≤ 1 + (T.card : ℝ) := by
        gcongr
        exact (div_le_iff₀ (by linarith : 0 < R)).mpr
          (hs.trans (le_mul_of_one_le_right (by positivity) hR))
      _ ≤ 2^T.card := by
        rw [add_comm]
        exact_mod_cast Nat.lt_two_pow_self (n := T.card)
  have hu : ∏ i ∈ I ∪ J, f i ≤ NN n R v T := Finset.prod_le_prod_of_subset_of_one_le₀
      (Finset.union_subset hI hJ) (fun i _ => h₀ i) (fun i _ _ => h₁ i)
  have hi : ∏ i ∈ I ∩ J, f i ≤ 2^T.card := by
    refine (Finset.prod_le_prod₀ (fun i _ => h₀ i) (fun i _ => h₂ i)).trans ?_
    rw [Finset.prod_const]
    simpa using pow_le_pow_right₀ (show 1 ≤ (2:ℝ)^T.card from one_le_pow₀ (by norm_num)) hc
  have ha : NN n R v I ≤ ∏ i ∈ I, f i := NN_le_of_subset _ _ _ _ _ hn hR hI
  have hb : NN n R v J ≤ ∏ i ∈ J, f i := NN_le_of_subset _ _ _ _ _ hn hR hJ
  refine (mul_le_mul ha hb (zero_le_one.trans (nn_one hR)) (Finset.prod_nonneg fun i _ => h₀ i)).trans ?_
  rw [← Finset.prod_union_inter]
  exact mul_le_mul hu hi (Finset.prod_nonneg fun i _ => h₀ i) (zero_le_one.trans (nn_one hR))

theorem old_disjoint (m : ℕ) (hi : ∀ i ∈ I, i < 0) : Disjoint I (future m) :=
  Finset.disjoint_left.mpr fun i h k => lt_asymm (hi i h) (Finset.mem_Ioc.mp k).1

theorem choice_props {m : ℕ} (hm : 0 < m) (hi : ∀ i ∈ I, i < 0)
    (hj : J ⊆ Finset.Ioo 0 (m:ℤ)) {K : Finset ℤ} (hk : K ∈ choices m J) :
    J ⊆ future m ∧ K ⊆ future m ∧ K.card = J.card ∧
    ((I ∪ (future m \ K)) ∩ J).card ≤ 1 ∧
    (I ∪ (future m \ K)).card = I.card + m - J.card := by
  have h₀ : (m:ℤ) ∉ J := fun h => lt_irrefl _ (Finset.mem_Ioo.mp (hj h)).2
  obtain ⟨hkj,hkc⟩ := Finset.mem_powersetCard.mp hk
  have hj' : J ⊆ future m := fun i h =>
    Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioo.mp (hj h)).1,(Finset.mem_Ioo.mp (hj h)).2.le⟩
  have hk' : K ⊆ future m := hkj.trans (Finset.insert_subset
    (Finset.mem_Ioc.mpr ⟨by omega,le_rfl⟩) hj')
  refine ⟨hj',hk',hkc,?_,?_⟩
  · have he : (I ∪ (future m \ K)) ∩ J ⊆ insert (m:ℤ) J \ K := by
      intro x hx
      obtain ⟨hu,hj₀⟩ := Finset.mem_inter.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hj₀,?_⟩
      rcases Finset.mem_union.mp hu with h|h
      · exact False.elim (Finset.disjoint_left.mp (old_disjoint m hi) h (hj' hj₀))
      exact (Finset.mem_sdiff.mp h).2
    refine (Finset.card_le_card he).trans ?_
    rw [Finset.card_sdiff_of_subset hkj,Finset.card_insert_of_notMem h₀,hkc]
    omega
  · have := Finset.card_le_card hk'
    rw [Finset.card_union_of_disjoint ((old_disjoint m hi).mono_right Finset.sdiff_subset),
      Finset.card_sdiff_of_subset hk',future_card]
    rw [future_card] at this
    omega

end Bost.An.Kernel

namespace Bost.An.Kernel
open Gr
variable {H : Type} [Group H] (L : WordLen H) (b : ℤ → H)

theorem length_pair {I J K : Finset ℤ} {m : ℕ}
    (hi : ∀ i ∈ I, i < 0) (hj : J ⊆ future m) :
    (∏ i ∈ I ∪ (future m \ K), ell L b i) * (∏ i ∈ J, ell L b i) ≤
    (∏ i ∈ I, ell L b i) * lengthFactor L b m := by
  have h₁ (i : ℤ) : 1 ≤ ell L b i := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₀ (i : ℤ) : 0 ≤ ell L b i := zero_le_one.trans (h₁ i)
  have he {T} (h : T ⊆ future m) : (∏ i ∈ T, ell L b i) ≤ ∏ i ∈ future m, ell L b i :=
    Finset.prod_le_prod_of_subset_of_one_le₀ h (fun i _ => h₀ i) (fun i _ _ => h₁ i)
  rw [Finset.prod_union ((old_disjoint m hi).mono_right Finset.sdiff_subset),mul_assoc,
    lengthFactor, Finset.prod_pow, pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (he Finset.sdiff_subset) (he hj)
    (Finset.prod_nonneg fun i _ => h₀ i) (Finset.prod_nonneg fun i _ => h₀ i))
    (Finset.prod_nonneg fun i _ => h₀ i)

theorem wt_pair : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : WordLen H) (b : ℤ → H) (n R : ℝ) (v : ℤ → ℝ)
    (m : ℕ) (I J K : Finset ℤ), 0 < n → 1 ≤ R → 0 < m → (∀ i ∈ I, i < 0) →
    J ⊆ Finset.Ioo 0 (m:ℤ) → K ∈ choices m J →
    Wt L n R v b (I ∪ (future m \ K)) * Wt L n R v b J ≤
      C^(I.card+m) * Wt L n R v b I * NN n R v (future m) * lengthFactor L b m := by
  obtain ⟨C,hC,hN⟩ := NN_union
  refine ⟨C*2,by linarith,?_⟩
  intro L b n R v m I J K hn hR hm hi hj hk
  obtain ⟨hj',_,_,hc,_⟩ := choice_props hm hi hj hk
  have hs : I ∪ (future m \ K) ⊆ I ∪ future m :=
    Finset.union_subset_union Finset.Subset.rfl Finset.sdiff_subset
  have nn := nn_pair (v := v) hn hR hs (hj'.trans Finset.subset_union_right) hc
  rw [union_card m hi] at nn
  have hu := hN n R v I (future m) hn hR (old_disjoint m hi)
  rw [future_card] at hu
  have h₀ (T) : 0 ≤ NN n R v T := zero_le_one.trans (nn_one hR)
  have h₁ (T) : 0 ≤ ∏ i ∈ T, ell L b i :=
    Finset.prod_nonneg fun i _ => by unfold ell; positivity
  have h₂ : 0 ≤ lengthFactor L b m := Finset.prod_nonneg fun _ _ => sq_nonneg _
  simp only [Wt_eq]
  rw [mul_mul_mul_comm]
  refine (mul_le_mul (length_pair (K := K) L b hi hj')
    (nn.trans (mul_le_mul_of_nonneg_right hu (by positivity))) (mul_nonneg (h₀ _) (h₀ _))
    (mul_nonneg (h₁ _) h₂)).trans_eq ?_
  rw [mul_pow]; ring

theorem weight_pair : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : WordLen H) (b : ℤ → H) (n R ζ : ℝ) (v : ℤ → ℝ)
    (m : ℕ) (I J K : Finset ℤ), 1 ≤ n → 1 ≤ R → 0 < ζ → 0 < m → (∀ i ∈ I, i < 0) →
    J ⊆ Finset.Ioo 0 (m:ℤ) → K ∈ choices m J →
    Z L n R ζ v b (I ∪ (future m \ K)) * Z L n R ζ v b J ≤
      C^(I.card+m) * Z L n R ζ v b I * (ζ * Lk n m)^m * NN n R v (future m) *
        lengthFactor L b m := by
  obtain ⟨C,hC,hW⟩ := wt_pair (H := H)
  obtain ⟨D,hD,hL⟩ := Lk_mul_le
  refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC hD,?_⟩
  intro L b n R ζ v m I J K hn hR hζ hm hi hj hk
  obtain ⟨hj',_,_,_,hc⟩ := choice_props hm hi hj hk
  have hq := Finset.card_le_card hj'
  rw [future_card] at hq
  have hw := hW L b n R v m I J K (by linarith) hR hm hi hj hk
  have hl := hL n I.card m J.card hn hq
  have hA : (ζ * Lk n (I.card+m-J.card))^(I.card+m-J.card) *
      (ζ * Lk n J.card)^J.card ≤ D^(I.card+m) * (ζ * Lk n I.card)^I.card * (ζ * Lk n m)^m := by
    simp only [mul_pow]
    rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel (by omega : J.card ≤ I.card+m)]
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ζ ^ (I.card+m))).trans_eq ?_
    rw [pow_add ζ]; ring
  unfold Z
  rw [hc,mul_mul_mul_comm]
  have hw' (T) : 0 ≤ Wt L n R v b T := zero_le_one.trans (wt_one L b hR)
  have hD₀ : 0 < D := by linarith
  refine (mul_le_mul hA hw (mul_nonneg (hw' _) (hw' _)) (by unfold Lk; positivity)).trans_eq ?_
  rw [mul_pow]; ring

end Bost.An.Kernel

namespace Bost.An.Kernel
open Gr
variable {H : Type} [Group H]

/-- Equation (5.3), with the sum over every nonzero terminal minor included. -/
theorem weighted_entry : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : WordLen H) (b : ℤ → H)
    (n R ζ : ℝ) (v : ℤ → ℝ) (m : ℕ) (I J : Finset ℤ) (a : Gr ℝ) (B : ℝ),
    1 ≤ n → 1 ≤ R → 0 < ζ → 0 < m → (∀ i ∈ I, i < 0) →
    J ⊆ Finset.Ioo 0 (m:ℤ) → AtMost (m+4) a → 0 ≤ B →
    (∀ D, |a D| ≤ B * Z L n R ζ v b D) →
    |entry a m I J| * Z L n R ζ v b J / Z L n R ζ v b I ≤
      B * C^(m+1) * (ζ * Lk n m)^m * NN n R v (future m) * lengthFactor L b m := by
  obtain ⟨C,hC,hZ⟩ := weight_pair (H := H)
  refine ⟨2*C^3,one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC),?_⟩
  intro L b n R ζ v m I J a B hn hR hζ hm hi hj hd hB ha
  have hcm : J.card < m := by
    have hh := Finset.card_le_card hj
    rw [Int.card_Ioo] at hh
    omega
  have h₁ : 0 < C := by linarith
  have h₂ : 0 ≤ lengthFactor L b m := Finset.prod_nonneg fun _ _ => sq_nonneg _
  have h₃ : 0 ≤ NN n R v (future m) := zero_le_one.trans (nn_one hR)
  have h₄ : 0 ≤ Lk n m := by unfold Lk; positivity
  have hi' : 0 < Z L n R ζ v b I := Z_pos L b (by linarith) hR hζ
  have hj' : 0 < Z L n R ζ v b J := Z_pos L b (by linarith) hR hζ
  by_cases hdeg : I.card ≤ J.card + 4
  · rw [div_le_iff₀ hi']
    refine (mul_le_mul_of_nonneg_right (entry_le a m I hj hm hi) hj'.le).trans ?_
    rw [Finset.sum_mul]
    let T := Z L n R ζ v b I * (ζ * Lk n m)^m * NN n R v (future m) * lengthFactor L b m
    have hT : 0 ≤ T := by unfold T; positivity
    have hp : ∀ K ∈ choices m J, |a (I ∪ (future m \ K))| * Z L n R ζ v b J ≤
        B * (C^(I.card+m) * T) := by
      intro K hk
      refine (mul_le_mul_of_nonneg_right (ha _) hj'.le).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hB
      exact (hZ L b n R ζ v m I J K hn hR hζ hm hi hj hk).trans_eq (by unfold T; ring)
    refine (Finset.sum_le_sum hp).trans ?_
    have h₀ : (m:ℤ) ∉ J := fun h => lt_irrefl _ (Finset.mem_Ioo.mp (hj h)).2
    rw [Finset.sum_const,choices_card m h₀,nsmul_eq_mul]
    have hc : ((J.card+1:ℕ):ℝ) ≤ 2^(m+1) := by
      have hn' := Nat.lt_two_pow_self (n := m+1)
      exact_mod_cast (show J.card+1 ≤ 2^(m+1) by omega)
    have he : C^(I.card+m) ≤ (C^3)^(m+1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hC (by omega)
    refine (mul_le_mul hc (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hT) hB)
      (by positivity) (by positivity)).trans_eq ?_
    unfold T
    rw [mul_pow]; ring
  rw [hd.entry_zero m hi (by omega : m+4+J.card < I.card+m),abs_zero,zero_mul,zero_div]
  positivity

end Bost.An.Kernel
