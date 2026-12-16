import Bost.An.Pf.Expand
import Bost.An.Ops.Weights
import Bost.An.Ops.Smooth
import Bost.An.Univ.Bounds

/-!
# Coefficient bounds for the elementary forms of a segment

The determinant bound for a product of one-forms is applied before
the different kinds of forms are multiplied. In particular, the
lengths of the intervals occur as a product.
-/

noncomputable section
namespace Bost.An.Scalar
open Gr

def wedge {α : Type*} (c : α → ℤ → ℝ) (s : List α) : Gr ℝ :=
  (s.map (fun i => oneForm (c i))).prod

theorem wedge_card {α : Type*} (c : α → ℤ → ℝ) (s : List α) (I : Finset ℤ)
    (h : (wedge c s) I ≠ 0) : I.card = s.length := by
  induction s generalizing I with
  | nil =>
    by_contra hn
    exact h (by simp [wedge,one_apply]; simpa using hn)
  | cons i s ih =>
    change (oneForm (c i) * wedge c s) I ≠ 0 at h
    rw [oneForm_mul_apply] at h
    obtain ⟨j,hj,hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have he := ih (I.erase j) (by intro he; simp [he] at hj')
    rw [List.length_cons,← he,Finset.card_erase_add_one hj]

theorem abs_wedge_le {α : Type*} (c : α → ℤ → ℝ) (s : List α) (I : Finset ℤ)
    (hI : I.card = s.length) (d : α → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i)
    (h : ∀ i ∈ s, ∀ j, |c i j| ≤ d i) :
    |wedge c s I| ≤ (s.map d).prod * Real.sqrt s.length ^ s.length := by
  have hq (a : Fin s.length) : ∑ j ∈ I, (c (s.get a) j)^2 ≤
      (d (s.get a) * Real.sqrt s.length)^2 := by
    calc
      _ ≤ ∑ _ ∈ I, d (s.get a)^2 := Finset.sum_le_sum fun j _ =>
        sq_le_sq.mpr ((h _ (s.get_mem a) j).trans (le_abs_self _))
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,hI,mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  have hw := abs_prod_oneForm_le (fun a => c (s.get a)) I hI
    (fun a => d (s.get a) * Real.sqrt s.length)
    (fun a => mul_nonneg (hd _ (s.get_mem a)) (Real.sqrt_nonneg _)) hq
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hw
  have he {β : Type} (f : α → β) : List.ofFn (fun i => f (s.get i)) = s.map f := by
    exact (List.map_ofFn (f := s.get) (g := f)).symm.trans (by rw [List.ofFn_get])
  rw [← List.prod_ofFn, he d, he (fun i => oneForm (c i))] at hw
  exact hw

/-- The elementary arithmetic-geometric mean inequality for a list. -/
theorem prod_exp {α : Type*} (t : α → ℝ) (s : List α)
    (ht : ∀ i ∈ s, 0 ≤ t i) {r : ℝ} (hr : 0 < r) :
    (s.map t).prod ≤ r^s.length * Real.exp ((s.map t).sum / r - s.length) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have hp := ht i (List.mem_cons_self)
    have he : t i ≤ r * Real.exp (t i / r - 1) := by
      rw [mul_comm,← div_le_iff₀ hr]
      linarith [Real.add_one_le_exp (t i / r - 1)]
    rw [List.length_cons,pow_succ,List.map_cons,List.prod_cons,List.sum_cons]
    push_cast
    refine (mul_le_mul_of_nonneg_left (ih fun j hj => ht j (List.mem_cons_of_mem i hj)) hp).trans ?_
    apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ r^s.length *
      Real.exp ((s.map t).sum / r - s.length))).trans
    rw [show (t i + (s.map t).sum)/r - (s.length + 1) =
        (t i/r-1) + ((s.map t).sum/r-s.length) by ring,Real.exp_add]
    exact le_of_eq (by ring)

theorem prod_le_avg {α : Type*} (t : α → ℝ) (s : List α) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hn : 1 ≤ s.length) (hb : (s.map t).sum ≤ 9) :
    (s.map t).prod ≤ (9 / s.length)^s.length := by
  have ha : (0:ℝ) < s.length := by exact_mod_cast hn
  refine (prod_exp t s ht (show 0 < 9 / (s.length:ℝ) by positivity)).trans ?_
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  rw [sub_nonpos,div_le_iff₀ (by positivity)]
  rwa [mul_div_cancel₀ _ ha.ne']

def pair (c : ℤ → ℤ → ℝ) (i : ℤ) := (dv i : Gr ℝ) * oneForm (c i)
def pairs (c : ℤ → ℤ → ℝ) (s : List ℤ) := (s.map (pair c)).prod

theorem pairs_commute (c : ℤ → ℤ → ℝ) (s : List ℤ) (f : Gr ℝ) :
    Commute (pairs c s) f := by
  apply even_commute (fun I a => Commute.all _ _)
  induction s with
  | nil => simp [pairs]
  | cons i s ih =>
    change bar (pair c i * pairs c s) = pair c i * pairs c s
    rw [map_mul,ih]
    simp [pair]

theorem strip_pairs (c : ℤ → ℤ → ℝ) (s t : List ℤ) (I : Finset ℤ)
    (h : (pairs c s * wedge c t) I ≠ 0) :
    ∃ J : Finset ℤ, I.card = s.length + J.card ∧
      |(pairs c s * wedge c t) I| = |wedge c (s.reverse ++ t) J| := by
  induction s generalizing t I with
  | nil => exact ⟨I, by simp,by simp [pairs]⟩
  | cons i s ih =>
    have he : pairs c (i::s) * wedge c t = dv i * (pairs c s * wedge c (i::t)) := by
      change dv i * oneForm (c i) * pairs c s * wedge c t =
        dv i * (pairs c s * (oneForm (c i) * wedge c t))
      rw [mul_assoc (dv i),← (pairs_commute c s _).eq,mul_assoc,mul_assoc]
    rw [he,dv_mul_apply] at h ⊢
    split_ifs with hi
    · obtain ⟨J,hJ,hj⟩ := ih (i::t) (I.erase i) (by intro hh; simp [hh] at h)
      refine ⟨J,?_,?_⟩
      · rw [List.length_cons]
        have := Finset.card_erase_add_one hi
        omega
      · simpa [zsmul_eq_mul,abs_mul,List.reverse_cons] using hj
    · simp [hi] at h

theorem abs_pairs_le (c : ℤ → ℤ → ℝ) (s : List ℤ) (I : Finset ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i j, |c i j| ≤ B) (h : pairs c s I ≠ 0) :
    I.card = 2 * s.length ∧ |pairs c s I| ≤ (B * Real.sqrt s.length)^s.length := by
  obtain ⟨J,hJ,hj⟩ := strip_pairs c s [] I (by simpa [wedge] using h)
  simp only [wedge,List.map_nil,List.prod_nil,mul_one,List.append_nil] at hj
  have hn : wedge c s.reverse J ≠ 0 := by
    intro he
    rw [show (s.reverse.map (fun i => oneForm (c i))).prod J = 0 from he,abs_zero] at hj
    exact h (abs_eq_zero.mp hj)
  have hk := wedge_card c _ _ hn
  rw [List.length_reverse] at hk
  refine ⟨by omega,?_⟩
  rw [hj]
  have hb := abs_wedge_le c s.reverse J (by simpa using hk) (fun _ => B)
    (fun _ _ => hB) (fun i _ j => hc i j)
  simpa [wedge,List.map_const',mul_pow] using hb

theorem abs_short_le {α : Type*} (c : α → ℤ → ℝ) (s : List α) (I : Finset ℤ)
    (t : α → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : (s.map t).sum ≤ 9)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i j, |c i j| ≤ B * t i) (h : wedge c s I ≠ 0)
    (hne : 0 < s.length) :
    |wedge c s I| ≤ (9 * B / Real.sqrt s.length) ^ s.length := by
  have hn : (0 : ℝ) < s.length := by exact_mod_cast hne
  have hp : (s.map (fun i => B * t i)).prod = B^s.length * (s.map t).prod := by
    clear hs h hne hn
    induction s with
    | nil => simp
    | cons i s ih => simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ]; ring
  refine (abs_wedge_le c s I (wedge_card c s I h) (fun i => B * t i)
    (fun i _ => mul_nonneg hB (ht i)) (fun i _ j => hc i j)).trans ?_
  rw [hp]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (prod_le_avg t s (fun i _ => ht i) hne hs) (pow_nonneg hB _)) (by positivity))
  rw [← mul_pow,← mul_pow]
  have he : B * (9 / s.length) * Real.sqrt s.length = 9 * B / Real.sqrt s.length := by
    have H := Real.sqrt_pos_of_pos hn
    field_simp
    rw [Real.sq_sqrt hn.le]
  exact le_of_eq (congrArg (fun x : ℝ => x ^ s.length) he)

end Bost.An.Scalar
