module

public import Bost.Index.Series
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

@[expose] public section

noncomputable section

namespace Bost.Index

open Word

def wordOf (ω : FreeMonoid Letter) : Word := (ω.toList.map gen).prod

theorem wordOf_mul (a b : FreeMonoid Letter) : wordOf (a * b) = wordOf a * wordOf b := by
  simp [wordOf, FreeMonoid.toList_mul, List.map_append, List.prod_append]

theorem wordOf_one : wordOf 1 = 1 := by simp [wordOf]

theorem wordOf_of (l : Letter) : wordOf (FreeMonoid.of l) = gen l := by simp [wordOf]

def cnt (l : Letter) (ω : FreeMonoid Letter) : ℕ := ω.toList.count l

theorem cnt_mul (l : Letter) (a b : FreeMonoid Letter) : cnt l (a * b) = cnt l a + cnt l b := by
  simp [cnt, FreeMonoid.toList_mul, List.count_append]

theorem cnt_one (l : Letter) : cnt l 1 = 0 := by simp [cnt]

theorem cnt_of (l l' : Letter) : cnt l (FreeMonoid.of l') = if l' = l then 1 else 0 := by
  simp [cnt, List.count_singleton]

def Expands (u : Word) (B : ℕ) (P : FreeMonoid Letter → Prop) : Prop :=
  ∃ L : List (ℤ × FreeMonoid Letter), u = (L.map fun q => q.1 • wordOf q.2).sum ∧
    (L.map fun q => q.1.natAbs).sum ≤ B ∧ ∀ q ∈ L, P q.2

namespace Expands

variable {u v : Word} {B B' : ℕ} {P P' : FreeMonoid Letter → Prop}

theorem mono (h : Expands u B P) (hB : B ≤ B') (hP : ∀ ω, P ω → P' ω) : Expands u B' P' := by
  obtain ⟨L, hu, hL, hq⟩ := h
  exact ⟨L, hu, hL.trans hB, fun q hq' => hP _ (hq q hq')⟩

theorem zero : Expands 0 0 P := ⟨[], by simp, by simp, by simp⟩

theorem of (l : Letter) : Expands (gen l) 1 (· = FreeMonoid.of l) :=
  ⟨[(1, FreeMonoid.of l)], by simp [wordOf_of], by simp, by simp⟩

theorem one : Expands 1 1 (· = 1) := ⟨[(1, 1)], by simp [wordOf_one], by simp, by simp⟩

theorem add (h : Expands u B P) (h' : Expands v B' P') :
    Expands (u + v) (B + B') (fun ω => P ω ∨ P' ω) := by
  obtain ⟨L, hu, hL, hq⟩ := h
  obtain ⟨L', hv, hL', hq'⟩ := h'
  refine ⟨L ++ L', by simp [hu, hv], ?_, ?_⟩
  · simp only [List.map_append, List.sum_append]; omega
  · intro q hq''
    rcases List.mem_append.mp hq'' with h | h
    · exact Or.inl (hq q h)
    · exact Or.inr (hq' q h)

theorem sum_neg_list (L : List (ℤ × FreeMonoid Letter)) :
    ((L.map fun q => (-q.1, q.2)).map fun q => q.1 • wordOf q.2).sum =
      -(L.map fun q => q.1 • wordOf q.2).sum := by
  induction L with
  | nil => simp
  | cons q L ih => simp only [List.map_cons, List.sum_cons, ih, neg_smul, neg_add]

theorem abs_neg_list (L : List (ℤ × FreeMonoid Letter)) :
    ((L.map fun q => (-q.1, q.2)).map fun q => q.1.natAbs).sum = (L.map fun q => q.1.natAbs).sum := by
  induction L with
  | nil => simp
  | cons q L ih => simp only [List.map_cons, List.sum_cons, ih, Int.natAbs_neg]

theorem neg (h : Expands u B P) : Expands (-u) B P := by
  obtain ⟨L, hu, hL, hq⟩ := h
  refine ⟨L.map fun q => (-q.1, q.2), by rw [sum_neg_list, hu], by rw [abs_neg_list]; exact hL, ?_⟩
  intro q hq'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
  exact hq r hr

theorem sub (h : Expands u B P) (h' : Expands v B' P') :
    Expands (u - v) (B + B') (fun ω => P ω ∨ P' ω) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

def prodList (L L' : List (ℤ × FreeMonoid Letter)) : List (ℤ × FreeMonoid Letter) :=
  L.flatMap fun q => L'.map fun q' => (q.1 * q'.1, q.2 * q'.2)

theorem sum_row (q : ℤ × FreeMonoid Letter) (L' : List (ℤ × FreeMonoid Letter)) :
    ((L'.map fun q' => (q.1 * q'.1, q.2 * q'.2)).map fun r => r.1 • wordOf r.2).sum =
      q.1 • wordOf q.2 * (L'.map fun q' => q'.1 • wordOf q'.2).sum := by
  induction L' with
  | nil => simp
  | cons q' L' ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, wordOf_mul, smul_mul_smul_comm]

theorem sum_prodList (L L' : List (ℤ × FreeMonoid Letter)) :
    ((prodList L L').map fun r => r.1 • wordOf r.2).sum =
      (L.map fun q => q.1 • wordOf q.2).sum * (L'.map fun q' => q'.1 • wordOf q'.2).sum := by
  induction L with
  | nil => simp [prodList]
  | cons q L ih =>
    rw [prodList, List.flatMap_cons, List.map_append, List.sum_append, ← prodList, ih, sum_row,
      List.map_cons, List.sum_cons, add_mul]

theorem abs_row (q : ℤ × FreeMonoid Letter) (L' : List (ℤ × FreeMonoid Letter)) :
    ((L'.map fun q' => (q.1 * q'.1, q.2 * q'.2)).map fun r => r.1.natAbs).sum =
      q.1.natAbs * (L'.map fun q' => q'.1.natAbs).sum := by
  induction L' with
  | nil => simp
  | cons q' L' ih => simp only [List.map_cons, List.sum_cons, ih, mul_add, Int.natAbs_mul]

theorem abs_prodList (L L' : List (ℤ × FreeMonoid Letter)) :
    ((prodList L L').map fun r => r.1.natAbs).sum =
      (L.map fun q => q.1.natAbs).sum * (L'.map fun q' => q'.1.natAbs).sum := by
  induction L with
  | nil => simp [prodList]
  | cons q L ih =>
    rw [prodList, List.flatMap_cons, List.map_append, List.sum_append, ← prodList, ih, abs_row,
      List.map_cons, List.sum_cons, add_mul]

theorem mul (h : Expands u B P) (h' : Expands v B' P') :
    Expands (u * v) (B * B') (fun ω => ∃ a b, P a ∧ P' b ∧ ω = a * b) := by
  obtain ⟨L, hu, hL, hq⟩ := h
  obtain ⟨L', hv, hL', hq'⟩ := h'
  refine ⟨prodList L L', by rw [sum_prodList, hu, hv],
    by rw [abs_prodList]; exact Nat.mul_le_mul hL hL', ?_⟩
  intro r hr
  obtain ⟨q, hq₁, hr'⟩ := List.mem_flatMap.mp hr
  obtain ⟨q', hq₂, rfl⟩ := List.mem_map.mp hr'
  exact ⟨q.2, q'.2, hq q hq₁, hq' q' hq₂, rfl⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Word} {b : ι → ℕ}
    (h : ∀ i ∈ s, Expands (f i) (b i) P) : Expands (∑ i ∈ s, f i) (∑ i ∈ s, b i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Expands 0 0 P)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono le_rfl (fun ω hω => hω.elim id id)

end Expands

def KShape (m : ℕ) (ω : FreeMonoid Letter) : Prop :=
  cnt .h ω + cnt .y ω = m ∧ cnt .y ω + 2 * cnt .o ω ≤ m + 2 ∧ Even (cnt .h ω)

def WShape (m : ℕ) (ω : FreeMonoid Letter) : Prop :=
  cnt .h ω + cnt .y ω = m ∧ cnt .y ω + 2 * cnt .o ω ≤ m + 1 ∧ Odd (cnt .h ω)

theorem catalan_mono {m n : ℕ} (h : m ≤ n) : catalan m ≤ catalan n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    rename_i n _
    rw [catalan_succ]
    have : catalan n = catalan n * catalan 0 := by simp
    rw [this]
    exact Finset.single_le_sum (f := fun i : Fin n.succ => catalan i * catalan (n - i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last n)) |>.trans_eq' (by simp)

theorem k_expands (m : ℕ) : Expands (Ser.k m) (2 * (2 ^ m * catalan m)) (KShape m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      rw [Ser.k]
      refine ((Expands.of .o).sub Expands.one).mono (by simp) ?_
      rintro ω (rfl | rfl) <;> simp [KShape, cnt_of, cnt_one]
    | 1 =>
      rw [Ser.k]
      refine ((Expands.of .y).mul ((Expands.of .o).sub Expands.one)).mono (by simp) ?_
      rintro ω ⟨a, b, rfl, hb, rfl⟩
      rcases hb with rfl | rfl <;> simp [KShape, cnt_mul, cnt_of]
    | n + 2 =>
      rw [Ser.k]
      have hs : Expands (∑ i ∈ Finset.range (n + 1), Ser.k (min i n) * Ser.k (n - i))
          (∑ i ∈ Finset.range (n + 1), 2 * (2 ^ i * catalan i) * (2 * (2 ^ (n - i) *
            catalan (n - i)))) (fun ω => ∃ i ≤ n, ∃ a b, KShape i a ∧ KShape (n - i) b ∧
              ω = a * b) := by
        refine Expands.sum _ fun i hi => ?_
        have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [min_eq_left hi']
        refine ((ih i (by omega)).mul (ih (n - i) (by omega))).mono le_rfl ?_
        rintro ω ⟨a, b, ha, hb, rfl⟩
        exact ⟨i, hi', a, b, ha, hb, rfl⟩
      have hb : ∑ i ∈ Finset.range (n + 1), 2 * (2 ^ i * catalan i) * (2 * (2 ^ (n - i) *
            catalan (n - i))) = 4 * 2 ^ n * catalan (n + 1) := by
        rw [catalan_succ, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := i.isLt
        have : 2 ^ (i : ℕ) * 2 ^ (n - i) = 2 ^ n := by
          rw [← pow_add]; congr 1; omega
        calc 2 * (2 ^ (i : ℕ) * catalan i) * (2 * (2 ^ (n - i) * catalan (n - i)))
            = 4 * (2 ^ (i : ℕ) * 2 ^ (n - i)) * (catalan i * catalan (n - i)) := by ring
          _ = 4 * 2 ^ n * (catalan i * catalan (n - i)) := by rw [this]
      rw [hb] at hs
      refine (((Expands.of .y).mul (ih (n + 1) (by omega))).add
        (((Expands.of .h).mul (Expands.of .h)).mul hs)).mono ?_ ?_
      · have h1 : catalan (n + 1) ≤ catalan (n + 2) := catalan_mono (by omega)
        calc 1 * (2 * (2 ^ (n + 1) * catalan (n + 1))) + 1 * 1 * (4 * 2 ^ n * catalan (n + 1))
            = 2 ^ (n + 2) * catalan (n + 1) + 2 ^ (n + 2) * catalan (n + 1) := by ring
          _ ≤ 2 ^ (n + 2) * catalan (n + 2) + 2 ^ (n + 2) * catalan (n + 2) := by
              gcongr
          _ = 2 * (2 ^ (n + 2) * catalan (n + 2)) := by ring
      · rintro ω (⟨a, b, rfl, ⟨hb1, hb2, hb3⟩, rfl⟩ | ⟨a, b, ⟨a1, a2, rfl, rfl, rfl⟩,
          ⟨i, hi, c, d, ⟨hc1, hc2, hc3⟩, ⟨hd1, hd2, hd3⟩, rfl⟩, rfl⟩)
        · simp only [KShape, cnt_mul, cnt_of, reduceCtorEq, ite_false, ite_true] at *
          refine ⟨by omega, by omega, by simpa using hb3⟩
        · simp only [KShape, cnt_mul, cnt_of, reduceCtorEq, ite_false, ite_true] at *
          refine ⟨by omega, by omega, ?_⟩
          have : 1 + 1 + (cnt .h c + cnt .h d) = 2 + cnt .h c + cnt .h d := by ring
          rw [this]
          exact (even_two.add hc3).add hd3

theorem catalan_le (n : ℕ) : catalan n ≤ 4 ^ n := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)

theorem w_expands (m : ℕ) : Expands (Ser.w m) (2 * 8 ^ m) (WShape m) := by
  rcases m with _ | m
  · exact ⟨[], by simp [Ser.w], by simp, by simp⟩
  · rw [Ser.w]
    refine ((Expands.of .h).mul (k_expands m)).mono ?_ ?_
    · calc 1 * (2 * (2 ^ m * catalan m)) ≤ 1 * (2 * (2 ^ m * 4 ^ m)) := by
            gcongr; exact catalan_le m
        _ = 2 * 8 ^ m := by rw [one_mul, ← mul_pow]; norm_num
        _ ≤ 2 * 8 ^ (m + 1) := by gcongr; omega
    · rintro ω ⟨a, b, rfl, ⟨hb1, hb2, hb3⟩, rfl⟩
      simp only [WShape, cnt_mul, cnt_of, reduceCtorEq, ite_false, ite_true] at *
      exact ⟨by omega, by omega, by rw [add_comm]; exact hb3.add_one⟩

end Bost.Index
