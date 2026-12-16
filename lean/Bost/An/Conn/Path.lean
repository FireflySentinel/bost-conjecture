import Bost.An.Conn.Lag

/-!
# Averages along tame paths
-/

open scoped BigOperators ContDiff
open MeasureTheory Set

noncomputable section

namespace Bost.An

namespace Tame
variable {H : Type} [Group H] {b : ℤ → H}

omit [Group H] in
theorem exists_range (hb : Tame b) : ∃ (i0 : ℤ) (n : ℕ),
    ∀ i, b i ≠ b (i + 1) → i0 ≤ i ∧ i < i0 + n := by
  obtain ⟨lo, hlo⟩ := hb.bddBelow
  obtain ⟨hi, hhi⟩ := hb.bddAbove
  refine ⟨lo, (hi + 1 - lo).toNat, fun i hi' => ⟨hlo hi', ?_⟩⟩
  have := hhi hi'
  have := Int.self_le_toNat (hi + 1 - lo)
  omega

omit [Group H] in
/-- A range that starts below a given index. -/
theorem exists_range_le (hb : Tame b) (j : ℤ) : ∃ (i0 : ℤ) (n : ℕ), i0 ≤ j ∧ j < i0 + n ∧
    ∀ i, b i ≠ b (i + 1) → i0 ≤ i ∧ i < i0 + n := by
  obtain ⟨i0, n, h⟩ := hb.exists_range
  refine ⟨min i0 j, (max (i0 + n) (j + 1) - min i0 j).toNat, min_le_right _ _, ?_, fun i hi => ?_⟩
  · omega
  · have := h i hi
    omega

omit [Group H] in
theorem const_le (_hb : Tame b) {i0 : ℤ} (h : ∀ i, b i ≠ b (i + 1) → i0 ≤ i) :
    ∀ i ≤ i0, b i = b i0 := by
  intro i hi
  induction i, hi using Int.leInductionDown with
  | base => rfl
  | pred m hm ih =>
    by_contra hne
    have := h (m - 1) (by rw [sub_add_cancel, ih]; exact hne)
    omega

theorem comp_mul (hb : Tame b) (g : H) : Tame fun i => g * b i := by
  refine hb.subset fun i hi => ?_
  intro h
  exact hi (by show g * b i = g * b (i + 1); rw [h])

omit [Group H] in
theorem shift (hb : Tame b) (m : ℤ) : Tame fun i => b (i + m) := by
  have : {i | b (i + m) ≠ b (i + 1 + m)} = (fun i => i + m) ⁻¹' {i | b i ≠ b (i + 1)} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; rw [add_right_comm]
  show Set.Finite {i | b (i + m) ≠ b (i + 1 + m)}
  rw [this]
  exact hb.preimage (add_left_injective m).injOn

omit [Group H] in
theorem ins (hb : Tame b) (k : ℤ) (c : H) : Tame (insB k c b) := by
  have h1 : Set.Finite ((fun i => i + 1) '' {i | b i ≠ b (i + 1)}) := hb.image _
  refine ((hb.union h1).union (Set.finite_Icc (k - 1) (k + 1))).subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq, insB] at hi
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  by_cases h2 : i < k - 1
  · left; left
    rwa [ite_eq_left (by omega), ite_eq_left (by omega)] at hi
  · by_cases h3 : k + 1 < i
    · left; right
      refine ⟨i - 1, ?_, by ring⟩
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hi
      convert hi using 3
      ring
    · right; omega

omit [Group H] in
theorem trunc_le (hb : Tame b) (j : ℤ) : Tame fun i => b (min i j) := by
  refine hb.subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq] at hi ⊢
  rcases lt_or_ge i j with h | h
  · rwa [min_eq_left h.le, min_eq_left (by omega)] at hi
  · rw [min_eq_right h, min_eq_right (by omega)] at hi
    exact absurd rfl hi

omit [Group H] in
theorem trunc_ge (hb : Tame b) (j : ℤ) : Tame fun i => b (max i j) := by
  refine hb.subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq] at hi ⊢
  rcases lt_or_ge i j with h | h
  · rw [max_eq_right h.le, max_eq_right (by omega)] at hi
    exact absurd rfl hi
  · rwa [max_eq_left h, max_eq_left (by omega)] at hi

end Tame

namespace Cn

variable {H : Type} [Group H] {b : ℤ → H}

/-! ### The letter at `-∞` -/

omit [Group H] in
theorem bL_spec (hb : Tame b) {i0 : ℤ} (h : ∀ i, b i ≠ b (i + 1) → i0 ≤ i) : bL b = b i0 := by
  unfold bL
  rcases Set.eq_empty_or_nonempty {i | b i ≠ b (i + 1)} with he | hne
  · have hc : ∀ i, b i = b (i + 1) := fun i => by
      by_contra hi
      have : i ∈ {i | b i ≠ b (i + 1)} := hi
      rw [he] at this; exact this
    have hc' : ∀ i j, b i = b j := by
      intro i j
      have key : ∀ i j, i ≤ j → b i = b j := fun i j hij => by
        induction j, hij using Int.leInduction with
        | base => rfl
        | succ m _ ih => rw [ih, hc]
      rcases le_total i j with h | h
      · exact key _ _ h
      · exact (key _ _ h).symm
    exact hc' _ _
  · have hmem := Int.csInf_mem hne ⟨i0, fun i hi => h i hi⟩
    have hle : i0 ≤ sInf {i | b i ≠ b (i + 1)} := le_csInf hne fun i hi => h i hi
    have hbd : ∀ i, b i ≠ b (i + 1) → sInf {i | b i ≠ b (i + 1)} ≤ i :=
      fun i hi => csInf_le ⟨i0, fun i hi => h i hi⟩ hi
    exact (hb.const_le hbd i0 hle).symm

omit [Group H] in
theorem bL_eq (hb : Tame b) {i0 : ℤ} {c : H} (h : ∀ i ≤ i0, b i = c) : bL b = c := by
  obtain ⟨i1, n, h1⟩ := hb.exists_range
  rw [bL_spec hb (i0 := min i0 i1) fun i hi => (min_le_right _ _).trans (h1 i hi).1]
  exact h _ (min_le_left _ _)

omit [Group H] in
theorem exists_bL (hb : Tame b) : ∃ i0, ∀ i ≤ i0, b i = bL b := by
  obtain ⟨i1, n, h1⟩ := hb.exists_range
  refine ⟨i1, fun i hi => ?_⟩
  rw [bL_spec hb fun i hi => (h1 i hi).1]
  exact hb.const_le (fun i hi => (h1 i hi).1) i hi

theorem bL_mul (hb : Tame b) (g : H) : bL (fun i => g * b i) = g * bL b := by
  obtain ⟨i0, h⟩ := exists_bL hb
  exact bL_eq (hb.comp_mul g) (i0 := i0) fun i hi => by rw [h i hi]

omit [Group H] in
theorem bL_shift (hb : Tame b) (m : ℤ) : bL (fun i => b (i + m)) = bL b := by
  obtain ⟨i0, h⟩ := exists_bL hb
  exact bL_eq (hb.shift m) (i0 := i0 - m) fun i hi => h _ (by omega)

omit [Group H] in
theorem bL_ins (hb : Tame b) (k : ℤ) (c : H) : bL (insB k c b) = bL b := by
  obtain ⟨i0, h⟩ := exists_bL hb
  refine bL_eq (hb.ins k c) (i0 := min i0 (k - 1)) fun i hi => ?_
  rw [insB, ite_eq_left (by omega)]
  exact h _ (by omega)

/-! ### Finite sums over the jumps -/

theorem finsum_eq_range {M : Type*} [AddCommMonoid M] (F : ℤ → M) (i0 : ℤ) (n : ℕ)
    (h : ∀ i, F i ≠ 0 → i0 ≤ i ∧ i < i0 + n) : ∑ᶠ i, F i = ∑ k ∈ Finset.range n, F (i0 + k) := by
  classical
  have : Function.support F ⊆ ((Finset.range n).image fun k : ℕ => i0 + (k : ℤ) : Finset ℤ) := by
    intro i hi
    obtain ⟨h1, h2⟩ := h i hi
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨(i - i0).toNat, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range]; omega
    · omega
  rw [finsum_eq_sum_of_support_subset F this, Finset.sum_image]
  intro a _ b _ hab
  simpa using hab

theorem finsum_shift {M : Type*} [AddCommMonoid M] (F : ℤ → M) (m : ℤ) :
    ∑ᶠ i, F (i + m) = ∑ᶠ i, F i :=
  finsum_comp_equiv (Equiv.addRight m)

/-- Summation after insertion of a letter of length zero. -/
theorem finsum_ins {M : Type*} [AddCommMonoid M] {F F' : ℤ → M} (k : ℤ)
    (hF' : (Function.support F').Finite) (h1 : ∀ i, i < k - 1 → F' i = F i)
    (h2 : F' (k - 1) + F' k = F (k - 1)) (h3 : ∀ i, k < i → F' i = F (i - 1)) :
    ∑ᶠ i, F' i = ∑ᶠ i, F i := by
  have e1 : ∀ i, F' i = (if i < k then F' i else 0) + (if k ≤ i then F' i else 0) := by
    intro i; split_ifs <;> first | omega | simp
  rw [finsum_congr e1, finsum_add_distrib, ← finsum_shift (fun i => if k ≤ i then F' i else 0) 1,
    ← finsum_add_distrib]
  · refine finsum_congr fun i => ?_
    rcases lt_trichotomy i (k - 1) with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero, h1 i h]
    · subst h
      rw [ite_eq_left (by omega), ite_eq_left (by omega), sub_add_cancel, h2]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add, h3 _ (by omega), add_sub_cancel_right]
  · refine hF'.subset fun i hi => ?_
    intro h; apply hi; simp [h]
  · refine (hF'.preimage (add_left_injective (1 : ℤ)).injOn).subset fun i hi => ?_
    intro h; apply hi; simp only at h ⊢; rw [h]; simp
  · refine hF'.subset fun i hi => ?_
    intro h; apply hi; simp [h]
  · refine hF'.subset fun i hi => ?_
    intro h; apply hi; simp [h]

omit [Group H] in
theorem jmp_eq_zero {i : ℤ} (h : b i = b (i + 1)) : jmp b i = 0 := by
  simp [jmp, jump, h]

omit [Group H] in
theorem jmp_supp (b : ℤ → H) (c : ℤ → ℝ) :
    (Function.support fun i => c i • jmp b i) ⊆ {i | b i ≠ b (i + 1)} := by
  intro i hi h
  exact hi (by simp [jmp_eq_zero h])

omit [Group H] in
theorem jmp_fin (hb : Tame b) (c : ℤ → ℝ) : (Function.support fun i => c i • jmp b i).Finite :=
  Set.Finite.subset hb (jmp_supp b c)

omit [Group H] in
/-- A linear functional on a sum over the jumps. -/
theorem map_jsum {M : Type*} [AddCommGroup M] [Module ℝ M] (hb : Tame b) (φ : (H →₀ ℝ) →ₗ[ℝ] M)
    (c : ℤ → ℝ) : φ (∑ᶠ i, c i • jmp b i) = ∑ᶠ i, c i • φ (jmp b i) := by
  have := (φ : (H →₀ ℝ) →+ M).map_finsum (jmp_fin hb c)
  simpa using this

/-- Pairing of a vector with a function on `H`. -/
def ev (φ : H → ℝ) : (H →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ φ

omit [Group H] in
theorem ev_apply (φ : H → ℝ) (P : H →₀ ℝ) : ev φ P = P.sum fun h c => c * φ h := by
  simp [ev, Finsupp.linearCombination_apply]

omit [Group H] in
theorem ev_single (φ : H → ℝ) (h : H) (c : ℝ) : ev φ (Finsupp.single h c) = c * φ h := by
  simp [ev]

omit [Group H] in
theorem ev_jmp (φ : H → ℝ) (b : ℤ → H) (i : ℤ) : ev φ (jmp b i) = φ (b i) - φ (b (i + 1)) := by
  simp [jmp, jump, ev]

omit [Group H] in
theorem ev_avg (hb : Tame b) (φ : H → ℝ) (E : ℝ → ℝ) (v : ℤ → ℝ) (u : ℝ) :
    ev φ (avg E v b u) = φ (bL b) - ∑ᶠ i, E (u - v i) * (φ (b i) - φ (b (i + 1))) := by
  rw [avg, map_sub, ev_single, one_mul, map_jsum hb]
  simp_rw [ev_jmp, smul_eq_mul]

omit [Group H] in
theorem avg_apply (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (u : ℝ) (h : H) :
    avg E v b u h = Finsupp.single (bL b) (1 : ℝ) h - ∑ᶠ i, E (u - v i) * jmp b i h := by
  rw [avg, Finsupp.sub_apply]
  congr 1
  exact map_jsum hb (Finsupp.lapply h) fun i => E (u - v i)

/-! ### Invariance -/

omit [Group H] in
theorem avg_time (E : ℝ → ℝ) (v : ℤ → ℝ) (b : ℤ → H) (u c : ℝ) :
    avg E (fun i => v i + c) b (u + c) = avg E v b u := by
  unfold avg; simp_rw [add_sub_add_right_eq_sub]

theorem tr_single (g h : H) (c : ℝ) : tr g (Finsupp.single h c) = Finsupp.single (g * h) c :=
  Finsupp.mapDomain_single

/-- Translation as a linear map. -/
def trL (g : H) : (H →₀ ℝ) →ₗ[ℝ] (H →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ (g * ·)

theorem trL_apply (g : H) (P : H →₀ ℝ) : trL g P = tr g P := rfl

theorem jmp_left (g : H) (b : ℤ → H) (i : ℤ) : jmp (fun i => g * b i) i = tr g (jmp b i) := by
  rw [← trL_apply, jmp, jump, jmp, jump, map_sub, trL_apply, trL_apply, tr_single, tr_single]

theorem avg_left (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (g : H) (u : ℝ) :
    avg E v (fun i => g * b i) u = tr g (avg E v b u) := by
  rw [← trL_apply, avg, avg, map_sub, map_jsum hb, trL_apply, tr_single, bL_mul hb]
  simp_rw [jmp_left, trL_apply]

omit [Group H] in
theorem avg_shift (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (m : ℤ) (u : ℝ) :
    avg E (fun i => v (i + m)) (fun i => b (i + m)) u = avg E v b u := by
  rw [avg, bL_shift hb, avg, ← finsum_shift (fun i => E (u - v i) • jmp b i) m]
  congr 2
  ext i : 1
  rw [jmp, jmp, add_right_comm]

theorem insV_lt {k i : ℤ} (v : ℤ → ℝ) (h : i < k) : insV k v i = v i := by rw [insV, ite_eq_left h]
theorem insV_ge {k i : ℤ} (v : ℤ → ℝ) (h : k ≤ i) : insV k v i = v (i - 1) := by
  rw [insV, ite_eq_right (by omega)]
omit [Group H] in
theorem insB_lt {k i : ℤ} (c : H) (b : ℤ → H) (h : i < k) : insB k c b i = b i := by
  rw [insB, ite_eq_left h]
omit [Group H] in
theorem insB_eq (k : ℤ) (c : H) (b : ℤ → H) : insB k c b k = c := by simp [insB]
omit [Group H] in
theorem insB_gt {k i : ℤ} (c : H) (b : ℤ → H) (h : k < i) : insB k c b i = b (i - 1) := by
  rw [insB, ite_eq_right (by omega), ite_eq_right (by omega)]

omit [Group H] in
theorem jmp_ins_lt {k i : ℤ} (c : H) (b : ℤ → H) (h : i < k - 1) :
    jmp (insB k c b) i = jmp b i := by
  rw [jmp, jmp, insB_lt c b (by omega), insB_lt c b (by omega)]

omit [Group H] in
theorem jmp_ins_gt {k i : ℤ} (c : H) (b : ℤ → H) (h : k < i) :
    jmp (insB k c b) i = jmp b (i - 1) := by
  rw [jmp, jmp, insB_gt c b h, insB_gt c b (by omega)]
  congr 2; ring

omit [Group H] in
theorem jmp_ins_eq (k : ℤ) (c : H) (b : ℤ → H) :
    jmp (insB k c b) (k - 1) + jmp (insB k c b) k = jmp b (k - 1) := by
  rw [jmp, jmp, jmp, insB_lt c b (by omega), sub_add_cancel, insB_eq, insB_gt c b (by omega),
    add_sub_cancel_right, jump, jump, jump]
  abel

omit [Group H] in
theorem avg_ins (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (k : ℤ) (c : H) (u : ℝ) :
    avg E (insV k v) (insB k c b) u = avg E v b u := by
  rw [avg, bL_ins hb, avg]
  congr 1
  refine finsum_ins k (jmp_fin (hb.ins k c) _) (fun i hi => ?_) ?_ fun i hi => ?_
  · rw [insV_lt v (by omega), jmp_ins_lt c b hi]
  · rw [insV_lt v (by omega), insV_ge v le_rfl, ← smul_add, jmp_ins_eq]
  · rw [insV_ge v hi.le, jmp_ins_gt c b hi]

/-! ### Telescoping -/

omit [Group H] in
theorem sum_jmp (b : ℤ → H) (i0 : ℤ) (n : ℕ) : ∑ k ∈ Finset.range n, jmp b (i0 + k) =
    Finsupp.single (b i0) 1 - Finsupp.single (b (i0 + n)) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, jmp, jump]
    push_cast
    rw [add_assoc]
    abel

omit [Group H] in
theorem jsum_eq_range (c : ℤ → ℝ) {i0 : ℤ} {n : ℕ}
    (h : ∀ i, b i ≠ b (i + 1) → i0 ≤ i ∧ i < i0 + n) :
    ∑ᶠ i, c i • jmp b i = ∑ k ∈ Finset.range n, c (i0 + k) • jmp b (i0 + k) :=
  finsum_eq_range _ i0 n fun i hi => h i (jmp_supp b c hi)

omit [Group H] in
/-- The sum of the jumps up to the index `j`. -/
theorem jsum_le (hb : Tame b) (j : ℤ) :
    ∑ᶠ i, (if i ≤ j then (1 : ℝ) else 0) • jmp b i =
      Finsupp.single (bL b) 1 - Finsupp.single (b (j + 1)) 1 := by
  obtain ⟨i0, n, h1, h2, h3⟩ := hb.exists_range_le j
  rw [jsum_eq_range _ h3, bL_spec hb fun i hi => (h3 i hi).1]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = i0 + m := ⟨(j - i0).toNat, by omega⟩
  have : Finset.range (m + 1) ⊆ Finset.range n := Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset this]
  · have e : ∀ k ∈ Finset.range (m + 1),
        (if i0 + (k : ℤ) ≤ i0 + m then (1 : ℝ) else 0) • jmp b (i0 + k) = jmp b (i0 + k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ite_eq_left (by omega), one_smul]
    rw [Finset.sum_congr rfl e, sum_jmp]
    push_cast
    rw [add_assoc]
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [ite_eq_right (by omega), zero_smul]

omit [Group H] in
/-- The average depends only on the part of the path in a window. -/
theorem avg_window (hb : Tame b) {E : ℝ → ℝ} {v : ℤ → ℝ} {u : ℝ} {j₀ j₁ : ℤ} (_hj : j₀ < j₁)
    (h0 : ∀ i ≤ j₀, E (u - v i) = 1) (h1 : ∀ i, j₁ ≤ i → E (u - v i) = 0) :
    avg E v b u = Finsupp.single (b (j₀ + 1)) 1 -
      ∑ i ∈ Finset.Ioo j₀ j₁, E (u - v i) • jmp b i := by
  have e : ∀ i, E (u - v i) • jmp b i = (if i ≤ j₀ then (1 : ℝ) else 0) • jmp b i +
      (if i ∈ Finset.Ioo j₀ j₁ then E (u - v i) else 0) • jmp b i := by
    intro i
    rcases le_or_gt i j₀ with h | h
    · rw [ite_eq_left h, h0 i h, ite_eq_right (by simp; omega)]; simp
    · rcases lt_or_ge i j₁ with h' | h'
      · rw [ite_eq_right (by omega), ite_eq_left (by simp; omega)]; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by simp; omega), h1 i h']; simp
  rw [avg, finsum_congr e, finsum_add_distrib (jmp_fin hb _) (jmp_fin hb _), jsum_le hb]
  have : ∑ᶠ i, (if i ∈ Finset.Ioo j₀ j₁ then E (u - v i) else 0) • jmp b i =
      ∑ i ∈ Finset.Ioo j₀ j₁, E (u - v i) • jmp b i := by
    rw [finsum_eq_sum_of_support_subset (s := Finset.Ioo j₀ j₁)]
    · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
    · intro i hi
      by_contra h
      exact hi (by simp only; rw [ite_eq_right (by simpa using h), zero_smul])
  rw [this]
  abel

/-! ### Probabilities -/

omit [Group H] in
theorem avg_prob_aux (b : ℤ → H) (c : ℤ → ℝ) (hc : Antitone c) (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i ≤ 1) (i0 : ℤ) (n : ℕ) (h : H) (c' : ℝ) (h0 : 0 ≤ c') (h1 : c' ≤ 1)
    (h2 : ∀ k < n, c' ≤ c (i0 + k)) :
    c' * Finsupp.single (b (i0 + n)) (1 : ℝ) h ≤ (Finsupp.single (b i0) (1 : ℝ) -
      ∑ k ∈ Finset.range n, c (i0 + k) • jmp b (i0 + k)) h := by
  have hs : ∀ x : H, 0 ≤ Finsupp.single x (1 : ℝ) h := fun x => by
    classical
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  induction n generalizing c' with
  | zero => simpa using mul_le_of_le_one_left (hs _) h1
  | succ n ih =>
    have := ih (c (i0 + n)) (hc0 _) (hc1 _) fun k hk => hc (by omega)
    rw [Finset.sum_range_succ, ← sub_sub, Finsupp.sub_apply, jmp, jump]
    have e : i0 + ((n + 1 : ℕ) : ℤ) = i0 + n + 1 := by push_cast; ring
    rw [e]
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul] at this ⊢
    have h3 := mul_le_mul_of_nonneg_right (h2 n (by omega)) (hs (b (i0 + n + 1)))
    nlinarith

omit [Group H] in
theorem avg_total (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (u : ℝ) :
    (avg E v b u).sum (fun _ c => c) = 1 := by
  have := ev_avg hb (fun _ => 1) E v u
  rw [ev_apply] at this
  simpa using this

theorem avg_prob (hb : Tame b) {E : ℝ → ℝ} {a : ℝ} (hE : Dist E a) {v : ℤ → ℝ} (hv : Monotone v)
    (u : ℝ) : IsProb (avg E v b u) := by
  refine ⟨fun h => ?_, avg_total hb E v u⟩
  obtain ⟨i0, n, h1⟩ := hb.exists_range
  rw [avg, bL_spec hb fun i hi => (h1 i hi).1, jsum_eq_range _ h1]
  have := avg_prob_aux b (fun i => E (u - v i)) (fun i j hij => hE.mono (by linarith [hv hij]))
    (fun i => hE.nonneg _) (fun i => hE.le_one _) i0 n h 0 le_rfl zero_le_one fun k _ => hE.nonneg _
  simpa using this

/-! ### Supports -/

omit [Group H] in
theorem exists_letters (hb : Tame b) : ∃ S : Finset H, ∀ i, b i ∈ S := by
  classical
  obtain ⟨i0, n, h⟩ := hb.exists_range
  refine ⟨(Finset.range (n + 1)).image fun k : ℕ => b (i0 + k), fun i => ?_⟩
  rw [Finset.mem_image]
  rcases le_or_gt i i0 with h1 | h1
  · exact ⟨0, by simp, by simpa using (hb.const_le (fun i hi => (h i hi).1) i h1).symm⟩
  rcases le_or_gt i (i0 + n) with h2 | h2
  · exact ⟨(i - i0).toNat, by rw [Finset.mem_range]; omega, by congr 1; omega⟩
  · refine ⟨n, by simp, ?_⟩
    have : ∀ j, i0 + n ≤ j → b (i0 + n) = b j := by
      intro j hj
      induction j, hj using Int.leInduction with
      | base => rfl
      | succ m hm ih =>
        rw [ih]
        by_contra hne
        have := (h m hne).2
        omega
    exact this i h2.le

omit [Group H] in
theorem jmp_support {S : Finset H} (hS : ∀ i, b i ∈ S) (i : ℤ) : (jmp b i).support ⊆ S := by
  classical
  refine Finsupp.support_sub.trans (Finset.union_subset ?_ ?_)
  · exact Finsupp.support_single_subset.trans (by simpa using hS i)
  · exact Finsupp.support_single_subset.trans (by simpa using hS (i + 1))

omit [Group H] in
theorem jsum_support (_hb : Tame b) {S : Finset H} (hS : ∀ i, b i ∈ S) (c : ℤ → ℝ) :
    (∑ᶠ i, c i • jmp b i).support ⊆ S := by
  have : ∑ᶠ i, c i • jmp b i ∈ Finsupp.supported ℝ ℝ (S : Set H) := by
    refine finsum_induction (p := fun x => x ∈ Finsupp.supported ℝ ℝ (S : Set H))
      (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) fun i => ?_
    refine Submodule.smul_mem _ _ ?_
    rw [Finsupp.mem_supported]
    exact_mod_cast jmp_support hS i
  rw [Finsupp.mem_supported] at this
  exact_mod_cast this

omit [Group H] in
theorem avg_support (hb : Tame b) {S : Finset H} (hS : ∀ i, b i ∈ S) (E : ℝ → ℝ) (v : ℤ → ℝ)
    (u : ℝ) : (avg E v b u).support ⊆ S := by
  classical
  refine Finsupp.support_sub.trans (Finset.union_subset ?_ (jsum_support hb hS _))
  exact Finsupp.support_single_subset.trans (by simpa [bL] using hS _)

end Cn
end Bost.An
