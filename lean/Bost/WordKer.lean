import Bost.Transfer

/-!
# Word kernels

* the algebra of word kernels: `WordKer.mul`, `WordKer.const`, `WordKer.letter`, bounds for `rowSum`;
* `WordKer.eval` is additive and multiplicative and is bounded by the row sums;
* naturality of `eval` for ring homomorphisms, sums of two corners and injective group homomorphisms;
* zero propagation, joint continuity;
* `transfer_of_weak`: the order of almost idempotency can be made arbitrary;
* `exists_wordLen`: the word length of a finitely generated group.
-/

open scoped BigOperators ENNReal unitInterval Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace Bost

variable {H : Type*} [Group H] {S : Type*} [Fintype S]

/-! ### Word length -/

open scoped Pointwise in
/-- A finitely generated group has a proper length function with at most exponential growth. -/
theorem exists_wordLen (H : Type*) [Group H] [Group.FG H] : Nonempty (WordLen H) := by
  classical
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp ‹Group.FG H›
  set T : Finset H := insert 1 (S ∪ S⁻¹) with hT
  have h1 : (1 : H) ∈ T := by simp [hT]
  have hinv : T⁻¹ = T := by
    ext g; simp [hT, or_comm]
  have hinvmem : ∀ (n : ℕ) (g : H), g ∈ T ^ n → g⁻¹ ∈ T ^ n := fun n g hg => by
    rw [← hinv, inv_pow]; exact Finset.inv_mem_inv hg
  have hex : ∀ g : H, ∃ n : ℕ, g ∈ T ^ n := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set H) := by rw [hS]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨1, by simp [hT, Finset.mem_coe.1 hx]⟩
    | one => exact ⟨0, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨m + n, by rw [pow_add]; exact Finset.mul_mem_mul hm hn⟩
    | inv x _ hx =>
      obtain ⟨m, hm⟩ := hx
      exact ⟨m, hinvmem m x hm⟩
  have hball : ∀ n, {g : H | Nat.find (hex g) ≤ n} = ↑(T ^ n) := by
    intro n
    ext g
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun h => Finset.pow_subset_pow_right h1 h (Nat.find_spec (hex g)),
      fun h => Nat.find_min' _ h⟩
  have hinvle : ∀ g : H, Nat.find (hex g⁻¹) ≤ Nat.find (hex g) := fun g =>
    Nat.find_min' _ (hinvmem _ g (Nat.find_spec (hex g)))
  refine ⟨⟨fun g => Nat.find (hex g), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Nat.le_zero.1 (Nat.find_min' _ (by simp))
  · intro g hg
    have := Nat.find_spec (hex g)
    rw [hg] at this
    simpa using this
  · exact fun g => le_antisymm (hinvle g) (by simpa using hinvle g⁻¹)
  · exact fun g h => Nat.find_min' _ (by
      rw [pow_add]; exact Finset.mul_mem_mul (Nat.find_spec (hex g)) (Nat.find_spec (hex h)))
  · intro n
    rw [hball]; exact Finset.finite_toSet _
  · refine ⟨Real.log T.card, fun n => ?_⟩
    have hc : (1 : ℝ) ≤ T.card := by exact_mod_cast Finset.card_pos.2 ⟨1, h1⟩
    rw [hball, Set.ncard_coe_finset]
    calc (((T ^ n).card : ℕ) : ℝ) ≤ (T.card : ℝ) ^ n := by exact_mod_cast Finset.card_pow_le
      _ ≤ (T.card : ℝ) ^ (n + 1) := pow_le_pow_right₀ hc (Nat.le_succ n)
      _ = Real.exp (Real.log T.card * (n + 1)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
        push_cast; ring_nf

theorem WordLen.isWeight (L : WordLen H) {a : ℝ} (ha : 0 ≤ a) : Ell1.IsWeight (L.weight a) where
  one_le g := by
    have h1 : 1 ≤ Real.exp (a * L.len g) := Real.one_le_exp (by positivity)
    have h2 : (1 : ℝ) ≤ (1 + L.len g) ^ 2 := one_le_pow₀ (by simp)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  mul_le g h := by
    have hl : (L.len (g * h) : ℝ) ≤ L.len g + L.len h := by exact_mod_cast L.len_mul g h
    have h1 : Real.exp (a * L.len (g * h)) ≤ Real.exp (a * L.len g) * Real.exp (a * L.len h) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      exact mul_le_mul_of_nonneg_left hl ha
    have h2 : (1 + L.len (g * h) : ℝ) ^ 2 ≤ (1 + L.len g) ^ 2 * (1 + L.len h) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (L.len g)) (Nat.cast_nonneg (α := ℝ) (L.len h))]
    calc L.weight a (g * h) ≤ (Real.exp (a * L.len g) * Real.exp (a * L.len h)) *
          ((1 + L.len g) ^ 2 * (1 + L.len h) ^ 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = L.weight a g * L.weight a h := by unfold WordLen.weight; ring

theorem WordLen.weight_pos (L : WordLen H) (a : ℝ) (g : H) : 0 < L.weight a g := by
  unfold WordLen.weight; positivity

/-- The extended weighted norm used in `TransferData` is the weighted norm of `Ell1`. -/
theorem tsum_enorm_mul_ofReal {G : Type*} {R : Type*} [NormedRing R] {w : G → ℝ} (hw : 0 ≤ w)
    {a : Ell1 G R} (ha : Ell1.WSummable w a) :
    ∑' g, ‖a g‖ₑ * ENNReal.ofReal (w g) = ENNReal.ofReal (Ell1.wnorm w a) := by
  rw [Ell1.wnorm, ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (hw g) (norm_nonneg _)) ha]
  refine tsum_congr fun g => ?_
  rw [ENNReal.ofReal_mul (hw g), ofReal_norm, mul_comm]

/-- Finiteness of the extended weighted norm. -/
theorem wsummable_of_tsum_ne_top {G : Type*} {R : Type*} [NormedRing R] {w : G → ℝ} (hw : 0 ≤ w)
    {a : Ell1 G R} (ha : ∑' g, ‖a g‖ₑ * ENNReal.ofReal (w g) ≠ ⊤) : Ell1.WSummable w a := by
  have h := ENNReal.summable_toReal ha
  refine h.congr fun g => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw g), toReal_enorm, mul_comm]

/-! ### Splitting words -/

/-- A word with a cutting position is a pair of words. -/
def splitEquiv (H : Type*) : (Σ l : List H, Fin (l.length + 1)) ≃ List H × List H where
  toFun x := (x.1.take x.2, x.1.drop x.2)
  invFun y := ⟨y.1 ++ y.2, ⟨y.1.length, by rw [List.length_append]; omega⟩⟩
  left_inv := by
    have aux : ∀ (l l' : List H) (n : Fin (l.length + 1)) (n' : Fin (l'.length + 1)), l = l' →
        (n : ℕ) = n' → (⟨l, n⟩ : Σ l : List H, Fin (l.length + 1)) = ⟨l', n'⟩ := by
      rintro l _ n n' rfl h
      rw [Fin.ext h]
    rintro ⟨l, n⟩
    exact aux _ _ _ _ (List.take_append_drop _ _) (by simp; omega)
  right_inv := by rintro ⟨l, l'⟩; simp

theorem tsum_split_ennreal (F : List H → List H → ℝ≥0∞) :
    ∑' l : List H, ∑ n : Fin (l.length + 1), F (l.take n) (l.drop n) = ∑' l₁, ∑' l₂, F l₁ l₂ := by
  rw [← ENNReal.tsum_prod, ← (splitEquiv H).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun l => ?_
  rw [tsum_fintype]
  rfl

theorem tsum_split {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (F : List H → List H → E)
    (hF : Summable fun x : List H × List H => F x.1 x.2) :
    ∑' l : List H, ∑ n : Fin (l.length + 1), F (l.take n) (l.drop n) =
      ∑' x : List H × List H, F x.1 x.2 := by
  rw [← (splitEquiv H).tsum_eq fun x => F x.1 x.2,
    Summable.tsum_sigma (f := fun y => F (splitEquiv H y).1 (splitEquiv H y).2)
      ((splitEquiv H).summable_iff.2 hF)]
  refine tsum_congr fun l => ?_
  rw [tsum_fintype]
  rfl

/-! ### Values of words -/

section WordVal

variable {R : Type*} [NormedRing R]

theorem wordVal_eq [DecidableEq H] (p : H → R) (l : List H) :
    wordVal p l = Ell1.single l.prod (l.map p).prod := by
  unfold wordVal
  congr!

@[simp] theorem wordVal_nil (p : H → R) : wordVal p [] = 1 := by
  classical
  rw [wordVal_eq, Ell1.one_def]; simp

theorem wordVal_singleton [DecidableEq H] (p : H → R) (g : H) :
    wordVal p [g] = Ell1.single g (p g) := by
  rw [wordVal_eq]; simp

theorem wordVal_append (p : H → R) (l₁ l₂ : List H) :
    wordVal p (l₁ ++ l₂) = wordVal p l₁ * wordVal p l₂ := by
  classical
  simp only [wordVal_eq, List.prod_append, List.map_append, Ell1.single_mul_single]

theorem enorm_mul_le' (a b : R) : ‖a * b‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ := by
  simp only [enorm_eq_nnnorm]
  exact_mod_cast nnnorm_mul_le a b

theorem enorm_list_prod_le (p : H → R) (l : List H) :
    ‖(l.map p).prod‖ₑ ≤ max 1 ‖(1 : R)‖ₑ * (l.map fun g => ‖p g‖ₑ).prod := by
  have key : ∀ (g : H) (l : List H),
      ‖((g :: l).map p).prod‖ₑ ≤ ((g :: l).map fun g => ‖p g‖ₑ).prod := by
    intro g l
    induction l generalizing g with
    | nil => simp
    | cons h l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      exact (enorm_mul_le' _ _).trans (mul_le_mul_right (ih h) _)
  rcases l with _ | ⟨g, l⟩
  · simp
  · exact (key g l).trans (le_mul_of_one_le_left' (le_max_left _ _))

theorem enorm_wordVal_le (p : H → R) (l : List H) :
    ‖wordVal p l‖ₑ ≤ max 1 ‖(1 : R)‖ₑ * (l.map fun g => ‖p g‖ₑ).prod := by
  classical
  rw [wordVal_eq, ← ofReal_norm, Ell1.norm_single, ofReal_norm]
  exact enorm_list_prod_le p l

theorem max_one_enorm_ne_top (R : Type*) [NormedRing R] : max 1 ‖(1 : R)‖ₑ ≠ ⊤ := by
  simp

theorem max_one_enorm_eq {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1) :
    max 1 ‖(1 : R)‖ₑ = 1 := by
  refine max_eq_left ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 h1

end WordVal

namespace WordKer

/-! ### The algebra of word kernels -/

/-- The product of word kernels: `(κ * κ') l = ∑_{l = l₁ ++ l₂} κ l₁ * κ' l₂`. -/
def mul (κ κ' : WordKer H S) : WordKer H S := fun l =>
  ∑ n : Fin (l.length + 1), κ (l.take n) * κ' (l.drop n)

theorem mul_apply (κ κ' : WordKer H S) (l : List H) (i j : S) :
    κ.mul κ' l i j = ∑ n : Fin (l.length + 1), ∑ k, κ (l.take n) i k * κ' (l.drop n) k j := by
  simp only [mul, Matrix.sum_apply, Matrix.mul_apply]

/-- The kernel supported on the empty word. -/
def const (H : Type*) (M : Matrix S S ℝ) : WordKer H S
  | [] => M
  | _ :: _ => 0

/-- The kernel supported on the words of length one, with the constant value `M`. -/
def letter (H : Type*) (M : Matrix S S ℝ) : WordKer H S
  | [_] => M
  | _ => 0

@[simp] theorem const_nil (M : Matrix S S ℝ) : const H M [] = M := rfl
@[simp] theorem const_cons (M : Matrix S S ℝ) (g : H) (l : List H) : const H M (g :: l) = 0 := rfl
@[simp] theorem letter_nil (M : Matrix S S ℝ) : letter H M [] = 0 := rfl
@[simp] theorem letter_singleton (M : Matrix S S ℝ) (g : H) : letter H M [g] = M := rfl
@[simp] theorem letter_cons_cons (M : Matrix S S ℝ) (g h : H) (l : List H) :
    letter H M (g :: h :: l) = 0 := rfl

/-! ### Row sums -/

section RowSum

variable (κ κ' : WordKer H S) (A : H → ℝ≥0∞) (i : S)

theorem rowSum_def : κ.rowSum A i = ∑' l : List H, ∑ j, ‖κ l i j‖ₑ * (l.map A).prod := rfl

theorem entrySum_le_rowSum (j : S) :
    ∑' l : List H, ‖κ l i j‖ₑ * (l.map A).prod ≤ κ.rowSum A i :=
  ENNReal.tsum_le_tsum fun l => Finset.single_le_sum
    (f := fun j => ‖κ l i j‖ₑ * (l.map A).prod) (fun _ _ => zero_le) (Finset.mem_univ j)

theorem rowSum_eq_sum : κ.rowSum A i = ∑ j, ∑' l : List H, ‖κ l i j‖ₑ * (l.map A).prod :=
  Summable.tsum_finsetSum fun _ _ => ENNReal.summable

theorem list_prod_mono {A B : H → ℝ≥0∞} (h : ∀ g, A g ≤ B g) (l : List H) :
    (l.map A).prod ≤ (l.map B).prod := by
  induction l with
  | nil => simp
  | cons g l ih => simpa using mul_le_mul' (h g) ih

theorem rowSum_mono {A B : H → ℝ≥0∞} (h : ∀ g, A g ≤ B g) : κ.rowSum A i ≤ κ.rowSum B i :=
  ENNReal.tsum_le_tsum fun l => Finset.sum_le_sum fun _ _ => mul_le_mul_right (list_prod_mono h l) _

theorem rowSum_zero : (0 : WordKer H S).rowSum A i = 0 := by simp [rowSum_def]

theorem rowSum_add_le : (κ + κ').rowSum A i ≤ κ.rowSum A i + κ'.rowSum A i := by
  rw [rowSum_def, rowSum_def, rowSum_def, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← add_mul]
  exact mul_le_mul_left (enorm_add_le _ _) _

theorem rowSum_smul (c : ℝ) : (c • κ).rowSum A i = ‖c‖ₑ * κ.rowSum A i := by
  rw [rowSum_def, rowSum_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← enorm_mul]; rfl

theorem rowSum_neg : (-κ).rowSum A i = κ.rowSum A i := by
  have h := rowSum_smul κ A i (-1)
  simpa using h

theorem rowSum_sub_le : (κ - κ').rowSum A i ≤ κ.rowSum A i + κ'.rowSum A i := by
  rw [sub_eq_add_neg, ← rowSum_neg κ']
  exact rowSum_add_le _ _ _ _

theorem rowSum_const (M : Matrix S S ℝ) : (const H M).rowSum A i = ∑ j, ‖M i j‖ₑ := by
  rw [rowSum_def, tsum_eq_single []]
  · simp
  · rintro (_ | ⟨g, l⟩) h
    · exact absurd rfl h
    · simp

theorem rowSum_letter (M : Matrix S S ℝ) :
    (letter H M).rowSum A i = (∑ j, ‖M i j‖ₑ) * ∑' g, A g := by
  have hinj : Function.Injective fun g : H => [g] := fun _ _ h => List.singleton_injective h
  rw [rowSum_def, ← hinj.tsum_eq, ← ENNReal.tsum_mul_left]
  · exact tsum_congr fun g => by simp [Finset.sum_mul]
  · rintro (_ | ⟨g, _ | ⟨h, l⟩⟩) hl
    · simp at hl
    · exact ⟨g, rfl⟩
    · simp at hl

/-- Row sums are submultiplicative. -/
theorem rowSum_mul_le {C : ℝ≥0∞} (hC : ∀ k, κ'.rowSum A k ≤ C) :
    (κ.mul κ').rowSum A i ≤ κ.rowSum A i * C := by
  calc (κ.mul κ').rowSum A i
      ≤ ∑' l : List H, ∑ n : Fin (l.length + 1), ∑ k, (‖κ (l.take n) i k‖ₑ * ((l.take n).map A).prod) *
          ∑ j, ‖κ' (l.drop n) k j‖ₑ * ((l.drop n).map A).prod := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        calc ∑ j, ‖κ.mul κ' l i j‖ₑ * (l.map A).prod
            ≤ ∑ j, (∑ n : Fin (l.length + 1), ∑ k, ‖κ (l.take n) i k‖ₑ * ‖κ' (l.drop n) k j‖ₑ) *
                (l.map A).prod := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_left ?_ _
              rw [mul_apply]
              refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
              refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [enorm_mul]
          _ = _ := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
              have hl : (l.map A).prod = ((l.take n).map A).prod * ((l.drop n).map A).prod := by
                rw [← List.prod_append, ← List.map_append, List.take_append_drop]
              rw [hl]; ring
    _ = ∑' l₁, ∑' l₂, ∑ k, (‖κ l₁ i k‖ₑ * (l₁.map A).prod) * ∑ j, ‖κ' l₂ k j‖ₑ * (l₂.map A).prod :=
        tsum_split_ennreal fun l₁ l₂ => ∑ k, (‖κ l₁ i k‖ₑ * (l₁.map A).prod) *
          ∑ j, ‖κ' l₂ k j‖ₑ * (l₂.map A).prod
    _ = ∑' l₁, ∑ k, (‖κ l₁ i k‖ₑ * (l₁.map A).prod) * κ'.rowSum A k := by
        refine tsum_congr fun l₁ => ?_
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.tsum_mul_left, rowSum_def]
    _ ≤ ∑' l₁, (∑ k, ‖κ l₁ i k‖ₑ * (l₁.map A).prod) * C := by
        refine ENNReal.tsum_le_tsum fun l₁ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => mul_le_mul_right (hC k) _
    _ = κ.rowSum A i * C := by rw [ENNReal.tsum_mul_right, rowSum_def]

end RowSum

/-! ### Evaluation -/

section Eval

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {κ κ' : WordKer H S} {p : H → R}

theorem eval_apply (κ : WordKer H S) (p : H → R) (i j : S) :
    κ.eval p i j = ∑' l, κ l i j • wordVal p l := rfl

theorem tsum_enorm_eval_le (κ : WordKer H S) (p : H → R) (i j : S) :
    ∑' l, ‖κ l i j • wordVal p l‖ₑ ≤
      max 1 ‖(1 : R)‖ₑ * ∑' l : List H, ‖κ l i j‖ₑ * (l.map fun g => ‖p g‖ₑ).prod := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => (enorm_smul_le).trans ?_
  calc ‖κ l i j‖ₑ * ‖wordVal p l‖ₑ
      ≤ ‖κ l i j‖ₑ * (max 1 ‖(1 : R)‖ₑ * (l.map fun g => ‖p g‖ₑ).prod) :=
        mul_le_mul_right (enorm_wordVal_le p l) _
    _ = _ := by ring

theorem summable_norm_eval {i : S} (h : κ.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤) (j : S) :
    Summable fun l => ‖κ l i j • wordVal p l‖ := by
  refine tsum_enorm_ne_top_iff_summable_norm.1 (ne_top_of_le_ne_top ?_ (tsum_enorm_eval_le κ p i j))
  exact ENNReal.mul_ne_top (max_one_enorm_ne_top R)
    (ne_top_of_le_ne_top h (entrySum_le_rowSum κ _ i j))

variable [CompleteSpace R]

theorem summable_eval {i : S} (h : κ.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤) (j : S) :
    Summable fun l => κ l i j • wordVal p l := (summable_norm_eval h j).of_norm

/-- The rows of `eval κ p` are bounded by the row sums of `κ`. -/
theorem sum_enorm_eval_le (κ : WordKer H S) (p : H → R) (i : S) :
    ∑ j, ‖κ.eval p i j‖ₑ ≤ max 1 ‖(1 : R)‖ₑ * κ.rowSum (fun g => ‖p g‖ₑ) i := by
  rw [rowSum_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => enorm_tsum_le_tsum_enorm.trans (tsum_enorm_eval_le κ p i j)

theorem eval_add (h : ∀ i, κ.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤)
    (h' : ∀ i, κ'.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤) :
    (κ + κ').eval p = κ.eval p + κ'.eval p := by
  ext1 i j
  rw [Matrix.add_apply, eval_apply, eval_apply, eval_apply,
    ← (summable_eval (h i) j).tsum_add (summable_eval (h' i) j)]
  exact tsum_congr fun l => add_smul _ _ _

theorem eval_smul (h : ∀ i, κ.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤) (c : ℝ) :
    (c • κ).eval p = c • κ.eval p := by
  ext1 i j
  rw [Matrix.smul_apply, eval_apply, eval_apply, ← (summable_eval (h i) j).tsum_const_smul c]
  exact tsum_congr fun l => by rw [smul_smul]; rfl

theorem eval_sub (h : ∀ i, κ.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤)
    (h' : ∀ i, κ'.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤) :
    (κ - κ').eval p = κ.eval p - κ'.eval p := by
  ext1 i j
  rw [Matrix.sub_apply, eval_apply, eval_apply, eval_apply,
    ← (summable_eval (h i) j).tsum_sub (summable_eval (h' i) j)]
  exact tsum_congr fun l => sub_smul _ _ _

/-- Evaluation is multiplicative. -/
theorem eval_mul (h : ∀ i, κ.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤)
    (h' : ∀ i, κ'.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤) :
    (κ.mul κ').eval p = κ.eval p * κ'.eval p := by
  ext1 i j
  have hs : ∀ k, Summable fun x : List H × List H =>
      (κ x.1 i k • wordVal p x.1) * (κ' x.2 k j • wordVal p x.2) := fun k =>
    summable_mul_of_summable_norm (f := fun l => κ l i k • wordVal p l)
      (g := fun l => κ' l k j • wordVal p l) (summable_norm_eval (h i) k) (summable_norm_eval (h' k) j)
  rw [Matrix.mul_apply]
  calc (κ.mul κ').eval p i j
      = ∑' l : List H, ∑ n : Fin (l.length + 1), ∑ k,
          (κ (l.take n) i k • wordVal p (l.take n)) * (κ' (l.drop n) k j • wordVal p (l.drop n)) := by
        refine tsum_congr fun l => ?_
        rw [mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_mul_smul_comm, ← wordVal_append, List.take_append_drop]
    _ = ∑' x : List H × List H, ∑ k, (κ x.1 i k • wordVal p x.1) * (κ' x.2 k j • wordVal p x.2) :=
        tsum_split (fun l₁ l₂ => ∑ k, (κ l₁ i k • wordVal p l₁) * (κ' l₂ k j • wordVal p l₂))
          (summable_sum fun k _ => hs k)
    _ = ∑ k, ∑' x : List H × List H, (κ x.1 i k • wordVal p x.1) * (κ' x.2 k j • wordVal p x.2) :=
        Summable.tsum_finsetSum fun k _ => hs k
    _ = ∑ k, κ.eval p i k * κ'.eval p k j := Finset.sum_congr rfl fun k _ =>
        (tsum_mul_tsum_of_summable_norm (f := fun l => κ l i k • wordVal p l)
          (g := fun l => κ' l k j • wordVal p l) (summable_norm_eval (h i) k)
          (summable_norm_eval (h' k) j)).symm

theorem eval_const (M : Matrix S S ℝ) (p : H → R) (i j : S) :
    (const H M).eval p i j = M i j • (1 : Ell1 H R) := by
  rw [eval_apply, tsum_eq_single []]
  · simp
  · rintro (_ | ⟨g, l⟩) h
    · exact absurd rfl h
    · simp

theorem eval_letter (M : Matrix S S ℝ) (p : Ell1 H R) (i j : S) :
    (letter H M).eval p i j = M i j • p := by
  classical
  have hinj : Function.Injective fun g : H => [g] := fun _ _ h => List.singleton_injective h
  rw [eval_apply, ← hinj.tsum_eq]
  · calc ∑' g : H, letter H M [g] i j • wordVal p [g] = ∑' g : H, M i j • Ell1.single g (p g) :=
          tsum_congr fun g => by rw [letter_singleton, wordVal_singleton]
      _ = M i j • p := by rw [p.hasSum_single.summable.tsum_const_smul, p.tsum_single]
  · rintro (_ | ⟨g, _ | ⟨h, l⟩⟩) hl
    · simp at hl
    · exact ⟨g, rfl⟩
    · simp at hl

end Eval

/-! ### Bounds for the norm of `eval` -/

section Norm

attribute [local instance] Matrix.linftyOpNormedRing

variable [DecidableEq S] {R : Type*} [NormedRing R]

theorem matrix_enorm_le {B : Type*} [NormedRing B] {M : Matrix S S B} {C : ℝ≥0∞}
    (h : ∀ i, ∑ j, ‖M i j‖ₑ ≤ C) : ‖M‖ₑ ≤ C := by
  induction C with
  | top => exact le_top
  | coe C =>
    rw [enorm_le_coe]
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => ENNReal.coe_le_coe.1 ?_
    rw [ENNReal.ofNNReal_finsetSum]
    exact h i

variable [NormedAlgebra ℝ R] [CompleteSpace R] {κ κ' : WordKer H S} {p : H → R}

theorem enorm_eval_le {C : ℝ≥0∞} (h : ∀ i, κ.rowSum (fun g => ‖p g‖ₑ) i ≤ C) :
    ‖κ.eval p‖ₑ ≤ max 1 ‖(1 : R)‖ₑ * C :=
  matrix_enorm_le fun i => (sum_enorm_eval_le κ p i).trans (mul_le_mul_right (h i) _)

/-- If `‖1‖ ≤ 1`, the norm of `eval κ p` is at most the supremum of the row sums. -/
theorem enorm_eval_le_of_norm_one (h1 : ‖(1 : R)‖ ≤ 1) {C : ℝ≥0∞}
    (h : ∀ i, κ.rowSum (fun g => ‖p g‖ₑ) i ≤ C) : ‖κ.eval p‖ₑ ≤ C := by
  simpa only [max_one_enorm_eq h1, one_mul] using enorm_eval_le h

theorem norm_eval_le (h1 : ‖(1 : R)‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, κ.rowSum (fun g => ‖p g‖ₑ) i ≤ ENNReal.ofReal C) : ‖κ.eval p‖ ≤ C := by
  have := enorm_eval_le_of_norm_one h1 h
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hC] at this

end Norm

/-! ### Naturality -/

section Natural

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {R' : Type*} [NormedRing R'] [NormedAlgebra ℝ R'] [CompleteSpace R']
  {κ : WordKer H S} {p : H → R}

/-- A continuous additive map can be applied termwise to `eval`. -/
theorem map_eval {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [T2Space E] {i : S} (h : κ.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤) (j : S)
    (φ : Ell1 H R →+ E) (hφ : Continuous φ) :
    φ (κ.eval p i j) = ∑' l, κ l i j • φ (wordVal p l) := by
  rw [eval_apply, (summable_eval h j).map_tsum φ hφ]
  exact tsum_congr fun l => map_real_smul φ hφ _ _

omit [NormedAlgebra ℝ R] [NormedAlgebra ℝ R'] in
theorem map_wordVal (f : R →+* R') (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖) (p : H → R) (l : List H) :
    Ell1.map H f hf (wordVal p l) = wordVal (fun g => f (p g)) l := by
  classical
  rw [wordVal_eq, wordVal_eq, Ell1.map_single, map_list_prod, List.map_map]
  rfl

/-- `eval` is natural for bounded ring homomorphisms. -/
theorem eval_map (f : R →+* R') (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖)
    (h : ∀ i, κ.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤) :
    κ.eval (fun g => f (p g)) = (κ.eval p).map (Ell1.map H f hf) := by
  ext1 i j
  rw [Matrix.map_apply, eval_apply]
  refine Eq.trans (tsum_congr fun l => ?_)
    (map_eval (h i) j (Ell1.map H f hf : Ell1 H R →+ Ell1 H R') (Ell1.continuous_map f hf)).symm
  rw [← map_wordVal f hf]; rfl

/-! #### Sums of two corners -/

variable {R₁ : Type*} [NormedRing R₁] [NormedAlgebra ℝ R₁] [CompleteSpace R₁]
  {R₂ : Type*} [NormedRing R₂] [NormedAlgebra ℝ R₂] [CompleteSpace R₂]

omit [NormedAlgebra ℝ R] [CompleteSpace R] [NormedAlgebra ℝ R₁] [CompleteSpace R₁]
  [NormedAlgebra ℝ R₂] [CompleteSpace R₂] in
theorem list_prod_corner (θ₁ : R₁ →ₙ+* R) (θ₂ : R₂ →ₙ+* R) (h12 : ∀ a b, θ₁ a * θ₂ b = 0)
    (h21 : ∀ a b, θ₂ b * θ₁ a = 0) (h1 : θ₁ 1 + θ₂ 1 = 1) (p₁ : H → R₁) (p₂ : H → R₂) (l : List H) :
    (l.map fun g => θ₁ (p₁ g) + θ₂ (p₂ g)).prod = θ₁ (l.map p₁).prod + θ₂ (l.map p₂).prod := by
  induction l with
  | nil => simpa using h1.symm
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, map_mul, map_mul, add_mul, mul_add, mul_add, h12, h21, add_zero, zero_add]

/-- `eval` at a sum of two complementary corners. -/
theorem eval_corner (θ₁ : R₁ →ₙ+* R) (θ₂ : R₂ →ₙ+* R) (h12 : ∀ a b, θ₁ a * θ₂ b = 0)
    (h21 : ∀ a b, θ₂ b * θ₁ a = 0) (h1 : θ₁ 1 + θ₂ 1 = 1)
    (hθ₁ : ∃ C : ℝ, ∀ r, ‖θ₁ r‖ ≤ C * ‖r‖) (hθ₂ : ∃ C : ℝ, ∀ r, ‖θ₂ r‖ ≤ C * ‖r‖)
    {p₁ : H → R₁} {p₂ : H → R₂} (h₁ : ∀ i, κ.rowSum (fun g => ‖p₁ g‖ₑ) i ≠ ⊤)
    (h₂ : ∀ i, κ.rowSum (fun g => ‖p₂ g‖ₑ) i ≠ ⊤) (i j : S) :
    κ.eval (fun g => θ₁ (p₁ g) + θ₂ (p₂ g)) i j =
      Ell1.mapNonUnital H θ₁ hθ₁ (κ.eval p₁ i j) + Ell1.mapNonUnital H θ₂ hθ₂ (κ.eval p₂ i j) := by
  classical
  have c₁ := Ell1.continuous_mapNonUnital (G := H) θ₁ hθ₁
  have c₂ := Ell1.continuous_mapNonUnital (G := H) θ₂ hθ₂
  have s₁ : HasSum (fun l => κ l i j • Ell1.mapNonUnital H θ₁ hθ₁ (wordVal p₁ l))
      (Ell1.mapNonUnital H θ₁ hθ₁ (κ.eval p₁ i j)) := by
    refine ((summable_eval (h₁ i) j).hasSum.map (Ell1.mapNonUnital H θ₁ hθ₁) c₁).congr_fun ?_
    exact fun l => (map_real_smul (Ell1.mapNonUnital H θ₁ hθ₁) c₁ _ _).symm
  have s₂ : HasSum (fun l => κ l i j • Ell1.mapNonUnital H θ₂ hθ₂ (wordVal p₂ l))
      (Ell1.mapNonUnital H θ₂ hθ₂ (κ.eval p₂ i j)) := by
    refine ((summable_eval (h₂ i) j).hasSum.map (Ell1.mapNonUnital H θ₂ hθ₂) c₂).congr_fun ?_
    exact fun l => (map_real_smul (Ell1.mapNonUnital H θ₂ hθ₂) c₂ _ _).symm
  rw [eval_apply, ← (s₁.add s₂).tsum_eq]
  refine tsum_congr fun l => ?_
  rw [← smul_add]
  congr 1
  rw [wordVal_eq, wordVal_eq, wordVal_eq, Ell1.mapNonUnital_single, Ell1.mapNonUnital_single,
    ← Ell1.single_add, list_prod_corner θ₁ θ₂ h12 h21 h1]

/-! #### Change of groups -/

variable {G : Type*} [Group G]

/-- The kernel on `G` with the values of `κ` on the words with letters in the image of `f`. -/
def push (f : H →* G) (κ : WordKer H S) : WordKer G S := Function.extend (List.map f) κ 0

omit [Fintype S] in
theorem push_map (f : H →* G) (hf : Function.Injective f) (κ : WordKer H S) (l : List H) :
    push f κ (l.map f) = κ l := (List.map_injective_iff.2 hf).extend_apply _ _ _

theorem rowSum_push (f : H →* G) (hf : Function.Injective f) (κ : WordKer H S) (A : G → ℝ≥0∞)
    (i : S) : (push f κ).rowSum A i = κ.rowSum (fun h => A (f h)) i := by
  rw [rowSum_def, rowSum_def, ← (List.map_injective_iff.2 hf).tsum_eq]
  · refine tsum_congr fun l => ?_
    rw [push_map f hf, List.map_map]; rfl
  · intro l hl
    by_contra h
    refine hl ?_
    change ∑ j, ‖push f κ l i j‖ₑ * (l.map A).prod = 0
    have h0 : push f κ l = 0 := Function.extend_apply' _ _ _ h
    simp [h0]

theorem mapDomain_wordVal (f : H →* G) (hf : Function.Injective f) (p : G → R) (l : List H) :
    Ell1.mapDomain R f hf (wordVal (fun h => p (f h)) l) = wordVal p (l.map f) := by
  classical
  rw [wordVal_eq, wordVal_eq, Ell1.mapDomain_single, map_list_prod, List.map_map]
  rfl

/-- `eval` is natural for injective group homomorphisms. -/
theorem eval_push (f : H →* G) (hf : Function.Injective f) (κ : WordKer H S) (p : G → R)
    (h : ∀ i, κ.rowSum (fun g => ‖p (f g)‖ₑ) i ≠ ⊤) :
    (push f κ).eval p = (κ.eval fun h => p (f h)).map (Ell1.mapDomain R f hf) := by
  ext1 i j
  rw [Matrix.map_apply, eval_apply, ← (List.map_injective_iff.2 hf).tsum_eq]
  · refine Eq.trans (tsum_congr fun l => ?_)
      (map_eval (h i) j (Ell1.mapDomain R f hf : Ell1 H R →+ Ell1 G R)
        (Ell1.continuous_mapDomain f hf)).symm
    rw [push_map f hf, ← mapDomain_wordVal f hf]; rfl
  · intro l hl
    by_contra h'
    refine hl ?_
    change push f κ l i j • wordVal p l = 0
    have h0 : push f κ l = 0 := Function.extend_apply' _ _ _ h'
    simp [h0]

/-- `eval` at an element coming from the subgroup. -/
theorem eval_push_mapDomain (f : H →* G) (hf : Function.Injective f) (κ : WordKer H S)
    (p : Ell1 H R) (h : ∀ i, κ.rowSum (fun g => ‖p g‖ₑ) i ≠ ⊤) :
    (push f κ).eval (Ell1.mapDomain R f hf p) = (κ.eval p).map (Ell1.mapDomain R f hf) := by
  have e : (fun h => Ell1.mapDomain R f hf p (f h)) = p := funext fun h => Ell1.mapDomain_apply f hf p h
  have := eval_push f hf κ (Ell1.mapDomain R f hf p) (by simpa [e] using h)
  rwa [e] at this

end Natural

/-! ### Zero propagation -/

section Control

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MulAction H X]
  {y : ι → X} {p : H → Matrix ι ι 𝕜}

theorem ctrl_list_prod (hp : ∀ g i j, p g i j ≠ 0 → y i = g • y j) (l : List H) (i j : ι)
    (h : (l.map p).prod i j ≠ 0) : y i = l.prod • y j := by
  induction l generalizing i with
  | nil =>
    rw [List.map_nil, List.prod_nil] at h
    have hij : i = j := by by_contra hij; exact h (Matrix.one_apply_ne hij)
    rw [hij, List.prod_nil, one_smul]
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [hp g i k (left_ne_zero_of_mul hk), ih k (right_ne_zero_of_mul hk), List.prod_cons, mul_smul]

theorem ctrl_wordVal (hp : ∀ g i j, p g i j ≠ 0 → y i = g • y j) (l : List H) (h : H) (i j : ι)
    (hne : wordVal p l h i j ≠ 0) : y i = h • y j := by
  classical
  rw [wordVal_eq, Ell1.single_apply] at hne
  split_ifs at hne with hh
  · rw [hh]; exact ctrl_list_prod hp l i j hne
  · exact absurd rfl hne

/-- Zero propagation of `p` is inherited by `eval κ p`. -/
theorem ctrl_eval (hp : ∀ g i j, p g i j ≠ 0 → y i = g • y j)
    (κ : WordKer H S) (s t : S) (h : H) (i j : ι) (hne : κ.eval p s t h i j ≠ 0) :
    y i = h • y j := by
  by_contra hy
  refine hne ?_
  rw [eval_apply]
  by_cases hs : Summable fun l => κ l s t • wordVal p l
  · let φ : Ell1 H (Matrix ι ι 𝕜) →+ 𝕜 :=
      (Matrix.entryAddMonoidHom 𝕜 i j).comp (Ell1.evalHom H (Matrix ι ι 𝕜) h)
    have hφ : Continuous φ := by
      refine Continuous.comp (g := Matrix.entryAddMonoidHom 𝕜 i j) ?_ (Ell1.continuous_evalHom h)
      exact AddMonoidHomClass.continuous_of_bound (Matrix.entryAddMonoidHom 𝕜 i j) 1 fun M => by
        simpa using Ell1.matrix_norm_entry_le M i j
    change φ (∑' l, κ l s t • wordVal p l) = 0
    rw [hs.map_tsum φ hφ]
    refine (tsum_congr fun l => ?_).trans tsum_zero
    rw [map_real_smul φ hφ]
    have hz : φ (wordVal p l) = 0 := by
      by_contra h0
      exact hy (ctrl_wordVal hp l h i j h0)
    rw [hz, smul_zero]
  · rw [tsum_eq_zero_of_not_summable hs]; rfl

end Control

end WordKer

end Bost
