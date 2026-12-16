import Bost.An.Channel.Calc

/-!
# Scores

Linear functionals of finitely supported vectors, the scores `E_r(P,y)`, and the bound for the number of
centres with score `> 1/2` ([5, Lemma 4.3]).
-/

open scoped BigOperators ContDiff

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Bost.An

variable {H : Type} [Group H]

/-- The linear functional `P ↦ ∑ P_h a_h`. -/
def lin (a : H → ℝ) (P : H →₀ ℝ) : ℝ := P.sum fun h c => c * a h

theorem lin_eq (a : H → ℝ) (P : H →₀ ℝ) : lin a P = Finsupp.linearCombination ℝ a P := rfl

theorem lin_eq_sum (a : H → ℝ) {P : H →₀ ℝ} {S : Finset H} (hP : P.support ⊆ S) :
    lin a P = ∑ h ∈ S, P h * a h :=
  Finsupp.sum_of_support_subset _ hP _ (by simp)

theorem lin_add_smul (a : H → ℝ) (P J : H →₀ ℝ) (t : ℝ) : lin a (P + t • J) = lin a P + t * lin a J := by
  simp [lin_eq]

theorem lin_jump (a : H → ℝ) (h h' : H) : lin a (jump h h') = a h - a h' := by
  simp [lin_eq, jump]

theorem lin_tr (a : H → ℝ) (g : H) (P : H →₀ ℝ) : lin a (tr g P) = lin (fun h => a (g * h)) P := by
  unfold lin tr
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]

theorem Sm_lin (a : H → ℝ) : Sm (lin a) := by
  intro S
  simp only [fun x => lin_eq_sum a (emb_support S x)]
  exact ContDiff.sum fun i _ => (contDiff_emb S i).mul contDiff_const

theorem Dd_lin (a : H → ℝ) (J P : H →₀ ℝ) : Dd J (lin a) P = lin a J := by
  simp only [Dd, lin_add_smul]
  have : HasDerivAt (fun t : ℝ => lin a P + t * lin a J) (1 * lin a J) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _
  rw [this.deriv, one_mul]

theorem lin_mono {a b : H → ℝ} {P : H →₀ ℝ} (hP : IsProb P) (h : ∀ x, P x ≠ 0 → a x ≤ b x) :
    lin a P ≤ lin b P := by
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x ?_) (hP.1 x)
  exact Finsupp.mem_support_iff.1 hx

theorem lin_const {P : H →₀ ℝ} (hP : IsProb P) (c : ℝ) : lin (fun _ => c) P = c := by
  unfold lin
  rw [← Finsupp.sum_mul, hP.2, one_mul]

theorem lin_nonneg {a : H → ℝ} {P : H →₀ ℝ} (hP : IsProb P) (h : ∀ x, 0 ≤ a x) : 0 ≤ lin a P := by
  rw [← lin_const hP 0]; exact lin_mono hP fun x _ => h x

theorem lin_le_one {a : H → ℝ} {P : H →₀ ℝ} (hP : IsProb P) (h : ∀ x, a x ≤ 1) : lin a P ≤ 1 := by
  rw [← lin_const hP 1]; exact lin_mono hP fun x _ => h x

theorem lin_add (a b : H → ℝ) (P : H →₀ ℝ) : lin (fun h => a h + b h) P = lin a P + lin b P := by
  simp only [lin, Finsupp.sum, mul_add, Finset.sum_add_distrib]

/-! ### The tent function -/

theorem tent_nonneg (r s : ℝ) : 0 ≤ tent r s := le_min zero_le_one (le_max_left _ _)
theorem tent_le_one (r s : ℝ) : tent r s ≤ 1 := min_le_left _ _

theorem tent_eq_one {r s : ℝ} (hr : 0 < r) (h : s ≤ r) : tent r s = 1 := by
  have : s / r ≤ 1 := (div_le_one hr).2 h
  unfold tent
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

theorem lt_of_tent {r s : ℝ} (hr : 0 < r) (h : tent r s ≠ 0) : s < 2 * r := by
  by_contra h1
  apply h
  have : 2 ≤ s / r := (le_div_iff₀ hr).2 (not_lt.1 h1)
  unfold tent
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem tent_lip {r : ℝ} (hr : 0 < r) (s s' : ℝ) : |tent r s - tent r s'| ≤ |s - s'| / r := by
  unfold tent
  calc _ ≤ |max 0 (2 - s / r) - max 0 (2 - s' / r)| := by
        simpa using abs_min_sub_min_le_max 1 (max 0 (2 - s / r)) 1 (max 0 (2 - s' / r))
    _ ≤ |(2 - s / r) - (2 - s' / r)| := by
        simpa using abs_max_sub_max_le_max 0 (2 - s / r) 0 (2 - s' / r)
    _ = |s - s'| / r := by
        rw [show (2 - s / r) - (2 - s' / r) = -((s - s') / r) by ring, abs_neg, abs_div,
          abs_of_pos hr]

/-! ### Length functions -/

variable (L : WordLen H)

theorem len_sub (g h y : H) : |(L.len (g⁻¹ * y) : ℝ) - L.len (h⁻¹ * y)| ≤ L.len (g⁻¹ * h) := by
  have h1 : L.len (g⁻¹ * y) ≤ L.len (g⁻¹ * h) + L.len (h⁻¹ * y) := by
    have := L.len_mul (g⁻¹ * h) (h⁻¹ * y); simpa [mul_assoc] using this
  have h2 : L.len (h⁻¹ * y) ≤ L.len (g⁻¹ * h) + L.len (g⁻¹ * y) := by
    have := L.len_mul (h⁻¹ * g) (g⁻¹ * y)
    have e : L.len (h⁻¹ * g) = L.len (g⁻¹ * h) := by rw [← L.len_inv]; simp
    rw [e] at this; simpa [mul_assoc] using this
  have h1' : (L.len (g⁻¹ * y) : ℝ) ≤ L.len (g⁻¹ * h) + L.len (h⁻¹ * y) := by exact_mod_cast h1
  have h2' : (L.len (h⁻¹ * y) : ℝ) ≤ L.len (g⁻¹ * h) + L.len (g⁻¹ * y) := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

/-- The ball about `1`. -/
def ballF (n : ℕ) : Finset H := (L.finite_ball n).toFinset

theorem mem_ballF {n : ℕ} {g : H} : g ∈ ballF L n ↔ L.len g ≤ n := by simp [ballF]

theorem one_mem_ballF (n : ℕ) : (1 : H) ∈ ballF L n := by simp [mem_ballF, L.len_one]

/-- All balls of radius `k r`, `k ≤ 22`, have at most `e^{γ r}` elements. -/
theorem exists_growth : ∃ γ : ℝ, 1 ≤ γ ∧ ∀ r k : ℕ, 1 ≤ r → k ≤ 22 * r →
    ((ballF L k).card : ℝ) ≤ Real.exp (γ * r) := by
  obtain ⟨c, hc⟩ := L.growth
  refine ⟨23 * |c| + 1, by linarith [abs_nonneg c], fun r k hr hk => ?_⟩
  have h1 := hc k
  rw [Set.ncard_eq_toFinset_card _ (L.finite_ball k)] at h1
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (k : ℝ) ≤ 22 * r := by exact_mod_cast hk
  calc c * (k + 1) ≤ |c| * (23 * r) :=
        mul_le_mul (le_abs_self c) (by linarith) (by positivity) (abs_nonneg _)
    _ ≤ _ := by nlinarith [abs_nonneg c]

include L in
theorem countable_of_wordLen : Countable H := by
  rw [← Set.countable_univ_iff]
  have : (Set.univ : Set H) = ⋃ n : ℕ, {g | L.len g ≤ n} := by
    ext g; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]; exact ⟨L.len g, by simp⟩
  rw [this]
  exact Set.countable_iUnion fun n => (L.finite_ball n).countable

/-! ### Scores -/

variable {L} {r : ℝ}

theorem score_eq (r : ℝ) (P : H →₀ ℝ) (y : H) :
    score L r P y = lin (fun h => tent r (L.len (h⁻¹ * y))) P := rfl

theorem score_tr (g : H) (P : H →₀ ℝ) (y : H) : score L r (tr g P) (g * y) = score L r P y := by
  rw [score_eq, score_eq, lin_tr]; simp [mul_assoc]

theorem score_tr' (g : H) (P : H →₀ ℝ) (y : H) : score L r (tr g P) y = score L r P (g⁻¹ * y) := by
  rw [← score_tr g P (g⁻¹ * y), mul_inv_cancel_left]

theorem score_nonneg {P : H →₀ ℝ} (hP : IsProb P) (y : H) : 0 ≤ score L r P y :=
  lin_nonneg hP fun _ => tent_nonneg _ _

theorem score_le_one {P : H →₀ ℝ} (hP : IsProb P) (y : H) : score L r P y ≤ 1 :=
  lin_le_one hP fun _ => tent_le_one _ _

theorem Sm_score (y : H) : Sm fun P => score L r P y := Sm_lin _

/-- The derivative of the score. -/
def dscore (L : WordLen H) (r : ℝ) (y h h' : H) : ℝ := tent r (L.len (h⁻¹ * y)) - tent r (L.len (h'⁻¹ * y))

theorem Dd_score (y h h' : H) (P : H →₀ ℝ) :
    Dd (jump h h') (fun P => score L r P y) P = dscore L r y h h' := by
  have : (fun P => score L r P y) = lin (fun h => tent r (L.len (h⁻¹ * y))) := rfl
  rw [this, Dd_lin, lin_jump]; rfl

theorem abs_dscore_le_one (y h h' : H) : |dscore L r y h h'| ≤ 1 := by
  unfold dscore
  rw [abs_le]
  constructor <;> linarith [tent_nonneg r (L.len (h⁻¹ * y)), tent_nonneg r (L.len (h'⁻¹ * y)),
    tent_le_one r (L.len (h⁻¹ * y)), tent_le_one r (L.len (h'⁻¹ * y))]

theorem abs_dscore_le (hr : 0 < r) (y h h' : H) : |dscore L r y h h'| ≤ L.len (h⁻¹ * h') / r :=
  (tent_lip hr _ _).trans (div_le_div_of_nonneg_right (len_sub L h h' y) hr.le)

/-- Where scores of vectors supported in `S` can be nonzero. -/
theorem score_LF (hr : 0 < r) (S : Finset H) : ∃ T : Finset H, ∀ P : H →₀ ℝ, P.support ⊆ S →
    ∀ y, y ∉ T → score L r P y = 0 := by
  classical
  refine ⟨S.biUnion fun h => (ballF L ⌈2 * r⌉₊).image (h * ·), fun P hP y hy => ?_⟩
  rw [score_eq, lin_eq_sum _ hP]
  refine Finset.sum_eq_zero fun h hh => ?_
  by_cases h0 : tent r (L.len (h⁻¹ * y)) = 0
  · rw [h0, mul_zero]
  · exfalso
    apply hy
    refine Finset.mem_biUnion.2 ⟨h, hh, Finset.mem_image.2 ⟨h⁻¹ * y, ?_, by simp⟩⟩
    rw [mem_ballF]
    have := (lt_of_tent hr h0).le.trans (Nat.le_ceil _)
    exact_mod_cast this

/-- Two centres of score `> 1/2` have distance at most `4r`. -/
theorem centres_close (hr : 0 < r) {P : H →₀ ℝ} (hP : IsProb P) {y z : H}
    (hy : 1 / 2 < score L r P y) (hz : 1 / 2 < score L r P z) : (L.len (y⁻¹ * z) : ℝ) ≤ 4 * r := by
  by_contra hcon
  have : lin (fun h => tent r (L.len (h⁻¹ * y)) + tent r (L.len (h⁻¹ * z))) P ≤ 1 := by
    refine lin_le_one hP fun h => ?_
    by_cases h1 : tent r (L.len (h⁻¹ * y)) = 0
    · rw [h1, zero_add]; exact tent_le_one _ _
    by_cases h2 : tent r (L.len (h⁻¹ * z)) = 0
    · rw [h2, add_zero]; exact tent_le_one _ _
    exfalso
    apply hcon
    have h3 := lt_of_tent hr h1
    have h4 := lt_of_tent hr h2
    have h5 := L.len_mul (y⁻¹ * h) (h⁻¹ * z)
    have e : L.len (y⁻¹ * h) = L.len (h⁻¹ * y) := by rw [← L.len_inv]; simp
    rw [e] at h5
    have h6 : (L.len (y⁻¹ * z) : ℝ) ≤ L.len (h⁻¹ * y) + L.len (h⁻¹ * z) := by
      have : y⁻¹ * h * (h⁻¹ * z) = y⁻¹ * z := by group
      rw [this] at h5; exact_mod_cast h5
    linarith
  rw [lin_add] at this
  rw [score_eq] at hy hz
  linarith

/-- The finite set of centres of score `> 1/2`. -/
theorem centres_card {r : ℕ} (hr : 1 ≤ r) {P : H →₀ ℝ} (hP : IsProb P) :
    ∃ T : Finset H, (∀ y, y ∈ T ↔ 1 / 2 < score L r P y) ∧ T.card ≤ (ballF L (4 * r)).card := by
  classical
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  by_cases h : ∃ y, 1 / 2 < score L r P y
  · obtain ⟨y, hy⟩ := h
    refine ⟨((ballF L (4 * r)).image (y * ·)).filter fun z => 1 / 2 < score L r P z, fun z => ?_, ?_⟩
    · rw [Finset.mem_filter, and_iff_right_iff_imp]
      intro hz
      refine Finset.mem_image.2 ⟨y⁻¹ * z, ?_, by simp⟩
      rw [mem_ballF]
      exact_mod_cast centres_close hr' hP hy hz
    · exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  · push Not at h
    exact ⟨∅, fun y => by simpa using h y, by simp⟩

theorem score_range_finite (hr : 0 < r) (P : H →₀ ℝ) : (Set.range (score L r P)).Finite := by
  classical
  obtain ⟨T, hT⟩ := score_LF (L := L) hr P.support
  refine (((T.image (score L r P)) ∪ {0}).finite_toSet).subset ?_
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ T
  · simp only [Finset.coe_union, Finset.coe_image]; left; exact ⟨y, hy, rfl⟩
  · simp [hT P subset_rfl y hy]

theorem score_le_qmax (hr : 0 < r) (P : H →₀ ℝ) (y : H) : score L r P y ≤ qmax L r P :=
  le_ciSup (score_range_finite hr P).bddAbove y

theorem exists_qmax (hr : 0 < r) (P : H →₀ ℝ) : ∃ y, score L r P y = qmax L r P :=
  (Set.range_nonempty (score L r P)).csSup_mem (score_range_finite hr P)

theorem score_le_phi (hr : 0 < r) (P : H →₀ ℝ) (y : H) : score L r P y ≤ 0.8 + phi L r P := by
  have h1 := score_le_qmax (L := L) hr P y
  have h2 : qmax L r P - 0.8 ≤ phi L r P := le_max_right _ _
  linarith

theorem phi_nonneg (P : H →₀ ℝ) : 0 ≤ phi L r P := le_max_left _ _

theorem phi_le_one (hr : 0 < r) {P : H →₀ ℝ} (hP : IsProb P) : phi L r P ≤ 1 := by
  obtain ⟨y, hy⟩ := exists_qmax (L := L) hr P
  have := score_le_one (L := L) (r := r) hP y
  exact max_le zero_le_one (by linarith)

/-! ### Cut-offs of scores -/

/-- A smooth cut-off: `0` on `(-∞, a]`, `1` on `[b, ∞)`. -/
structure Cut (φ : ℝ → ℝ) (a b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ s, 0 ≤ φ s
  le_one : ∀ s, φ s ≤ 1
  zero : ∀ s ≤ a, φ s = 0
  one : ∀ s, b ≤ s → φ s = 1

/-- Derivatives of a cut-off of a score. -/
theorem Cut.db {φ : ℝ → ℝ} {a b : ℝ} (hφ : Cut φ a b) (ha : 1 / 2 < a) (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : WordLen H) (r : ℝ) (y : H),
      Db n K (fun P => if 1 / 2 < score L r P y then 1 else 0) fun P => φ (score L r P y) := by
  have hcont : ∀ k : ℕ, Continuous (iteratedDeriv k φ) := fun k =>
    hφ.smooth.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hb : ∀ k : ℕ, ∃ C : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv k φ s| ≤ C := fun k => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont k).continuousOn
      (s := Set.Icc (0 : ℝ) 1)
    exact ⟨C, hC⟩
  choose C hC using hb
  have hz : ∀ k : ℕ, ∀ s, s < a → iteratedDeriv k φ s = 0 := by
    intro k s hs
    have : φ =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with t ht using hφ.zero t (le_of_lt ht)
    rw [this.iteratedDeriv_eq]; simp
  refine ⟨1 + ∑ k ∈ Finset.range (n + 1), |C k|, ?_, fun L r y => ?_⟩
  · have : 0 ≤ ∑ k ∈ Finset.range (n + 1), |C k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine Db.comp_lin (Sm_score y) (dscore L r y) (abs_dscore_le_one y) (Dd_score y) hφ.smooth ?_
  intro k hk P hP
  split_ifs with h
  · rw [mul_one]
    have h1 := hC k _ ⟨score_nonneg (L := L) (r := r) hP y, score_le_one hP y⟩
    have h2 : |C k| ≤ ∑ k ∈ Finset.range (n + 1), |C k| :=
      Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    linarith [le_abs_self (C k)]
  · rw [hz k _ (by linarith [not_lt.1 h])]; simp

/-- Existence of cut-offs with `(φ')² ≤ C φ`. -/
theorem exists_cut {a b : ℝ} (hab : a < b) : ∃ (φ : ℝ → ℝ) (C : ℝ), Cut φ a b ∧ 0 ≤ C ∧
    (∀ s, (deriv φ s) ^ 2 ≤ C * φ s) := by
  set ψ : ℝ → ℝ := fun s => Real.smoothTransition ((s - a) / (b - a))
  have hba : 0 < b - a := by linarith
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψ0 : ∀ s ≤ a, ψ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
  have hψ1 : ∀ s, b ≤ s → ψ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le ((one_le_div hba).2 (by linarith))
  have hn : ∀ s, 0 ≤ ψ s := fun s => Real.smoothTransition.nonneg _
  have hl : ∀ s, ψ s ≤ 1 := fun s => Real.smoothTransition.le_one _
  have hdc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc.continuousOn (s := Set.Icc a b)
  have hC' : ∀ s, |deriv ψ s| ≤ |C| := by
    intro s
    by_cases hs : s ∈ Set.Icc a b
    · exact (hC s hs).trans (le_abs_self C)
    · have : deriv ψ s = 0 := by
        rcases lt_or_ge s a with h | h
        · have : ψ =ᶠ[nhds s] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h] with t ht using hψ0 t (le_of_lt ht)
          rw [this.deriv_eq]; simp
        · have h2 : b < s := by
            by_contra h3; exact hs ⟨h, not_lt.1 h3⟩
          have : ψ =ᶠ[nhds s] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds h2] with t ht using hψ1 t (le_of_lt ht)
          rw [this.deriv_eq]; simp
      rw [this, abs_zero]; exact abs_nonneg _
  refine ⟨fun s => ψ s ^ 2, 4 * C ^ 2, ⟨hψ.pow 2, fun s => sq_nonneg _, fun s => ?_, fun s hs => ?_,
    fun s hs => ?_⟩, by positivity, fun s => ?_⟩
  · exact pow_le_one₀ (hn s) (hl s)
  · simp [hψ0 s hs]
  · simp [hψ1 s hs]
  · have hd : deriv (fun s => ψ s ^ 2) s = 2 * ψ s * deriv ψ s := by
      have h := (((hψ.differentiable (by simp)) s).hasDerivAt.pow 2).deriv
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
      exact h
    rw [hd]
    have h1 : (deriv ψ s) ^ 2 ≤ C ^ 2 := sq_le_sq.2 (hC' s)
    calc (2 * ψ s * deriv ψ s) ^ 2 = 4 * ψ s ^ 2 * (deriv ψ s) ^ 2 := by ring
      _ ≤ 4 * ψ s ^ 2 * C ^ 2 := by gcongr
      _ = _ := by ring

theorem Cut.deriv_zero {φ : ℝ → ℝ} {a b : ℝ} (hφ : Cut φ a b) {s : ℝ} (h : b < s) : deriv φ s = 0 := by
  have : φ =ᶠ[nhds s] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds h] with t ht using hφ.one t (le_of_lt ht)
  rw [this.deriv_eq]; simp

end Bost.An
