import Bost.An.Grass

/-!
# Integration over a segment in duration coordinates
The new coordinate is its length, so both endpoint maps are constant
in the old coordinates. We place the new differential first.
-/
noncomputable section
open MeasureTheory Filter Topology Function
namespace Bost.An.Ops
open Gr

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def cov (a f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) := d f v + a v * f v

theorem cov_sq {a f : (ℤ → ℝ) → Gr A} (ha : GCD 1 a)
    (ho : ∀ v, bar (a v) = -a v) (hc : ∀ v, Central (a v))
    (hf : GCD 2 f) (v : ℤ → ℝ) :
    cov a (cov a f) v = d a v * f v := by
  have hf' : GCD 1 f := hf.of_le (by norm_num)
  have hs : a v * a v = 0 := by
    have he : a v * a v = -(a v * a v) := by
      conv_lhs => rw [odd_mul (hc v) (ho v), ho, neg_mul]
    have hz : (2 : ℝ) • (a v * a v) = 0 := by
      rw [two_smul]; nth_rw 1 [he]; exact neg_add_cancel _
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  unfold cov
  rw [d_add (hf.d (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)) (ha.mul hf'),
    d_d hf, d_mul ha hf', ho, neg_mul, mul_add, ← mul_assoc, hs, zero_mul]
  abel

variable [CompleteSpace A]

omit [CompleteSpace A] in
private theorem update_cont {f : (ℤ → ℝ) → A} (hf : CD 0 f) (i : ℤ) (v : ℤ → ℝ) :
    Continuous fun t => f (update v i t) := by
  refine (hf.contDiff_comp (γ := fun t : ℝ => update v i t) {i} v ?_ ?_).continuous
  · intro x j hj; exact update_of_ne (by simpa using hj) _ _
  · intro j _
    by_cases h : j = i
    · subst j; simp only [update_self]; exact contDiff_id
    · simp only [update_of_ne h]; exact contDiff_const

omit [CompleteSpace A] in
theorem pd_integral {f : (ℤ → ℝ) → A} (hf : CD 1 f) (v : ℤ → ℝ)
    {i j : ℤ} (hij : i ≠ j) {a b : ℝ} (hab : a ≤ b) :
    HasDerivAt (fun x => ∫ t in a..b, f (update (update v i x) j t))
      (∫ t in a..b, pd i f (update v j t)) (v i) := by
  let F (x t : ℝ) := f (update (update v i x) j t)
  let G (x t : ℝ) := pd i f (update (update v i x) j t)
  have hd := hf.pd (m := 0) (by norm_num) i
  have hg : Continuous (Function.uncurry G) := by
    refine (hd.contDiff_comp (γ := fun z : ℝ × ℝ => update (update v i z.1) j z.2)
      {i,j} v ?_ ?_).continuous
    · intro x k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [update_of_ne hk.2, update_of_ne hk.1]
    · intro k _
      by_cases h : k = j
      · subst k; simp only [update_self]; exact contDiff_snd
      rw [show (fun x : ℝ × ℝ => update (update v i x.1) j x.2 k) = fun x => update v i x.1 k by
        funext; rw [update_of_ne h]]
      by_cases h' : k = i
      · subst k; simp only [update_self]; exact contDiff_fst
      simp only [update_of_ne h']; exact contDiff_const
  let s := Set.Icc (v i - 1) (v i + 1)
  have hs : s ∈ 𝓝 (v i) := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := a) (b := b)) :
    IsCompact (s ×ˢ Set.Icc a b)).exists_bound_of_continuousOn hg.continuousOn
  have hF (x : ℝ) : Continuous (F x) := update_cont (hf.of_le (by norm_num)) j _
  have hG (x : ℝ) : Continuous (G x) := update_cont hd j _
  have hp := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc a b)) (F := F) (F' := G) (bound := fun _ => M) hs
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    ((hF _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hG _).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro x hx
      exact hM (x,t) ⟨hx, Set.Ioc_subset_Icc_self ht⟩)
    (integrable_const M)
    (Eventually.of_forall fun t x _ => by
      unfold F G
      simp_rw [update_comm hij]
      exact hf.hasDerivAt_update le_rfl i (update v j t) x)).2
  simpa [F,G, intervalIntegral.integral_of_le hab] using hp


def fiber (j : ℤ) (a b : ℝ) (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) : Gr A :=
  ⟨fun I => (-1 : ℤ)^I.card • ∫ t in a..b, f (update v j t) (insert j I)⟩

omit [CompleteSpace A] in
private theorem fiber_pd {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (v : ℤ → ℝ)
    {i j : ℤ} (hij : i ≠ j) {a b : ℝ} (hab : a ≤ b) (I : Finset ℤ) :
    pd i (fun x => fiber j a b f x I) v =
      (-1 : ℤ)^I.card • ∫ t in a..b, pd i (fun x => f x (insert j I)) (update v j t) := by
  exact ((pd_integral (hf (insert j I)) v hij hab).const_smul ((-1 : ℤ)^I.card)).deriv

omit [CompleteSpace A] in
private theorem integral_zsmul (z : ℤ) (f : ℝ → A) (a b : ℝ) :
    (∫ t in a..b, z • f t) = z • ∫ t in a..b, f t := by
  simpa only [Int.cast_smul_eq_zsmul] using intervalIntegral.integral_smul
    (a := a) (b := b) (μ := volume) (z : ℝ) f

theorem fiber_stokes {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (v : ℤ → ℝ)
    {j : ℤ} {a b : ℝ} (hab : a ≤ b) {I : Finset ℤ} (hI : ∀ i ∈ I, i < j) :
    d (fiber j a b f) v I + fiber j a b (d f) v I =
      f (update v j b) I - f (update v j a) I := by
  have hj : j ∉ I := fun h => lt_irrefl _ (hI j h)
  have ht (i : ℤ) : IntervalIntegrable (fun t =>
      (-1 : ℤ) ^ ((insert j I).filter (· < i)).card •
      pd i (fun v => f v ((insert j I).erase i)) (update v j t)) volume a b :=
    ((update_cont ((hf ((insert j I).erase i)).pd (by norm_num) i) j v).const_smul
      ((-1 : ℤ) ^ ((insert j I).filter (· < i)).card)).intervalIntegrable _ _
  have hft : (∫ t in a..b, pd j (fun x => f x I) (update v j t)) =
      f (update v j b) I - f (update v j a) I :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf I).hasDerivAt_update le_rfl j v t)
      ((update_cont ((hf I).pd (by norm_num) j) j v).intervalIntegrable _ _)
  have hfilter : (insert j I).filter (· < j) = I := by
    rw [Finset.filter_insert, ite_eq_right (lt_irrefl _), Finset.filter_true_of_mem hI]
  rw [d_apply]
  conv_lhs => rhs; unfold fiber; simp only [d_apply]
  rw [intervalIntegral.integral_finsetSum (fun i _ => ht i), Finset.sum_insert hj,
    Finset.erase_insert hj, hfilter, integral_zsmul, hft, smul_add, smul_smul,
    ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul, add_left_comm, add_eq_left,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := hI i hi
  rw [fiber_pd hf v hi'.ne hab, Finset.filter_insert, ite_eq_right (not_lt.mpr hi'.le),
    Finset.erase_insert_of_ne hi'.ne', integral_zsmul, smul_comm ((-1 : ℤ)^I.card),
    ← smul_add, Finset.card_erase_of_mem hi]
  have hc : I.card - 1 + 1 = I.card := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, hi⟩)
  nth_rw 2 [← hc]
  rw [pow_succ, mul_neg_one, neg_smul, add_neg_cancel, smul_zero]

theorem fiber_form {f : (ℤ → ℝ) → Gr A} (hf : GCD 0 f) (v : ℤ → ℝ)
    {j : ℤ} (a b : ℝ) {I : Finset ℤ} (hI : ∀ i ∈ I, i < j) (c : (ℤ → ℝ) → ℤ → A)
    (hj : c v j = 0) (hc : ∀ t, c (update v j t) = c v) :
    (oneForm (c v) * fiber j a b f v) I +
      fiber j a b (fun x => oneForm (c x) * f x) v I = 0 := by
  have ht (i : ℤ) : IntervalIntegrable (fun t =>
      (-1 : ℤ) ^ ((insert j I).filter (· < i)).card •
      (c v i * f (update v j t) ((insert j I).erase i))) volume a b :=
    ((continuous_const (y := c v i) |>.mul (update_cont (hf ((insert j I).erase i)) j v)).const_smul
      ((-1 : ℤ) ^ ((insert j I).filter (· < i)).card)).intervalIntegrable _ _
  have hj' : j ∉ I := fun h => lt_irrefl _ (hI j h)
  simp only [fiber, oneForm_mul_apply, hc]
  rw [intervalIntegral.integral_finsetSum (fun i _ => ht i), Finset.sum_insert hj', hj]
  simp only [zero_mul,smul_zero,intervalIntegral.integral_zero,zero_add,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := hI i hi
  have ha : (∫ t in a..b, c v i * f (update v j t) (insert j (I.erase i))) =
      c v i * ∫ t in a..b, f (update v j t) (insert j (I.erase i)) :=
    (ContinuousLinearMap.mul ℝ A (c v i)).intervalIntegral_comp_comm
      ((update_cont (hf (insert j (I.erase i))) j v).intervalIntegrable _ _)
  rw [Finset.filter_insert, ite_eq_right (not_lt.mpr hi'.le), Finset.erase_insert_of_ne hi'.ne',
    integral_zsmul, ha, mul_smul_comm, smul_comm ((-1 : ℤ)^I.card),
    ← smul_add, Finset.card_erase_of_mem hi]
  have hc' : I.card - 1 + 1 = I.card := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, hi⟩)
  nth_rw 2 [← hc']
  rw [pow_succ, mul_neg_one, neg_smul, add_neg_cancel, smul_zero]

theorem cov_stokes {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (v : ℤ → ℝ)
    {j : ℤ} {a b : ℝ} (hab : a ≤ b) {I : Finset ℤ} (hI : ∀ i ∈ I, i < j)
    (c : (ℤ → ℝ) → ℤ → A) (hj : c v j = 0) (hc : ∀ t, c (update v j t) = c v) :
    cov (fun x => oneForm (c x)) (fiber j a b f) v I +
      fiber j a b (cov (fun x => oneForm (c x)) f) v I =
      f (update v j b) I - f (update v j a) I := by
  have hu : IntervalIntegrable (fun t => d f (update v j t) (insert j I)) volume a b :=
    (update_cont ((hf.d (m := 0) (by norm_num)) _) j v).intervalIntegrable _ _
  have hv : IntervalIntegrable (fun t => (oneForm (c (update v j t)) * f (update v j t)) (insert j I))
      volume a b := by
    simp_rw [hc]
    exact (update_cont (((GCD.const (oneForm (c v))).mul (hf.of_le (m := 0) (by norm_num))) _) j v).intervalIntegrable _ _
  have h₁ := fiber_stokes hf v hab hI
  have h₂ := fiber_form (hf.of_le (by norm_num)) v a b hI c hj hc
  simp only [cov, Gr.add_apply, fiber, intervalIntegral.integral_add hu hv, smul_add] at h₁ h₂ ⊢
  rw [add_add_add_comm, h₁, h₂, add_zero]

end Bost.An.Ops

namespace Bost.An.Ops
open Gr
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem fiber_sub {f g : (ℤ → ℝ) → Gr A} (hf : GCD 0 f) (hg : GCD 0 g)
    (j : ℤ) (a b : ℝ) (v : ℤ → ℝ) (I : Finset ℤ) :
    fiber j a b (fun x => f x - g x) v I = fiber j a b f v I - fiber j a b g v I := by
  simp only [fiber, Gr.sub_apply]
  rw [intervalIntegral.integral_sub ((update_cont (hf _) j v).intervalIntegrable _ _)
    ((update_cont (hg _) j v).intervalIntegrable _ _), smul_sub]

/-- The discrepancy between the two covariant differentials on a transported section. -/
theorem parallel {z : (ℤ → ℝ) → ℝ} {f : (ℤ → ℝ) → Gr A}
    (hz : CD 1 z) (hf : GCD 1 f) (x : ℤ → ℝ)
    (a b y : (ℤ → ℝ) → Gr A)
    (h : oneForm (fun i => algebraMap ℝ A (pd i z x)) = z x • (b x - a x - y x)) :
    z x • cov b f x - cov a (fun v => z v • f v) x = y x * (z x • f x) := by
  unfold cov
  rw [d_smul hz hf, h, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    sub_mul, sub_mul, smul_sub, smul_sub, smul_add]
  abel

end Bost.An.Ops
