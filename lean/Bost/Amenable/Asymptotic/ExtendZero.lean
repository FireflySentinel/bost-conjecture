module

public import Bost.Amenable.Asymptotic.C0Lift

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Asymptotic

section Extension

variable {X : Type*} [TopologicalSpace X] (e : X → ℝ) (he : IsOpenEmbedding e)

def extendZero (f : C₀(X, ℂ)) (z : ℂ) : ℂ := Function.extend e f 0 z.re

include he in
theorem extendZero_apply (f : C₀(X, ℂ)) (x : X) : extendZero e f (e x) = f x := by
  rw [extendZero, Complex.ofReal_re]
  exact he.injective.extend_apply _ _ _

omit [TopologicalSpace X] in
theorem extend_eq_zero (f : X → ℂ) {r : ℝ} (hr : r ∉ range e) : Function.extend e f 0 r = 0 :=
  Function.extend_apply' _ _ _ hr

include he in
theorem continuous_extendZero (f : C₀(X, ℂ)) : Continuous (extendZero e f) := by
  have h : Continuous (Function.extend e f 0) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    by_cases hr : r ∈ range e
    · obtain ⟨x, rfl⟩ := hr
      refine he.continuousAt_iff.mp ?_
      have h : Function.extend e f 0 ∘ e = f := funext fun y => he.injective.extend_apply _ _ y
      rw [h]
      exact f.continuous.continuousAt
    · rw [ContinuousAt, extend_eq_zero e f hr]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      have hK : IsCompact {x : X | ε ≤ ‖f x‖} := by
        have h : {x : X | ‖f x‖ < ε} ∈ cocompact X := by
          change ∀ᶠ x in cocompact X, ‖f x‖ < ε
          simpa only [dist_zero_right] using
            Metric.tendsto_nhds.mp (zero_at_infty f) ε hε
        obtain ⟨L, hL, hsub⟩ := mem_cocompact.mp h
        refine hL.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm) fun x hx => ?_
        by_contra hxL
        exact not_lt.mpr (show ε ≤ ‖f x‖ from hx) (hsub hxL)
      have hc := (hK.image he.continuous).isClosed
      have hrK : r ∈ (e '' {x : X | ε ≤ ‖f x‖})ᶜ := fun ⟨x, _, hx⟩ => hr ⟨x, hx⟩
      filter_upwards [hc.isOpen_compl.mem_nhds hrK] with y hy
      rw [dist_zero_right]
      by_cases hy' : y ∈ range e
      · obtain ⟨x, rfl⟩ := hy'
        rw [he.injective.extend_apply]
        exact not_le.mp fun h => hy ⟨x, h, rfl⟩
      · rwa [extend_eq_zero e f hy', norm_zero]
  exact h.comp Complex.continuous_re

theorem extendZero_cases {P : ℂ → ℂ → ℂ → Prop} (f₁ f₂ f₃ : C₀(X, ℂ))
    (h : ∀ x, P (f₁ x) (f₂ x) (f₃ x)) (h0 : P 0 0 0) (he : Function.Injective e) (z : ℂ) :
    P (extendZero e f₁ z) (extendZero e f₂ z) (extendZero e f₃ z) := by
  by_cases hz : z.re ∈ range e
  · obtain ⟨x, hx⟩ := hz
    simp only [extendZero, ← hx, he.extend_apply]
    exact h x
  · simp only [extendZero, extend_eq_zero e _ hz]
    exact h0

end Extension

section Eigen

variable {D : Type*} [CStarAlgebra D]

theorem cfc_mul_eq_zero_of_mul_eq (a x : D) [IsStarNormal a] (hx : a * x = x) (h : ℂ → ℂ)
    (hh : Continuous h) (h1 : h 1 = 0) : cfc h a * x = 0 := by
  have key (ε : ℝ) (hε : 0 < ε) : ‖cfc h a * x‖ ≤ ε * ‖x‖ := by
    obtain ⟨M, hM⟩ := (spectrum.isCompact (𝕜 := ℂ) a).exists_bound_of_continuousOn hh.continuousOn
    obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := 1)) ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt
      (show 0 < ε * δ ^ 2 / (max M 0 + 1) by positivity)
    let η : ℝ := 1 / (n + 1)
    have hη : 0 < η := by unfold η; positivity
    have hden (z : ℂ) : (0 : ℝ) < ‖z - 1‖ ^ 2 + η := by positivity
    let k : ℂ → ℂ := fun z => h z * star (z - 1) / ((‖z - 1‖ ^ 2 + η : ℝ) : ℂ)
    have hk : Continuous k := by
      refine (hh.mul (continuous_id.sub continuous_const).star).div
        (Complex.continuous_ofReal.comp
          (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)) fun z => ?_
      exact_mod_cast (hden z).ne'
    have hzero : cfc (fun z => k z * (z - 1)) a * x = 0 := by
      have h1a : cfc (fun z : ℂ => z - 1) a = a - 1 := by
        rw [cfc_sub (fun z : ℂ => z) (fun _ => (1 : ℂ)) a, cfc_id' ℂ a, cfc_const_one ℂ a]
      rw [cfc_mul k (fun z => z - 1) a hk.continuousOn, h1a, mul_assoc, sub_mul, one_mul, hx,
        sub_self, mul_zero]
    have hkc : ContinuousOn (fun z => k z * (z - 1)) (spectrum ℂ a) :=
      (hk.mul (continuous_id.sub continuous_const)).continuousOn
    have hdiff : cfc (fun z => h z - k z * (z - 1)) a * x = cfc h a * x := by
      rw [cfc_sub h (fun z => k z * (z - 1)) a hh.continuousOn hkc, sub_mul, hzero, sub_zero]
    rw [← hdiff]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    refine norm_cfc_le hε.le fun z hz => ?_
    have he : h z - k z * (z - 1) = h z * ((η : ℂ) / ((‖z - 1‖ ^ 2 + η : ℝ) : ℂ)) := by
      have hne : ((‖z - 1‖ ^ 2 + η : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hden z).ne'
      have hc : star (z - 1) * (z - 1) = ((‖z - 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      unfold k
      rw [div_mul_eq_mul_div, mul_assoc, hc]
      field_simp
      push_cast
      ring
    rw [he, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hη.le, Real.norm_of_nonneg (hden z).le]
    by_cases hz1 : dist z 1 < δ
    · have hhz : ‖h z‖ < ε := by
        have := hsmall hz1
        rwa [h1, dist_zero_right] at this
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hhz.le
      exact (div_le_one (hden z)).mpr (le_add_of_nonneg_left (sq_nonneg _))
    · have hzd : δ ≤ ‖z - 1‖ := by
        rw [← dist_eq_norm]
        exact not_lt.mp hz1
      have hMz : ‖h z‖ ≤ max M 0 + 1 :=
        (hM z hz).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
      have hq : η / (‖z - 1‖ ^ 2 + η) ≤ η / δ ^ 2 :=
        div_le_div_of_nonneg_left hη.le (by positivity)
          ((pow_le_pow_left₀ hδ.le hzd 2).trans (le_add_of_nonneg_right hη.le))
      refine (mul_le_mul hMz hq (div_nonneg hη.le (hden z).le) (by positivity)).trans ?_
      have h2 : η * (max M 0 + 1) ≤ ε * δ ^ 2 :=
        ((lt_div_iff₀ (by positivity)).mp hn).le
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      exact h2
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  refine (key (ε / (‖x‖ + 1)) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le

end Eigen

section Algebra

variable {X : Type*} [TopologicalSpace X] (e : X → ℝ) (he : IsOpenEmbedding e)

include he in
theorem extendZero_add (f f' : C₀(X, ℂ)) :
    extendZero e (f + f') = fun z => extendZero e f z + extendZero e f' z := funext fun z =>
  extendZero_cases e (P := fun a b c => c = a + b) f f' (f + f') (fun _ => rfl)
    (add_zero 0).symm he.injective z

include he in
theorem extendZero_mul (f f' : C₀(X, ℂ)) :
    extendZero e (f * f') = fun z => extendZero e f z * extendZero e f' z := funext fun z =>
  extendZero_cases e (P := fun a b c => c = a * b) f f' (f * f') (fun _ => rfl)
    (mul_zero 0).symm he.injective z

include he in
theorem extendZero_smul (c : ℂ) (f : C₀(X, ℂ)) :
    extendZero e (c • f) = fun z => c • extendZero e f z := funext fun z =>
  extendZero_cases e (P := fun a _ b => b = c • a) f f (c • f) (fun _ => rfl)
    (smul_zero c).symm he.injective z

include he in
theorem extendZero_star (f : C₀(X, ℂ)) :
    extendZero e (star f) = fun z => star (extendZero e f z) := funext fun z =>
  extendZero_cases e (P := fun a _ b => b = star a) f f (star f) (fun _ => rfl)
    (star_zero ℂ).symm he.injective z

include he in
theorem extendZero_zero : extendZero e (0 : C₀(X, ℂ)) = fun _ => 0 := funext fun z =>
  extendZero_cases e (P := fun a _ _ => a = 0) (0 : C₀(X, ℂ)) 0 0 (fun _ => rfl) rfl
    he.injective z

end Algebra


end Bost.Asymptotic
