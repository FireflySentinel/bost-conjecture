module

public import Bost.Amenable.Asymptotic.Interpolation
public import Definitions.Analytic.CrossedInvolution
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Tactic.DeriveCountable

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction

namespace Bost.Asymptotic

inductive StarExpr
  | gen (n : ℕ)
  | add (x y : StarExpr)
  | mul (x y : StarExpr)
  | adj (x : StarExpr)
  | smul (p q : ℚ) (x : StarExpr)
  deriving Countable

namespace StarExpr

variable {A : Type*} [NonUnitalCStarAlgebra A]

def scalar (p q : ℚ) : ℂ := ⟨p, q⟩

def eval (d : ℕ → A) : StarExpr → A
  | gen n => d n
  | add x y => eval d x + eval d y
  | mul x y => eval d x * eval d y
  | adj x => star (eval d x)
  | smul p q x => scalar p q • eval d x

theorem exists_scalar_near (c : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ p q : ℚ, ‖c - scalar p q‖ < ε := by
  obtain ⟨p, hp⟩ := exists_rat_near c.re (half_pos hε)
  obtain ⟨q, hq⟩ := exists_rat_near c.im (half_pos hε)
  refine ⟨p, q, (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  change |c.re - p| + |c.im - q| < ε
  linarith

end StarExpr

local notation "T" => Set.Ici (1 : ℝ)

def clampSum (θ : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range N, max 0 (min 1 (t - θ (k + 2)))

def timeChange (θ : ℕ → ℝ) (t : ℝ) : ℝ := clampSum θ ⌈t⌉₊ t

theorem timeChange_eq (θ : ℕ → ℝ) (hθ : ∀ k : ℕ, (k : ℝ) ≤ θ k) {t : ℝ} {N : ℕ} (hN : t ≤ N) :
    timeChange θ t = clampSum θ N t := by
  have h (M N : ℕ) (hM : t ≤ M) (hMN : M ≤ N) : clampSum θ M t = clampSum θ N t := by
    refine congrArg (1 + ·) (Finset.sum_subset (Finset.range_mono hMN) fun k _ hk => ?_)
    have hk' : (M : ℝ) ≤ k := by
      exact_mod_cast not_lt.mp (fun h => hk (Finset.mem_range.mpr h))
    have h2 : t ≤ θ (k + 2) := by
      have h3 := hθ (k + 2)
      push_cast at h3
      linarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  exact h _ _ (Nat.le_ceil t) (Nat.ceil_le.mpr hN)

theorem continuous_timeChange (θ : ℕ → ℝ) (hθ : ∀ k : ℕ, (k : ℝ) ≤ θ k) :
    Continuous (timeChange θ) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hc : Continuous (clampSum θ N) := by
    unfold clampSum
    fun_prop
  refine hc.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds hN] with s hs
  exact (timeChange_eq θ hθ (le_of_lt hs)).symm

theorem one_le_timeChange (θ : ℕ → ℝ) (t : ℝ) : 1 ≤ timeChange θ t :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)

theorem le_of_le_timeChange (θ : ℕ → ℝ) (hθ : ∀ k : ℕ, (k : ℝ) ≤ θ k)
    (hmono : ∀ k, θ k + 1 ≤ θ (k + 1)) {t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : (n : ℝ) ≤ timeChange θ t - 1) : θ (n + 1) ≤ t := by
  by_contra hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm : Monotone θ := monotone_nat_of_le_succ fun k => by linarith [hmono k]
  obtain ⟨N, hN⟩ := exists_nat_ge (max t (m + 1 : ℕ))
  have hN1 : t ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hN2 : m + 1 ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  rw [timeChange_eq θ hθ hN1] at h
  unfold clampSum at h
  rw [add_sub_cancel_left] at h
  have hz : ∑ k ∈ Finset.range (m + 1), max 0 (min 1 (t - θ (k + 2))) =
      ∑ k ∈ Finset.range N, max 0 (min 1 (t - θ (k + 2))) := by
    refine Finset.sum_subset (Finset.range_mono hN2) fun k _ hk => ?_
    have hk' : m + 1 ≤ k := not_lt.mp (fun h => hk (Finset.mem_range.mpr h))
    have h2 : θ (m + 1 + 1) ≤ θ (k + 2) := hm (by omega)
    exact max_eq_left ((min_le_right _ _).trans (by linarith [not_le.mp hlt]))
  rw [← hz, Finset.sum_range_succ] at h
  have h1 : ∑ k ∈ Finset.range m, max 0 (min 1 (t - θ (k + 2))) ≤ m := by
    refine (Finset.sum_le_sum fun k _ => max_le zero_le_one (min_le_left _ _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h2 : max 0 (min 1 (t - θ (m + 2))) = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith [not_le.mp hlt]))
  rw [h2, add_zero] at h
  push_cast at h
  linarith

theorem tendsto_timeChange (θ : ℕ → ℝ) (hθ : ∀ k : ℕ, (k : ℝ) ≤ θ k)
    (hmono : ∀ k, θ k + 1 ≤ θ (k + 1)) :
    Tendsto (timeChange θ) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := exists_nat_ge (θ (n + 2) + 1)
  filter_upwards [eventually_ge_atTop (max (θ (n + 2) + 1) (n : ℝ))] with t ht
  obtain ⟨M, hM⟩ := exists_nat_ge (max t n)
  have hMt : t ≤ (M : ℝ) := (le_max_left _ _).trans hM
  have hMn : n ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  rw [timeChange_eq θ hθ hMt]
  unfold clampSum
  have hm : Monotone θ := monotone_nat_of_le_succ fun k => by linarith [hmono k]
  have h1 : (n : ℝ) ≤ ∑ k ∈ Finset.range M, max 0 (min 1 (t - θ (k + 2))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMn)
      fun _ _ _ => le_max_left _ _)
    rw [Finset.sum_congr rfl fun k hk => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    have h2 : θ (k + 2) ≤ θ (n + 2) := hm (by have := Finset.mem_range.mp hk; omega)
    have h3 : 1 ≤ t - θ (k + 2) := by linarith [(le_max_left _ _).trans ht]
    rw [min_eq_left h3, max_eq_right zero_le_one]
  linarith

theorem exists_asymptotic_extension {G A C : Type*} [Group G] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra C] (α : IsometricAction ℂ G A) (γ : IsometricAction ℂ G C)
    (d : ℕ → A) (hd : DenseRange d) (F0 : StarExpr → T →ᵇ C)
    (hcontr : ∀ x y, ∀ ε > (0 : ℝ), ∀ᶠ t in atTop,
      ‖F0 x t - F0 y t‖ ≤ ‖x.eval d - y.eval d‖ + ε)
    (hmul : ∀ x y, Tendsto (fun t => F0 (x.mul y) t - F0 x t * F0 y t) atTop (𝓝 0))
    (hadd : ∀ x y, Tendsto (fun t => F0 (x.add y) t - F0 x t - F0 y t) atTop (𝓝 0))
    (hsmul : ∀ p q x, Tendsto (fun t => F0 (.smul p q x) t - StarExpr.scalar p q • F0 x t)
      atTop (𝓝 0))
    (hstar : ∀ x, Tendsto (fun t => F0 x.adj t - star (F0 x t)) atTop (𝓝 0))
    (hequiv : ∀ g x y, ∀ ε > (0 : ℝ), ∀ᶠ t in atTop,
      ‖γ g (F0 x t) - F0 y t‖ ≤ ‖α g (x.eval d) - y.eval d‖ + ε) :
    ∃ F : A → T →ᵇ C,
      (∀ a b, Tendsto (fun t => F (a * b) t - F a t * F b t) atTop (𝓝 0)) ∧
      (∀ a b, Tendsto (fun t => F (a + b) t - F a t - F b t) atTop (𝓝 0)) ∧
      (∀ (c : ℂ) a, Tendsto (fun t => F (c • a) t - c • F a t) atTop (𝓝 0)) ∧
      (∀ a, Tendsto (fun t => F (star a) t - star (F a t)) atTop (𝓝 0)) ∧
      (∀ g a, Tendsto (fun t => F (α g a) t - γ g (F a t)) atTop (𝓝 0)) ∧
      ∀ x, Tendsto (fun t => F (x.eval d) t - F0 x t) atTop (𝓝 0) := by
  have hnear (a : A) {ε : ℝ} (hε : 0 < ε) : ∃ x : StarExpr, ‖a - x.eval d‖ < ε := by
    obtain ⟨n, hn⟩ := hd.exists_dist_lt a hε
    exact ⟨.gen n, by rwa [dist_eq_norm] at hn⟩
  have hext (a : A) : ∃ Fa : T →ᵇ C, ∀ y : StarExpr, ∀ ε > (0 : ℝ), ∀ᶠ t in atTop,
      ‖Fa t - F0 y t‖ ≤ ‖a - y.eval d‖ + ε := by
    have hx (k : ℕ) := hnear a (show (0 : ℝ) < (1 / 2) ^ k by positivity)
    choose x hx using hx
    have hstep (k : ℕ) (s : ℝ) : ∃ s' : ℝ, s + 1 ≤ s' ∧ ∀ j ≤ k, ∀ t : T, s' ≤ (t : ℝ) →
        ‖F0 (x j) t - F0 (x k) t‖ ≤ ‖(x j).eval d - (x k).eval d‖ + (1 / 2) ^ k := by
      have h : ∀ᶠ t : T in atTop, ∀ j ∈ Finset.range (k + 1),
          ‖F0 (x j) t - F0 (x k) t‖ ≤ ‖(x j).eval d - (x k).eval d‖ + (1 / 2) ^ k :=
        (eventually_all_finset _).mpr fun j _ => hcontr _ _ _ (by positivity)
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp h
      refine ⟨max (s + 1) t₀, le_max_left _ _, fun j hj t ht => ?_⟩
      exact ht₀ t ((le_max_right (s + 1) (t₀ : ℝ)).trans ht) j
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    choose next hnext hgood using hstep
    let θ : ℕ → ℝ := fun n => Nat.rec (next 0 0) (fun k s => next (k + 1) s) n
    have hθmono (k : ℕ) : θ k + 1 ≤ θ (k + 1) := hnext (k + 1) (θ k)
    have hθ (k : ℕ) : (k : ℝ) ≤ θ k := by
      induction k with
      | zero =>
        have h := hnext 0 0
        change ((0 : ℕ) : ℝ) ≤ next 0 0
        rw [Nat.cast_zero]
        linarith
      | succ k ih =>
        push_cast
        linarith [hθmono k]
    have hθgood (k : ℕ) : ∀ j ≤ k, ∀ t : T, θ k ≤ (t : ℝ) →
        ‖F0 (x j) t - F0 (x k) t‖ ≤ ‖(x j).eval d - (x k).eval d‖ + (1 / 2) ^ k := by
      cases k with
      | zero => exact hgood 0 0
      | succ k => exact hgood (k + 1) (θ k)
    let h (t : T) : ℝ := timeChange θ t
    let v (t : T) : C := interpolate (fun k => F0 (x k) t) (h t)
    have hvc : Continuous v := by
      refine continuous_iff_continuousAt.mpr fun t₀ => ?_
      have hhc : Continuous h := (continuous_timeChange θ hθ).comp continuous_subtype_val
      obtain ⟨N, hN⟩ := exists_nat_gt (h t₀ - 1)
      have hc : Continuous fun t : T => F0 (x 0) t +
          ∑ k ∈ Finset.range N, max 0 (min 1 (h t - 1 - k)) •
            (F0 (x (k + 1)) t - F0 (x k) t) := by
        refine (F0 (x 0)).continuous.add (continuous_finsetSum _ fun k _ => ?_)
        exact (continuous_const.max (continuous_const.min
          ((hhc.sub continuous_const).sub continuous_const))).smul
          ((F0 (x (k + 1))).continuous.sub (F0 (x k)).continuous)
      refine hc.continuousAt.congr ?_
      filter_upwards [(hhc.sub continuous_const).continuousAt.eventually_lt
        continuousAt_const hN] with t ht
      exact (interpolate_eq_sum (fun k => F0 (x k) t) (one_le_timeChange θ t) ht).symm
    have hclose (j : ℕ) (t : T) (n : ℕ) (hn : j ≤ n) (ht : θ n ≤ (t : ℝ)) :
        ‖F0 (x n) t - F0 (x j) t‖ ≤ ‖a - (x j).eval d‖ + 2 * (1 / 2) ^ n := by
      have h1 := hθgood n j hn t ht
      rw [norm_sub_rev] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub ((x j).eval d) a ((x n).eval d)
      rw [norm_sub_rev ((x j).eval d) a] at h2
      have h3 := hx n
      linarith
    have hindex (t : T) (n : ℕ) (hn : n = ⌊h t - 1⌋₊) (h1 : 1 ≤ n) :
        θ n ≤ (t : ℝ) ∧ θ (n + 1) ≤ (t : ℝ) := by
      have h0 : 0 ≤ h t - 1 := by
        have := one_le_timeChange θ t
        change 0 ≤ timeChange θ t - 1
        linarith
      have h2 := le_of_le_timeChange θ hθ hθmono h1
        (show (n : ℝ) ≤ timeChange θ t - 1 by rw [hn]; exact Nat.floor_le h0)
      exact ⟨by linarith [hθmono n], h2⟩
    have hbdd : ∃ M : ℝ, ∀ t, ‖v t‖ ≤ M := by
      refine ⟨‖F0 (x 0)‖ + ‖F0 (x 1)‖ + ‖a - (x 0).eval d‖ + 2, fun t => ?_⟩
      have hb (m : ℕ) (hm : m ≤ 1 ∨ θ m ≤ (t : ℝ)) :
          F0 (x m) t ∈ Metric.closedBall (0 : C)
            (‖F0 (x 0)‖ + ‖F0 (x 1)‖ + ‖a - (x 0).eval d‖ + 2) := by
        rw [mem_closedBall_zero_iff]
        have h0 := (F0 (x 0)).norm_coe_le_norm t
        have h1 := (F0 (x 1)).norm_coe_le_norm t
        have h2 := norm_nonneg (F0 (x 0))
        have h3 := norm_nonneg (F0 (x 1))
        have h4 := norm_nonneg (a - (x 0).eval d)
        rcases hm with hm | hm
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> linarith
        · have h5 := hclose 0 t m (Nat.zero_le _) hm
          have h6 := norm_le_norm_add_norm_sub' (F0 (x m) t) (F0 (x 0) t)
          have h7 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
      have h := interpolate_mem (convex_closedBall (0 : C) _)
        (fun k => F0 (x k) t) (one_le_timeChange θ t)
        (hb ⌊h t - 1⌋₊ (by
          rcases Nat.eq_zero_or_pos ⌊h t - 1⌋₊ with h0 | h0
          · exact Or.inl (h0 ▸ Nat.zero_le _)
          · exact Or.inr (hindex t _ rfl h0).1))
        (hb (⌊h t - 1⌋₊ + 1) (by
          rcases Nat.eq_zero_or_pos ⌊h t - 1⌋₊ with h0 | h0
          · exact Or.inl (by
              change ⌊timeChange θ t - 1⌋₊ = 0 at h0
              change ⌊timeChange θ t - 1⌋₊ + 1 ≤ 1
              omega)
          · exact Or.inr (hindex t _ rfl h0).2))
      exact mem_closedBall_zero_iff.mp h
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup v hvc M hM, fun y ε hε => ?_⟩
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hpow (ε / 4) (by positivity)).exists
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hj
    have haj : ‖a - (x j).eval d‖ < ε / 4 := (hx j).trans hj
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hpow (ε / 8) (by positivity))
    have hlarge : ∀ᶠ t : T in atTop, ((max (max N j) 1 : ℕ) : ℝ) ≤ h t - 1 := by
      have h' : Tendsto h atTop atTop := by
        refine (tendsto_timeChange θ hθ hθmono).comp ?_
        refine tendsto_atTop.mpr fun b => ?_
        filter_upwards [eventually_ge_atTop (⟨max 1 b, le_max_left _ _⟩ : T)] with t ht
        exact (le_max_right _ _).trans ht
      filter_upwards [h'.eventually (eventually_ge_atTop (((max (max N j) 1 : ℕ) : ℝ) + 1))]
        with t ht
      linarith
    filter_upwards [hlarge, hcontr (x j) y (ε / 4) (by positivity)] with t ht hc
    have hn : max (max N j) 1 ≤ ⌊h t - 1⌋₊ := Nat.le_floor ht
    have hidx := hindex t _ rfl ((le_max_right _ _).trans hn)
    have hmem (m : ℕ) (hm : ⌊h t - 1⌋₊ ≤ m) (hθm : θ m ≤ (t : ℝ)) :
        F0 (x m) t ∈ Metric.closedBall (F0 (x j) t) (‖a - (x j).eval d‖ + ε / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hjm : j ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans (hn.trans hm))
      refine (hclose j t m hjm hθm).trans ?_
      have h1 := hN m ((le_max_left _ _).trans ((le_max_left _ _).trans (hn.trans hm)))
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at h1
      linarith
    have h1 := interpolate_mem (convex_closedBall (F0 (x j) t) (‖a - (x j).eval d‖ + ε / 4))
      (fun k => F0 (x k) t) (one_le_timeChange θ t) (hmem _ le_rfl hidx.1)
      (hmem _ (Nat.le_succ _) hidx.2)
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    change ‖v t - F0 y t‖ ≤ _
    have h2 := norm_sub_le_norm_sub_add_norm_sub (v t) (F0 (x j) t) (F0 y t)
    have h3 := norm_sub_le_norm_sub_add_norm_sub ((x j).eval d) a (y.eval d)
    rw [norm_sub_rev ((x j).eval d) a] at h3
    change ‖v t - F0 (x j) t‖ ≤ _ at h1
    linarith
  choose F hF using hext
  have hFx (x : StarExpr) : Tendsto (fun t => F (x.eval d) t - F0 x t) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hF (x.eval d) x (ε / 2) (half_pos hε)] with t ht
    rw [sub_self, norm_zero, zero_add] at ht
    rw [dist_zero_right]
    exact ht.trans_lt (half_lt_self hε)
  have hsmall (e : T → C) (h : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ‖e t‖ ≤ ε) :
      Tendsto e atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h (ε / 2) (half_pos hε)] with t ht
    rw [dist_zero_right]
    exact ht.trans_lt (half_lt_self hε)
  have htend (e : T → C) (he : Tendsto e atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ t in atTop, ‖e t‖ ≤ δ := by
    filter_upwards [Metric.tendsto_nhds.mp he δ hδ] with t ht
    rw [dist_zero_right] at ht
    exact ht.le
  refine ⟨F, fun a b => hsmall _ fun ε hε => ?_, fun a b => hsmall _ fun ε hε => ?_,
    fun c a => hsmall _ fun ε hε => ?_, fun a => hsmall _ fun ε hε => ?_,
    fun g a => hsmall _ fun ε hε => ?_, hFx⟩
  · let M := ‖F a‖ + ‖F b‖ + ‖a‖ + ‖b‖ + 1
    have hM : 0 < M := by positivity
    let δ := min (ε / (8 * M + 8)) 1
    have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) one_pos
    obtain ⟨y, hy⟩ := hnear a hδ
    obtain ⟨z, hz⟩ := hnear b hδ
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδM : δ * (8 * M + 8) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    have hab : ‖a * b - (y.mul z).eval d‖ ≤ δ * (M + 1) := by
      change ‖a * b - y.eval d * z.eval d‖ ≤ _
      have he : a * b - y.eval d * z.eval d =
          (a - y.eval d) * b + y.eval d * (b - z.eval d) := by
        rw [sub_mul, mul_sub]
        abel
      rw [he]
      have h1 := norm_le_norm_add_norm_sub a (y.eval d)
      have h2 := (norm_mul_le (a - y.eval d) b).trans
        (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))
      have h3 := (norm_mul_le (y.eval d) (b - z.eval d)).trans
        (mul_le_mul (show ‖y.eval d‖ ≤ ‖a‖ + 1 by linarith) hz.le (norm_nonneg _) (by positivity))
      have h4 := norm_add_le ((a - y.eval d) * b) (y.eval d * (b - z.eval d))
      have h5 : ‖a‖ + ‖b‖ + 1 ≤ M := by
        change _ ≤ ‖F a‖ + ‖F b‖ + ‖a‖ + ‖b‖ + 1
        linarith [norm_nonneg (F a), norm_nonneg (F b)]
      nlinarith [norm_nonneg a, norm_nonneg b]
    filter_upwards [hF (a * b) (y.mul z) δ hδ, hF a y δ hδ, hF b z δ hδ,
      htend _ (hmul y z) hδ] with t h1 h2 h3 h4
    have h2' : ‖F a t - F0 y t‖ ≤ 2 * δ := by linarith
    have h3' : ‖F b t - F0 z t‖ ≤ 2 * δ := by linarith
    have hFa : ‖F a t‖ ≤ M := ((F a).norm_coe_le_norm t).trans (by
      change _ ≤ ‖F a‖ + ‖F b‖ + ‖a‖ + ‖b‖ + 1
      linarith [norm_nonneg (F b), norm_nonneg a, norm_nonneg b])
    have hFb : ‖F b t‖ ≤ M := ((F b).norm_coe_le_norm t).trans (by
      change _ ≤ ‖F a‖ + ‖F b‖ + ‖a‖ + ‖b‖ + 1
      linarith [norm_nonneg (F a), norm_nonneg a, norm_nonneg b])
    have hF0z : ‖F0 z t‖ ≤ M + 2 := by
      have := norm_le_norm_add_norm_sub (F b t) (F0 z t)
      linarith
    have h5 : ‖F0 y t * F0 z t - F a t * F b t‖ ≤ 2 * δ * (M + 2) + M * (2 * δ) := by
      have he : F0 y t * F0 z t - F a t * F b t =
          (F0 y t - F a t) * F0 z t + F a t * (F0 z t - F b t) := by
        rw [sub_mul, mul_sub]
        abel
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
        ((norm_mul_le _ _).trans ?_))
      · rw [norm_sub_rev]
        exact mul_le_mul h2' hF0z (norm_nonneg _) (by positivity)
      · rw [norm_sub_rev]
        exact mul_le_mul hFa h3' (norm_nonneg _) hM.le
    have h6 := norm_sub_le_norm_sub_add_norm_sub (F (a * b) t) (F0 (y.mul z) t) (F a t * F b t)
    have h7 := norm_sub_le_norm_sub_add_norm_sub (F0 (y.mul z) t) (F0 y t * F0 z t)
      (F a t * F b t)
    nlinarith
  · let δ := ε / 8
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨y, hy⟩ := hnear a hδ
    obtain ⟨z, hz⟩ := hnear b hδ
    have hab : ‖a + b - (y.add z).eval d‖ ≤ 2 * δ := by
      change ‖a + b - (y.eval d + z.eval d)‖ ≤ _
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans (by linarith)
    filter_upwards [hF (a + b) (y.add z) δ hδ, hF a y δ hδ, hF b z δ hδ,
      htend _ (hadd y z) hδ] with t h1 h2 h3 h4
    have he : F (a + b) t - F a t - F b t =
        (F (a + b) t - F0 (y.add z) t) + (F0 (y.add z) t - F0 y t - F0 z t) -
          (F a t - F0 y t) - (F b t - F0 z t) := by abel
    rw [he]
    have h5 := norm_sub_le ((F (a + b) t - F0 (y.add z) t) + (F0 (y.add z) t - F0 y t - F0 z t) -
      (F a t - F0 y t)) (F b t - F0 z t)
    have h6 := norm_sub_le ((F (a + b) t - F0 (y.add z) t) + (F0 (y.add z) t - F0 y t - F0 z t))
      (F a t - F0 y t)
    have h7 := norm_add_le (F (a + b) t - F0 (y.add z) t) (F0 (y.add z) t - F0 y t - F0 z t)
    have hδε : δ = ε / 8 := rfl
    linarith
  · let M := ‖F a‖ + ‖a‖ + ‖c‖ + 1
    have hM : 0 < M := by positivity
    let δ := min (ε / (16 * M + 16)) 1
    have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) one_pos
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδM : δ * (16 * M + 16) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    obtain ⟨y, hy⟩ := hnear a hδ
    obtain ⟨p, q, hpq⟩ := StarExpr.exists_scalar_near c hδ
    have hpqM : ‖StarExpr.scalar p q‖ ≤ M := by
      have := norm_le_norm_add_norm_sub c (StarExpr.scalar p q)
      change _ ≤ ‖F a‖ + ‖a‖ + ‖c‖ + 1
      linarith [norm_nonneg (F a), norm_nonneg a]
    have hca : ‖c • a - (StarExpr.smul p q y).eval d‖ ≤ δ * (2 * M) := by
      change ‖c • a - StarExpr.scalar p q • y.eval d‖ ≤ _
      have he : c • a - StarExpr.scalar p q • y.eval d =
          (c - StarExpr.scalar p q) • a + StarExpr.scalar p q • (a - y.eval d) := by
        rw [sub_smul, smul_sub]
        abel
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have h1 := mul_le_mul_of_nonneg_right hpq.le (norm_nonneg a)
      have h2 := mul_le_mul hpqM hy.le (norm_nonneg _) hM.le
      have h3 : ‖a‖ ≤ M := by
        change _ ≤ ‖F a‖ + ‖a‖ + ‖c‖ + 1
        linarith [norm_nonneg (F a), norm_nonneg c]
      nlinarith
    filter_upwards [hF (c • a) (.smul p q y) δ hδ, hF a y δ hδ, htend _ (hsmul p q y) hδ]
      with t h1 h2 h4
    have h2' : ‖F a t - F0 y t‖ ≤ 2 * δ := by linarith
    have hFa : ‖F a t‖ ≤ M := ((F a).norm_coe_le_norm t).trans (by
      change _ ≤ ‖F a‖ + ‖a‖ + ‖c‖ + 1
      linarith [norm_nonneg c, norm_nonneg a])
    have h5 : ‖StarExpr.scalar p q • F0 y t - c • F a t‖ ≤ M * (2 * δ) + δ * M := by
      have he : StarExpr.scalar p q • F0 y t - c • F a t =
          StarExpr.scalar p q • (F0 y t - F a t) + (StarExpr.scalar p q - c) • F a t := by
        rw [smul_sub, sub_smul]
        abel
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_sub_rev (F0 y t), norm_sub_rev (StarExpr.scalar p q)]
      exact add_le_add (mul_le_mul hpqM h2' (norm_nonneg _) hM.le)
        (mul_le_mul hpq.le hFa (norm_nonneg _) hδ.le)
    have h6 := norm_sub_le_norm_sub_add_norm_sub (F (c • a) t) (F0 (.smul p q y) t) (c • F a t)
    have h7 := norm_sub_le_norm_sub_add_norm_sub (F0 (.smul p q y) t)
      (StarExpr.scalar p q • F0 y t) (c • F a t)
    nlinarith
  · let δ := ε / 8
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨y, hy⟩ := hnear a hδ
    have hab : ‖star a - y.adj.eval d‖ ≤ δ := by
      change ‖star a - star (y.eval d)‖ ≤ _
      rw [← star_sub, norm_star]
      exact hy.le
    filter_upwards [hF (star a) y.adj δ hδ, hF a y δ hδ, htend _ (hstar y) hδ] with t h1 h2 h4
    have h5 : ‖star (F0 y t) - star (F a t)‖ ≤ 2 * δ := by
      rw [← star_sub, norm_star, norm_sub_rev]
      linarith
    have h6 := norm_sub_le_norm_sub_add_norm_sub (F (star a) t) (F0 y.adj t) (star (F a t))
    have h7 := norm_sub_le_norm_sub_add_norm_sub (F0 y.adj t) (star (F0 y t)) (star (F a t))
    have hδε : δ = ε / 8 := rfl
    linarith
  · let δ := ε / 8
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨y, hy⟩ := hnear a hδ
    obtain ⟨z, hz⟩ := hnear (α g a) hδ
    have hgz : ‖α g (y.eval d) - z.eval d‖ ≤ 2 * δ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (α g (y.eval d)) (α g a) (z.eval d)
      rw [← map_sub, α.norm_toMonoidHom, norm_sub_rev (y.eval d)] at h1
      linarith
    filter_upwards [hF (α g a) z δ hδ, hF a y δ hδ, hequiv g y z δ hδ] with t h1 h2 h3
    have h5 : ‖γ g (F0 y t) - γ g (F a t)‖ ≤ 2 * δ := by
      rw [← map_sub, γ.norm_toMonoidHom, norm_sub_rev]
      linarith
    have h6 := norm_sub_le_norm_sub_add_norm_sub (F (α g a) t) (F0 z t) (γ g (F a t))
    have h7 := norm_sub_le_norm_sub_add_norm_sub (F0 z t) (γ g (F0 y t)) (γ g (F a t))
    rw [norm_sub_rev (F0 z t) (γ g (F0 y t))] at h7
    have hδε : δ = ε / 8 := rfl
    linarith

end Bost.Asymptotic
