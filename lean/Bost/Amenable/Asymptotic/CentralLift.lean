module

public import Bost.Amenable.Asymptotic.ContinuousFunctions
public import Bost.Amenable.Asymptotic.ContinuousSection

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic OAI.Pureness

variable {G J M : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra J] [CStarAlgebra M]
  (αM : IsometricAction ℂ G M) [αM.PreservesStar] (ι : J →⋆ₙₐ[ℂ] M)

local notation "T" => Set.Ici (1 : ℝ)

def idealFns : Submodule ℂ (contFns αM) where
  carrier := {F | ∀ t, F.val t ∈ range ι}
  add_mem' {F H} hF hH t := by
    obtain ⟨a, ha⟩ := hF t
    obtain ⟨b, hb⟩ := hH t
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  zero_mem' _ := ⟨0, map_zero ι⟩
  smul_mem' c F hF t := by
    obtain ⟨a, ha⟩ := hF t
    exact ⟨c • a, by rw [map_smul, ha]; rfl⟩

theorem isClosed_idealFns (hrange : IsClosed (range ι)) :
    IsClosed (idealFns αM ι : Set (contFns αM)) := by
  have h : (idealFns αM ι : Set (contFns αM)) = ⋂ t, evalFns αM t ⁻¹' range ι := by
    ext F
    exact (mem_iInter (s := fun t => evalFns αM t ⁻¹' range ι)).symm
  rw [h]
  exact isClosed_iInter fun t => hrange.preimage (continuous_evalFns αM t)

theorem mul_mem_idealFns (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (H : contFns αM) {F : contFns αM} (hF : F ∈ idealFns αM ι) : H * F ∈ idealFns αM ι := fun t => by
  obtain ⟨k, hk⟩ := hF t
  obtain ⟨k', hk'⟩ := hideal (H.val t) k
  exact ⟨k', by rw [hk', hk]; rfl⟩

theorem idealFns_mul_mem (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    {F : contFns αM} (hF : F ∈ idealFns αM ι) (H : contFns αM) : F * H ∈ idealFns αM ι := fun t => by
  obtain ⟨k, hk⟩ := hF t
  obtain ⟨k', hk'⟩ := hideal (star (H.val t)) (star k)
  refine ⟨star k', ?_⟩
  rw [map_star, hk', map_star, star_mul, star_star, star_star, hk]
  rfl

theorem exists_small_lift_idealFns (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    {F : contFns αM} (hF : F ∈ idealFns αM ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ F' ∈ idealFns αM ι, (vanishing αM).quotientStarHom F' = (vanishing αM).quotientStarHom F ∧
      ‖F'‖ ≤ ‖(vanishing αM).quotientStarHom F‖ + ε := by
  have hqeq {F H : contFns αM} :
      (vanishing αM).quotientStarHom F = (vanishing αM).quotientStarHom H ↔
        F - H ∈ (vanishing αM).ideal := by
    rw [← (vanishing αM).quotientStarHom_eq_zero, map_sub, sub_eq_zero]
  obtain ⟨d, hd, hdn⟩ :=
    (vanishing αM).quotient_norm_lt_rep ((vanishing αM).quotientStarHom F) (half_pos hε)
  have hd' : (vanishing αM).quotientStarHom d = (vanishing αM).quotientStarHom F := hd
  have hv : Tendsto (fun t => (d - F).val t) atTop (𝓝 0) := (mem_vanishing αM _).mp (hqeq.mp hd')
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hv (ε / 2) (half_pos hε))
  let θ : T →ᵇ M := BoundedContinuousFunction.mkOfBound
    ⟨fun t => algebraMap ℂ M (max 0 (min 1 ((t : ℝ) - t₀)) : ℝ),
      (continuous_algebraMap ℂ M).comp (Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_const.min
          (continuous_subtype_val.sub continuous_const))))⟩
    (2 * ‖(1 : M)‖) fun t t' => by
      have h (t : T) : ‖algebraMap ℂ M (max 0 (min 1 ((t : ℝ) - t₀)) : ℝ)‖ ≤ ‖(1 : M)‖ := by
        rw [Algebra.algebraMap_eq_smul_one, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (le_max_left _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))
      refine (dist_le_norm_add_norm _ _).trans ?_
      rw [two_mul]
      exact add_le_add (h t) (h t')
  have hθg (g : G) : translateFun αM g θ = θ := BoundedContinuousFunction.ext fun t => by
    change αM g (algebraMap ℂ M _) = algebraMap ℂ M _
    rw [Algebra.algebraMap_eq_smul_one, αM.smul_toMonoidHom, map_one]
  let Θ : contFns αM := ⟨θ, (continuous_const (y := θ)).congr fun g => (hθg g).symm⟩
  have hΘ (t : T) : (Θ * F).val t = (max 0 (min 1 ((t : ℝ) - t₀)) : ℝ) • F.val t := by
    change algebraMap ℂ M _ * F.val t = _
    rw [← Algebra.smul_def, Complex.coe_smul]
  refine ⟨Θ * F, mul_mem_idealFns αM ι hideal Θ hF, hqeq.mpr ((mem_vanishing αM _).mpr ?_), ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (⟨max 1 ((t₀ : ℝ) + 1), le_max_left _ _⟩ : T)] with t ht
    have h1 : (1 : ℝ) ≤ (t : ℝ) - t₀ := by
      have : (t₀ : ℝ) + 1 ≤ t := (le_max_right _ _).trans ht
      linarith
    change 0 = (Θ * F).val t - F.val t
    rw [hΘ, min_eq_left h1, max_eq_right zero_le_one, one_smul, sub_self]
  · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
    change ‖(Θ * F).val t‖ ≤ ‖(vanishing αM).quotientStarHom F‖ + ε
    rw [hΘ, norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
    by_cases ht : t₀ ≤ t
    · refine (mul_le_of_le_one_left (norm_nonneg _)
        (max_le zero_le_one (min_le_left _ _))).trans ?_
      have h1 : ‖(d - F).val t‖ < ε / 2 := by
        have := ht₀ t ht
        rwa [dist_zero_right] at this
      have h2 : ‖d.val t‖ ≤ ‖d‖ := d.val.norm_coe_le_norm t
      have h3 : ‖F.val t‖ ≤ ‖d.val t‖ + ‖(d - F).val t‖ := by
        change ‖F.val t‖ ≤ ‖d.val t‖ + ‖d.val t - F.val t‖
        exact norm_le_norm_add_norm_sub _ _
      linarith
    · have h1 : min 1 ((t : ℝ) - t₀) ≤ 0 := by
        have : (t : ℝ) ≤ t₀ := le_of_not_ge ht
        exact (min_le_right _ _).trans (by linarith)
      rw [max_eq_left h1, zero_mul]
      positivity

def idealImage : Submodule ℂ (vanishing αM).Quotient :=
  (idealFns αM ι).map (vanishing αM).quotientStarHom.toAlgHom.toLinearMap

theorem isClosed_idealImage (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hrange : IsClosed (range ι)) :
    IsClosed (idealImage αM ι : Set (vanishing αM).Quotient) := by
  have hqc : Continuous (vanishing αM).quotientStarHom := (vanishing αM).quotientStarHom_continuous
  have hJc := isClosed_idealFns αM ι hrange
  have : CompleteSpace (idealFns αM ι) := hJc.completeSpace_coe
  refine isClosed_of_closure_subset fun y hy => ?_
  have h (n : ℕ) : ∃ F ∈ idealFns αM ι,
      ‖(vanishing αM).quotientStarHom F - y‖ < (1 / 2 : ℝ) ^ n := by
    obtain ⟨z, ⟨F, hF, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hy ((1 / 2 : ℝ) ^ n)
      (pow_pos (by norm_num) n)
    exact ⟨F, hF, by rwa [dist_comm, dist_eq_norm] at hz⟩
  choose F hF hFy using h
  have hd (n : ℕ) : ∃ d ∈ idealFns αM ι,
      (vanishing αM).quotientStarHom d = (vanishing αM).quotientStarHom (F (n + 1) - F n) ∧
        ‖d‖ ≤ 3 * (1 / 2 : ℝ) ^ n := by
    obtain ⟨d, hdJ, hdq, hdn⟩ := exists_small_lift_idealFns αM ι hideal
      ((idealFns αM ι).sub_mem (hF (n + 1)) (hF n))
      (pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) n)
    refine ⟨d, hdJ, hdq, hdn.trans ?_⟩
    have h1 : ‖(vanishing αM).quotientStarHom (F (n + 1) - F n)‖ ≤
        (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ n := by
      rw [map_sub]
      refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add (hFy (n + 1)).le ?_)
      rw [norm_sub_rev]
      exact (hFy n).le
    have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ
    linarith
  choose d hdJ hdq hdn using hd
  have hds : Summable d :=
    Summable.of_norm_bounded (summable_geometric_two.mul_left 3) hdn
  have htsum : (∑' n, d n) ∈ idealFns αM ι :=
    hJc.mem_of_tendsto hds.hasSum
      (Eventually.of_forall fun S => (idealFns αM ι).sum_mem fun n _ => hdJ n)
  refine ⟨F 0 + ∑' n, d n, (idealFns αM ι).add_mem (hF 0) htsum, ?_⟩
  change (vanishing αM).quotientStarHom (F 0 + ∑' n, d n) = y
  have h1 : Tendsto (fun n => (vanishing αM).quotientStarHom (F n)) atTop
      (𝓝 ((vanishing αM).quotientStarHom (F 0 + ∑' n, d n))) := by
    have h := ((hqc.tendsto _).comp hds.hasSum.tendsto_sum_nat).const_add
      ((vanishing αM).quotientStarHom (F 0))
    rw [← map_add] at h
    refine h.congr fun n => ?_
    change (vanishing αM).quotientStarHom (F 0) +
      (vanishing αM).quotientStarHom (∑ i ∈ Finset.range n, d i) =
        (vanishing αM).quotientStarHom (F n)
    rw [map_sum]
    simp only [hdq, map_sub]
    rw [Finset.sum_range_sub (fun i => (vanishing αM).quotientStarHom (F i)), add_sub_cancel]
  have h2 : Tendsto (fun n => (vanishing αM).quotientStarHom (F n)) atTop (𝓝 y) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hFy n).le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  exact tendsto_nhds_unique h1 h2

theorem exists_continuous_idealLift (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (hrange : IsClosed (range ι)) :
    ∃ σ : idealImage αM ι → contFns αM, Continuous σ ∧ (∀ y, σ y ∈ idealFns αM ι) ∧
      ∀ y, (vanishing αM).quotientStarHom (σ y) = y.val := by
  have : CompleteSpace (idealFns αM ι) := (isClosed_idealFns αM ι hrange).completeSpace_coe
  have : CompleteSpace (idealImage αM ι) :=
    (isClosed_idealImage αM ι hideal hrange).completeSpace_coe
  let Tq : idealFns αM ι →L[ℂ] idealImage αM ι :=
    ((((vanishing αM).quotientStarHom.toAlgHom.toLinearMap.comp
      (idealFns αM ι).subtype).mkContinuous 1 fun F => by
        rw [one_mul]
        exact (vanishing αM).quotientMap_norm_le F.val).codRestrict (idealImage αM ι)
          fun F => ⟨F.val, F.property, rfl⟩)
  have hTq : Function.Surjective (Tq.restrictScalars ℝ) := by
    rintro ⟨_, F, hF, rfl⟩
    exact ⟨⟨F, hF⟩, rfl⟩
  obtain ⟨σ, hσc, hσ⟩ := exists_continuous_rightInverse (Tq.restrictScalars ℝ) hTq
  exact ⟨fun y => (σ y).val, continuous_subtype_val.comp hσc, fun y => (σ y).property,
    fun y => congrArg Subtype.val (hσ y)⟩

end Bost.Asymptotic
