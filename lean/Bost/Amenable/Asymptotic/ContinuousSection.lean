module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open Filter Topology Set

namespace Bost.Asymptotic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_continuous_rightInverse (T : E →L[ℝ] F) (hT : Function.Surjective T) :
    ∃ σ : F → E, Continuous σ ∧ ∀ y, T (σ y) = y := by
  obtain ⟨C, hC, hpre⟩ := T.exists_preimage_norm_le hT
  have hstep (r : F → F) (hr : Continuous r) (δ η M : ℝ) (hη : 0 < η)
      (hM : ∀ y, ‖r y‖ ≤ δ) (hMC : C * δ < M) :
      ∃ s : C(F, E), ∀ y, ‖r y - T (s y)‖ < η ∧ ‖s y‖ < M := by
    have h := exists_continuous_forall_mem_convex_of_local_const
      (t := fun y => {x : E | ‖r y - T x‖ < η ∧ ‖x‖ < M}) (fun y => ?_) (fun y => ?_)
    · obtain ⟨s, hs⟩ := h
      exact ⟨s, hs⟩
    · have h1 : Convex ℝ {x : E | ‖r y - T x‖ < η} := by
        have he : {x : E | ‖r y - T x‖ < η} = T.toLinearMap ⁻¹' Metric.ball (r y) η := by
          ext x
          simp only [mem_ofPred_eq, mem_preimage, ContinuousLinearMap.coe_coe, Metric.mem_ball,
            dist_eq_norm']
        rw [he]
        exact (convex_ball _ _).linear_preimage _
      have h2 : Convex ℝ {x : E | ‖x‖ < M} := by
        have he : {x : E | ‖x‖ < M} = Metric.ball 0 M := by
          ext x
          simp only [mem_ofPred_eq, mem_ball_zero_iff]
        rw [he]
        exact convex_ball _ _
      exact h1.inter h2
    · obtain ⟨x, hx, hxn⟩ := hpre (r y)
      have hx' : ‖x‖ < M := (hxn.trans (mul_le_mul_of_nonneg_left (hM y) hC.le)).trans_lt hMC
      have hc : Continuous fun z => ‖r z - T x‖ := (hr.sub continuous_const).norm
      have h0 : ‖r y - T x‖ < η := by rwa [hx, sub_self, norm_zero]
      refine ⟨x, ?_⟩
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with z hz
      exact ⟨hz, hx'⟩
  have hinit : ∃ s : C(F, E), ∀ y, ‖y - T (s y)‖ < 1 := by
    have h := exists_continuous_forall_mem_convex_of_local_const
      (t := fun y => T.toLinearMap ⁻¹' Metric.ball y 1)
      (fun y => (convex_ball _ _).linear_preimage _) (fun y => ?_)
    · obtain ⟨s, hs⟩ := h
      refine ⟨s, fun y => ?_⟩
      have h' := hs y
      rwa [mem_preimage, Metric.mem_ball, dist_eq_norm'] at h'
    · obtain ⟨x, hx⟩ := hT y
      refine ⟨x, ?_⟩
      filter_upwards [Metric.ball_mem_nhds y one_pos] with z hz
      change T x ∈ Metric.ball z 1
      rw [hx]
      exact Metric.mem_ball_comm.mp hz
  obtain ⟨s₀, hs₀⟩ := hinit
  have hhalf (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hnext (n : ℕ) (σ : {σ : C(F, E) // ∀ y, ‖y - T (σ y)‖ < (1 / 2 : ℝ) ^ n}) :
      ∃ σ' : {σ' : C(F, E) // ∀ y, ‖y - T (σ' y)‖ < (1 / 2 : ℝ) ^ (n + 1)},
        ∀ y, ‖σ'.val y - σ.val y‖ ≤ (C + 1) * (1 / 2 : ℝ) ^ n := by
    obtain ⟨s, hs⟩ := hstep (fun y => y - T (σ.val y))
      (continuous_id.sub (T.continuous.comp σ.val.continuous)) ((1 / 2 : ℝ) ^ n)
      ((1 / 2 : ℝ) ^ (n + 1)) ((C + 1) * (1 / 2 : ℝ) ^ n) (hhalf _) (fun y => (σ.property y).le)
      (mul_lt_mul_of_pos_right (lt_add_one C) (hhalf n))
    refine ⟨⟨σ.val + s, fun y => ?_⟩, fun y => ?_⟩
    · rw [ContinuousMap.add_apply, map_add, ← sub_sub]
      exact (hs y).1
    · rw [ContinuousMap.add_apply, add_sub_cancel_left]
      exact (hs y).2.le
  choose next hnext' using hnext
  let σ : (n : ℕ) → {σ : C(F, E) // ∀ y, ‖y - T (σ y)‖ < (1 / 2 : ℝ) ^ n} :=
    fun n => Nat.rec ⟨s₀, fun y => by simpa only [pow_zero] using hs₀ y⟩ (fun n σ => next n σ) n
  let d : ℕ → F → E := fun n y => (σ (n + 1)).val y - (σ n).val y
  have hd (n : ℕ) (y : F) : ‖d n y‖ ≤ (C + 1) * (1 / 2 : ℝ) ^ n := hnext' n (σ n) y
  have hsum : Summable fun n => (C + 1) * (1 / 2 : ℝ) ^ n :=
    summable_geometric_two.mul_left _
  have hsd (y : F) : Summable fun n => d n y := Summable.of_norm_bounded hsum fun n => hd n y
  refine ⟨fun y => s₀ y + ∑' n, d n y,
    s₀.continuous.add (continuous_tsum (fun n => (σ (n + 1)).val.continuous.sub
      (σ n).val.continuous) hsum hd), fun y => ?_⟩
  have hlim : Tendsto (fun n => (σ n).val y) atTop (𝓝 (s₀ y + ∑' n, d n y)) := by
    have h := (hsd y).hasSum.tendsto_sum_nat.const_add (s₀ y)
    refine h.congr fun n => ?_
    rw [Finset.sum_range_sub (fun n => (σ n).val y) n]
    change s₀ y + ((σ n).val y - s₀ y) = _
    abel
  have h1 : Tendsto (fun n => y - T ((σ n).val y)) atTop (𝓝 (y - T (s₀ y + ∑' n, d n y))) :=
    tendsto_const_nhds.sub ((T.continuous.tendsto _).comp hlim)
  have h2 : Tendsto (fun n => y - T ((σ n).val y)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => ((σ n).property y).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact (sub_eq_zero.mp (tendsto_nhds_unique h1 h2)).symm

end Bost.Asymptotic
