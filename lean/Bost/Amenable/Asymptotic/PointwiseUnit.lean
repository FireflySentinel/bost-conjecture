module

public import Bost.Amenable.Asymptotic.PointwiseIdeal
public import Bost.Analytic.KasparovPathAction

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic

local notation "T" => Set.Ici (1 : ℝ)

variable {G J M : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra J]
  [CStarAlgebra M] {αJ : IsometricAction ℂ G J} {ι : J →⋆ₙₐ[ℂ] M} {S : Set M}

theorem tendsto_unit_mul_of_compact_family (v : QuasicentralUnit αJ ι S) (x : C(I, J)) :
    Tendsto (fun t => ContinuousMap.const I (v.unit t) * x - x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨F, hF, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_range x.continuous).totallyBounded (ε / 4) (by positivity)
  have h : ∀ᶠ t in atTop, ∀ y ∈ F, ‖v.unit t * y - y‖ ≤ ε / 4 := by
    refine hF.eventually_all.mpr fun y _ => ?_
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (show Tendsto (fun t => v.unit t * y) atTop
      (𝓝 y) from tendsto_sub_nhds_zero_iff.mp (v.approximate y))
    exact h1.eventually_le_const (by positivity)
  filter_upwards [h] with t ht
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (show 0 ≤ 3 * ε / 4 by positivity)).mpr
    fun ρ => ?_) (by linarith)
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hcover ⟨ρ, rfl⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  change ‖v.unit t * x ρ - x ρ‖ ≤ _
  have e : v.unit t * x ρ - x ρ =
      (v.unit t * y - y) + (v.unit t * (x ρ - y) - (x ρ - y)) := by
    rw [mul_sub]
    abel
  have h1 : ‖v.unit t * (x ρ - y)‖ ≤ ‖x ρ - y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (v.norm_le_one t))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (ht y hyF) ((norm_sub_le _ _).trans (add_le_add h1 le_rfl))).trans ?_
  linarith

variable [PartialOrder J] [StarOrderedRing J]

def pointwiseUnit (v : QuasicentralUnit αJ ι S) :
    QuasicentralUnit (sectionAction (J := I) αJ) (pointwiseHom ι) (∅ : Set C(I, M)) where
  unit t := ContinuousMap.const I (v.unit t)
  continuous_unit := ContinuousMap.continuous_const'.comp v.continuous_unit
  positive t := by
    obtain ⟨b, hb⟩ := v.positive t
    exact ⟨ContinuousMap.const I b, ContinuousMap.ext fun _ => hb⟩
  norm_le_one t := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => v.norm_le_one t
  approximate x := tendsto_unit_mul_of_compact_family v x
  central _ hx := hx.elim
  invariant K hK := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (v.invariant K hK) (ε / 2) (half_pos hε)]
      with t ht g hg
    rw [dist_zero_left]
    have h := ht g hg
    rw [dist_zero_left] at h
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun ρ => ?_)
      (half_lt_self hε)
    exact h.le

end Bost.Asymptotic
