module

public import Bost.KK.Proper.Ideal
public import Bost.MeyerNest.Loop
public import Bost.Analytic.C0OpenClosed

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

open unitInterval Filter MeyerNest.Loop

variable {𝕜 : Type} [RCLike 𝕜]

def sample (a : C(I,C₀(Y,𝕜))) (φ : C(Y,I)) : C₀(Y,𝕜) where
  toFun y := a (φ y) y
  continuous_toFun :=
    (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp
      (a.continuous.comp φ.continuous)).eval continuous_id
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let W := fun t => {r | dist (a r) (a t) < ε / 2}
    have ho : ∀ t, IsOpen (W t) := fun _ => Metric.isOpen_ball.preimage a.continuous
    have hcov : (Set.univ : Set I) ⊆ ⋃ t, W t :=
      fun t _ => mem_iUnion.mpr ⟨t, by simp [W,half_pos hε]⟩
    obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover W ho hcov
    have hK : IsCompact (⋃ t ∈ F, {y | ε / 2 ≤ ‖a t y‖}) :=
      F.finite_toSet.isCompact_biUnion fun t _ => isCompact_c0_superlevel (a t) (half_pos hε)
    filter_upwards [hK.compl_mem_cocompact] with y hy
    obtain ⟨t,ht,h'⟩ := mem_iUnion₂.mp (hF (mem_univ (φ y)))
    have hj : dist (a (φ y) y) (a t y) < ε/2 :=
      (BoundedContinuousFunction.dist_coe_le_dist (f := (a (φ y)).toBCF)
        (g := (a t).toBCF) y).trans_lt h'
    have ht' : dist (a t y) 0 < ε / 2 := by
      rw [dist_zero_right]
      exact lt_of_not_ge fun hn => hy (mem_iUnion₂.mpr ⟨t,ht,hn⟩)
    exact lt_of_le_of_lt (dist_triangle _ (a t y) _) (by linarith)

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem continuous_sample (a : C(I,C₀(Y,𝕜))) (φ : C(Y,I)) :
    Continuous (fun q : C(I,I) => sample a (q.comp φ)) := by
  apply Metric.continuous_iff.mpr
  intro q ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous a.continuous) _ (half_pos hε)
  refine ⟨δ,hδ,fun r hr => ?_⟩
  change dist (sample a (r.comp φ)).toBCF (sample a (q.comp φ)).toBCF < ε
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun y => ?_)
    (half_lt_self hε)
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := (a (r (φ y))).toBCF)
    (g := (a (q (φ y))).toBCF) y).trans
    (hd ((ContinuousMap.dist_apply_le_dist (φ y)).trans_lt hr)).le

end Bost.KK.Proper
