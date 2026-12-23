module

public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

open Set Filter Topology
open scoped unitInterval

namespace Bost.Asymptotic

theorem exists_continuous_lift {D Q X : Type*} [CStarAlgebra D] [CStarAlgebra Q]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] (q : D →⋆ₐ[ℂ] Q)
    (hq : Function.Surjective q) (f : C(X, Q)) : ∃ g : C(X, D), ∀ x, q (g x) = f x := by
  have hqc : Continuous q := AddMonoidHomClass.continuous_of_bound q 1 fun a => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le q a
  let Φ : C(X, D) →⋆ₐ[ℂ] C(X, Q) := ContinuousMap.compStarAlgHom X q hqc
  have hclosed : IsClosed (range Φ) :=
    OAI.WeakPureInfiniteness.nonUnitalStarHom_isClosed_range (NonUnitalStarAlgHom.ofClass Φ)
  have hdense : f ∈ closure (range Φ) := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have h : ∃ g : C(X, D), ∀ x, g x ∈ {d : D | ‖q d - f x‖ < ε / 2} := by
      refine exists_continuous_forall_mem_convex_of_local_const (fun x => ?_) fun x => ?_
      · intro a ha b hb s t hs ht hst
        have hs' : q (s • a + t • b) = s • q a + t • q b := by
          rw [← Complex.coe_smul s a, ← Complex.coe_smul t b, map_add, map_smul, map_smul,
            Complex.coe_smul, Complex.coe_smul]
        have hb' := (convex_ball (f x) (ε / 2)) (x := q a) (mem_ball_iff_norm.mpr ha)
          (y := q b) (mem_ball_iff_norm.mpr hb) hs ht hst
        change ‖q (s • a + t • b) - f x‖ < ε / 2
        rw [hs']
        exact mem_ball_iff_norm.mp hb'
      · obtain ⟨d, hd⟩ := hq (f x)
        refine ⟨d, ?_⟩
        have h := Metric.tendsto_nhds.mp (f.continuous.tendsto x) (ε / 2) (half_pos hε)
        refine h.mono fun y hy => ?_
        change ‖q d - f y‖ < ε / 2
        rw [hd, ← dist_eq_norm, dist_comm]
        exact hy
    obtain ⟨g, hg⟩ := h
    refine ⟨Φ g, mem_range_self g, ?_⟩
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun x => ?_)
      (half_lt_self hε)
    change dist (f x) (q (g x)) ≤ ε / 2
    rw [dist_comm, dist_eq_norm]
    exact (hg x).le
  rw [hclosed.closure_eq] at hdense
  obtain ⟨g, hg⟩ := hdense
  exact ⟨g, fun x => DFunLike.congr_fun hg x⟩

end Bost.Asymptotic
