module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

noncomputable section
open Set Function
open scoped Topology

namespace Bost.Analytic

variable {X V W Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommMonoid Z]

theorem denseRange_of_elementarySections (p : Z →+ C(X, V)) (u : W → V) (hu : DenseRange u)
    (hSection : ∀ (f : C(X, ℝ)) (w : W), ∃ z : Z, ∀ t, p z t = f t • u w) :
    DenseRange p := by
  classical
  intro F
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hε₀ : 0 < ε/4 := by positivity
  have hNear (t : X) : ∃ w, dist (F t) (u w) < ε/4 := by
    obtain ⟨_,⟨w,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp (hu (F t)) (ε/4) hε₀
    exact ⟨w,hw⟩
  choose w₀ hw₁ using hNear
  let U (t : X) : Set X := F ⁻¹' Metric.ball (F t) (ε/4)
  have hU (t : X) : IsOpen (U t) := Metric.isOpen_ball.preimage F.continuous
  have hcover : (Set.univ : Set X) ⊆ ⋃ t, U t := by
    intro t _
    exact Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self hε₀⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcover
  let s := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  have hsum (t : X) : ∑ i ∈ s, ρ i t = 1 := by
    apply ρ.sum_finsupport' (Set.mem_univ t)
    intro i hi
    exact ρ.locallyFinite.finite_nonempty_of_compact.mem_toFinset.mpr ⟨t, (ρ.mem_finsupport t).mp hi⟩
  choose a ha using fun i => hSection (ρ i) (w₀ i)
  let A : Z := ∑ i ∈ s, a i
  refine ⟨p A, ⟨A,rfl⟩, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le (F - p A) (by positivity : 0 ≤ ε/2)).mpr ?_) (by linarith)
  intro t
  have he : (F-p A) t = ∑ i ∈ s, ρ i t • (F t - u (w₀ i)) := by
    change F t - p A t = _
    simp only [A, map_sum, ContinuousMap.sum_apply, ha, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hsum, one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, (ρ i t) * (ε/2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg i t)]
      by_cases hzero : ρ i t = 0
      · simp [hzero]
      have ht : t ∈ U i := hρ i (subset_tsupport _ (mem_support.mpr hzero))
      have ht' : dist (F t) (F i) < ε/4 := ht
      have hd := dist_triangle (F t) (F i) (u (w₀ i))
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (by linarith [hw₁ i]) (ρ.nonneg i t)
    _ = ε/2 := by rw [← Finset.sum_mul, hsum, one_mul]

end Bost.Analytic
