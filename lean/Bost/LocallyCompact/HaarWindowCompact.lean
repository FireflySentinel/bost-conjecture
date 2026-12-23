module

public import Bost.LocallyCompact.HaarWindowVariation

@[expose] public section

noncomputable section
open Set
open scoped Topology

namespace Bost.LocallyCompact.Timeline

variable {X : Type} [MetricSpace X] [DecidableEq X]

def windowEnvelope (o : X) (N : ℕ) (R : ℝ) : Set (WindowCoordinates X) :=
  Metric.closedBall o R ×ˢ Icc (0:ℕ) N ×ˢ univ.pi fun i : ℕ =>
    if i < N then Icc (-1:ℝ) 0 ×ˢ Metric.closedBall o R else {(0,o)}

omit [DecidableEq X] in
theorem isCompact_windowEnvelope (o : X) (N : ℕ) {R : ℝ}
    (hR : (Metric.closedBall o R).Finite) : IsCompact (windowEnvelope o N R) := by
  refine hR.isCompact.prod ((Set.finite_Icc 0 N).isCompact.prod (isCompact_univ_pi fun i => ?_))
  split_ifs
  · exact isCompact_Icc.prod hR.isCompact
  · exact isCompact_singleton

omit [DecidableEq X] in
theorem windowCoordinates_mem_windowEnvelope (o : X) (p : Timeline X) {N : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hN : p.cuts.length ≤ N) (hv : windowVariation o p ≤ R)
    (ht : ∀ r ∈ p.cuts, r.1 ∈ Icc (-1:ℝ) 0) :
    windowCoordinates o p ∈ windowEnvelope o N R := by
  refine ⟨label_mem_closedBall_of_windowVariation_le o p hv p.initial (.inl rfl),⟨Nat.zero_le _,hN⟩,?_⟩
  intro i _
  change (windowCoordinates o p).2.2 i ∈
    (if i < N then Icc (-1:ℝ) 0 ×ˢ Metric.closedBall o R else {(0,o)})
  by_cases hi : i < p.cuts.length
  · rw [ite_eq_left (hi.trans_le hN)]
    have hm : p.cuts[i] ∈ p.cuts := List.getElem_mem _
    have hc : (p.cuts[i]).2 ∈ Metric.closedBall o R :=
      label_mem_closedBall_of_windowVariation_le o p hv _ (.inr (List.mem_map.mpr ⟨p.cuts[i],hm,rfl⟩))
    simpa only [windowCoordinates,List.getElem?_eq_getElem hi,Option.getD_some] using
      (show p.cuts[i] ∈ Icc (-1:ℝ) 0 ×ˢ Metric.closedBall o R from ⟨ht _ hm,hc⟩)
  have hn : p.cuts[i]? = none := List.getElem?_eq_none (le_of_not_gt hi)
  simp only [windowCoordinates,hn,Option.getD_none]
  by_cases h : i < N
  · rw [ite_eq_left h]
    exact ⟨by norm_num,Metric.mem_closedBall_self hR⟩
  · simp [h]

theorem finite_windowMarks (N : ℕ) : {J : Finset ℕ | ∀ i ∈ J, i < N}.Finite := by
  have he : {J : Finset ℕ | ∀ i ∈ J, i < N} = ↑(Finset.range N).powerset := by
    ext J
    simp only [mem_ofPred_eq,Finset.mem_coe,Finset.mem_powerset,Finset.subset_iff,Finset.mem_range]
  rw [he]
  exact Finset.finite_toSet _

end Bost.LocallyCompact.Timeline
