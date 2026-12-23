module

public import Bost.KK.Proper.Ideal
public import Bost.KK.Proper.Slice
public import Bost.Analytic.C0DiscreteProduct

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

open Filter Orbit

namespace Slice

variable [ProperSMul G Y] (s : Slice G Y)
    {𝕜 : Type} [RCLike 𝕜] {R : SubMulAction G Y} (h : (R : Set Y) ⊆ s.saturation)

local notation "D" => (supported 𝕜 R)
local notation "E" => C₀(s.T, D)

def indexAt (y : s.saturation) : s.T := (mem_iUnion.mp y.prop).choose

omit [LocallyCompactSpace G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [ProperSMul G Y] in
theorem at_piece (y : s.saturation) : y.val ∈ s.piece (s.indexAt y) :=
  (mem_iUnion.mp y.prop).choose_spec

omit [LocallyCompactSpace G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem indexAt_continuous : Continuous s.indexAt := by
  apply continuous_iff_continuousAt.mpr
  intro y
  refine (continuousAt_const (y := s.indexAt y)).congr ?_
  filter_upwards [((s.piece_open _).preimage continuous_subtype_val).mem_nhds (s.at_piece y)]
    with z hz
  exact s.piece_unique hz (s.at_piece z)

omit [LocallyCompactSpace G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem frontier_out {i : s.T} {y : Y} (hy : y ∈ frontier (s.piece i)) :
    y ∉ s.saturation := by
  intro hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hy.1 (s.piece j) (s.piece_open j) hj
  obtain rfl := s.piece_unique hz hz'
  exact hy.2 ((s.piece_open _).interior_eq.symm ▸ hj)

include h in
omit [LocallyCompactSpace G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [ProperSMul G Y] in
theorem outside (a : D) (y : Y) (hy : y ∉ s.saturation) : a.val y = 0 :=
  a.prop y (fun h' => hy (h h'))

def pieceValue (h : (R : Set Y) ⊆ s.saturation) (a : D) (i : s.T) : D :=
  ⟨⟨⟨(s.piece i).indicator a.val, continuous_indicator
    (fun y hy => s.outside h a y (s.frontier_out hy)) a.val.continuous.continuousOn⟩,
    by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp a.val.zero_at_infty' ε hε] with y hy
      by_cases hi : y ∈ s.piece i
      · rw [indicator_of_mem hi]
        exact hy
      · simp [hi,hε]⟩, by
    intro y hy
    change (s.piece i).indicator a.val y = 0
    simp [indicator,show a.val y = 0 from a.prop y hy]⟩

omit [LocallyCompactSpace G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem pieceValue_apply (a : D) (i : s.T) (y : Y) :
    (s.pieceValue h a i).val y = if y ∈ s.piece i then a.val y else 0 := by
  change (s.piece i).indicator a.val y = _
  simp [indicator]

def separate (h : (R : Set Y) ⊆ s.saturation) (a : D) : E where
  toFun := s.pieceValue h a
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hc := isCompact_c0_superlevel a.val (half_pos hε)
    obtain ⟨F,hF⟩ := hc.elim_finite_subcover s.piece s.piece_open (by
      intro y hy
      exact h (show y ∈ R by
        by_contra hn
        have hz : a.val y = 0 := a.prop y hn
        exact (not_le.mpr (half_pos hε)) (by simpa [hz] using (show ε / 2 ≤ ‖a.val y‖ from hy))))
    filter_upwards [F.finite_toSet.isCompact.compl_mem_cocompact] with i hi
    change dist (s.pieceValue h a i).val 0 < ε
    rw [dist_zero_right]
    change ‖(s.pieceValue h a i).val.toBCF‖ < ε
    refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_).trans_lt
      (half_lt_self hε)
    change ‖(s.pieceValue h a i).val y‖ ≤ ε / 2
    rw [pieceValue_apply]
    split
    · rename_i hy
      by_contra! hb
      obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (hF hb.le)
      exact hi ((s.piece_unique hj' hy) ▸ hj)
    · rw [norm_zero]
      exact (half_pos hε).le

end Slice

end Bost.KK.Proper
