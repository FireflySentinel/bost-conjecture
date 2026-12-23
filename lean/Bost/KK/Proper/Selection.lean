module

public import Bost.KK.Proper.Partition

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

def columns (h : (R : Set Y) ⊆ s.saturation) (x : E) :
    C₀(s.T, C₀(s.saturation,𝕜)) where
  toFun i := restrictSupportedC0 (x i).val (s.outside h (x i))
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp x.zero_at_infty' ε hε] with i hi
    change dist (x i).val 0 < ε at hi
    rw [dist_zero_right] at hi ⊢
    refine lt_of_le_of_lt ?_ hi
    change ‖(restrictSupportedC0 (x i).val (s.outside h (x i))).toBCF‖ ≤ ‖x i‖
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y =>
      (x i).val.toBCF.norm_coe_le_norm y.val

def diagonal (f : C₀(s.T × s.saturation,𝕜)) : C₀(s.saturation,𝕜) where
  toFun y := f (s.indexAt y,y)
  continuous_toFun := f.continuous.comp (s.indexAt_continuous.prodMk continuous_id)
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [((isCompact_c0_superlevel f hε).image continuous_snd).compl_mem_cocompact]
      with y hy
    rw [dist_zero_right]
    exact lt_of_not_ge fun hn => hy ⟨(s.indexAt y,y),hn,rfl⟩

def select (h : (R : Set Y) ⊆ s.saturation) (x : E) : D :=
  ⟨extendZeroC0 s.isOpen_saturation (s.diagonal (uncurryC0Discrete (s.columns h x))), by
    intro y hy
    by_cases hm : y ∈ s.saturation
    · rw [extendZeroC0_apply_of_mem _ _ y hm]
      exact (x (s.indexAt ⟨y,hm⟩)).prop y hy
    · exact extendZeroC0_apply_of_notMem _ _ _ hm⟩

omit [LocallyCompactSpace G] [ContinuousSMul G Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem select_at (x : E) (y : Y) (i : s.T) (hi : y ∈ s.piece i) :
    (s.select h x).val y = (x i).val y := by
  have hy : y ∈ s.saturation := mem_iUnion.mpr ⟨i,hi⟩
  have e := s.piece_unique (s.at_piece ⟨y,hy⟩) hi
  subst i
  exact extendZeroC0_apply_of_mem s.isOpen_saturation
    (s.diagonal (uncurryC0Discrete (s.columns h x))) y hy

omit [LocallyCompactSpace G] [ContinuousSMul G Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem select_separate (a : D) : s.select h (s.separate h a) = a := by
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro y
  by_cases hy : y ∈ s.saturation
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    rw [s.select_at h _ y i hi]
    exact (s.pieceValue_apply h a i y).trans (ite_eq_left hi)
  · rw [s.outside h _ y hy,s.outside h a y hy]

end Slice

end Bost.KK.Proper
