module

public import Bost.Amenable.HigsonKasparovAdaptiveExhaustion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

def projectionResolventWeight (j : ℕ) : ℝ :=
  (1/(j+1:ℝ))-(1/(j+2:ℝ))

theorem projectionResolventWeight_pos (j : ℕ) : 0 < projectionResolventWeight j := by
  apply sub_pos.mpr
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem sum_projectionResolventWeight (N : ℕ) :
    ∑ j ∈ Finset.range N, projectionResolventWeight j = 1-1/(N+1:ℝ) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,projectionResolventWeight,Nat.cast_succ]
    ring

theorem summable_projectionResolventWeight : Summable projectionResolventWeight :=
  summable_of_sum_range_le (fun j => (projectionResolventWeight_pos j).le)
    (fun N => by rw [sum_projectionResolventWeight]; exact sub_le_self _ (by positivity))

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem finiteProjection_compact (m : ℕ) : IsCompactOperator (finiteProjection H m) := by
  let P := denseFiniteSpan H m
  let _ : ProperSpace P := FiniteDimensional.proper ℝ P
  change IsCompactOperator (P.subtypeL.comp P.orthogonalProjectionOnto)
  exact (isCompactOperator_of_locallyCompactSpace_dom P.orthogonalProjectionOnto).clm_comp P.subtypeL

theorem finiteProjection_star (m : ℕ) : IsSelfAdjoint (finiteProjection H m) :=
  isSelfAdjoint_starProjection (denseFiniteSpan H m)

omit [CompleteSpace H] in
theorem finiteProjection_norm_le (m : ℕ) : ‖finiteProjection H m‖ ≤ 1 :=
  (denseFiniteSpan H m).starProjection_norm_le

omit [CompleteSpace H] in
theorem inner_finiteProjection (m : ℕ) (x : H) :
    ⟪x,finiteProjection H m x⟫_ℝ = ‖finiteProjection H m x‖^2 := by
  rw [real_inner_comm]
  exact (denseFiniteSpan H m).re_inner_starProjection_eq_normSq x

variable (n : ℕ → ℕ)

def projectionResolventTerm (j : ℕ) : H →L[ℝ] H :=
  projectionResolventWeight j • finiteProjection H (n (j+1))

theorem summable_projectionResolventTerm :
    Summable fun j => projectionResolventTerm H n j := by
  apply Summable.of_norm_bounded summable_projectionResolventWeight
  intro j
  rw [projectionResolventTerm,norm_smul,Real.norm_eq_abs,abs_of_pos (projectionResolventWeight_pos j)]
  exact (mul_le_mul_of_nonneg_left (finiteProjection_norm_le H _) (projectionResolventWeight_pos j).le).trans_eq (mul_one _)

def adaptedResolvent : H →L[ℝ] H := ∑' j, projectionResolventTerm H n j

theorem adaptedResolvent_compact : IsCompactOperator (adaptedResolvent H n) := by
  apply isClosed_setOfPred_isCompactOperator.mem_of_tendsto (summable_projectionResolventTerm H n).hasSum
  apply Eventually.of_forall
  intro s
  change (∑ j ∈ s, projectionResolventTerm H n j) ∈ compactOperator (RingHom.id ℝ) H H
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (finiteProjection_compact H _)

theorem adaptedResolvent_apply (x : H) :
    adaptedResolvent H n x = ∑' j, projectionResolventTerm H n j x := by
  exact ((ContinuousLinearMap.apply ℝ H x).map_tsum (summable_projectionResolventTerm H n))

theorem inner_adaptedResolvent (x : H) :
    ⟪x,adaptedResolvent H n x⟫_ℝ =
      ∑' j, projectionResolventWeight j * ‖finiteProjection H (n (j+1)) x‖^2 := by
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H x)
  change L (∑' j, projectionResolventTerm H n j) = _
  rw [L.map_tsum (summable_projectionResolventTerm H n)]
  apply tsum_congr
  intro j
  change ⟪x,projectionResolventWeight j • finiteProjection H (n (j+1)) x⟫_ℝ = _
  rw [inner_smul_right,inner_finiteProjection]

theorem summable_inner_adaptedResolvent (x : H) :
    Summable fun j => projectionResolventWeight j * ‖finiteProjection H (n (j+1)) x‖^2 := by
  have hs := ((innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H x)).summable
    (summable_projectionResolventTerm H n)
  refine hs.congr fun j => ?_
  change ⟪x,projectionResolventWeight j • finiteProjection H (n (j+1)) x⟫_ℝ = _
  rw [inner_smul_right,inner_finiteProjection]

theorem adaptedResolvent_injective (hn : Tendsto n atTop atTop) : Function.Injective (adaptedResolvent H n) := by
  apply (injective_iff_map_eq_zero (f:=adaptedResolvent H n)).mpr
  intro x hx
  have hsum : (∑' j, projectionResolventWeight j * ‖finiteProjection H (n (j+1)) x‖^2) = 0 := by
    rw [← inner_adaptedResolvent H n x,hx,inner_zero_right]
  have hp (j : ℕ) : finiteProjection H (n (j+1)) x = 0 := by
    have h := (summable_inner_adaptedResolvent H n x).le_tsum j
      (fun i _ => mul_nonneg (projectionResolventWeight_pos i).le (sq_nonneg _))
    rw [hsum] at h
    by_contra hne
    exact (not_lt_of_ge h) (mul_pos (projectionResolventWeight_pos j) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
  have ht : Tendsto (fun j : ℕ => ‖finiteTail H (n (j+1)) x‖) atTop (𝓝 0) :=
    (tendsto_finiteTail_norm H x).comp (hn.comp (tendsto_add_atTop_nat 1))
  have he (j : ℕ) : finiteTail H (n (j+1)) x = x := by rw [finiteTail_apply,hp,sub_zero]
  have hh : Tendsto (fun _ : ℕ => ‖x‖) atTop (𝓝 0) := by simpa only [he] using ht
  exact norm_eq_zero.mp (tendsto_nhds_unique hh tendsto_const_nhds).symm

end Bost.Amenable.HigsonKasparov
