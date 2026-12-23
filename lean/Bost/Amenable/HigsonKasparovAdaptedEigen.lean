module

public import Bost.Amenable.HigsonKasparovProjectionBlocks

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

theorem tsum_projectionResolventWeight :
    ∑' j, projectionResolventWeight j = 1 := by
  apply tendsto_nhds_unique (summable_projectionResolventWeight.hasSum.tendsto_sum_nat)
  simp only [sum_projectionResolventWeight]
  have h : Tendsto (fun j : ℕ => (1:ℝ)-1/(j+1:ℝ)) atTop (𝓝 (1-0)) :=
    (tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_zero] using h

theorem tsum_projectionResolventWeight_tail (j : ℕ) :
    ∑' i, projectionResolventWeight (i+j) = 1/(j+1:ℝ) := by
  have h := summable_projectionResolventWeight.sum_add_tsum_nat_add j
  rw [sum_projectionResolventWeight,tsum_projectionResolventWeight] at h
  linarith

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H] [CompleteSpace H]
  (n : ℕ → ℕ)

theorem adaptedResolvent_block (hn : Monotone n) (j : ℕ) (x : H) :
    adaptedResolvent H n (adaptedBlock H n j x) = (1/(j+1:ℝ)) • adaptedBlock H n j x := by
  rw [adaptedResolvent_apply]
  let y := adaptedBlock H n j x
  have hterm (i : ℕ) : projectionResolventTerm H n i y =
      if j ≤ i then projectionResolventWeight i • y else 0 := by
    have he := congrArg (fun L : H →L[ℝ] H => L x) (finiteProjection_adaptedBlock H n hn i j)
    change finiteProjection H (n (i+1)) y = (if j ≤ i then adaptedBlock H n j else 0) x at he
    change projectionResolventWeight i • finiteProjection H (n (i+1)) y = _
    rw [he]
    split_ifs <;> simp [y]
  have hs : Summable (fun i => projectionResolventTerm H n i y) := by
    apply Summable.of_norm_bounded (summable_projectionResolventWeight.mul_right ‖y‖)
    intro i
    rw [hterm]
    split_ifs with hi
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (projectionResolventWeight_pos i)]
    · rw [norm_zero]
      exact mul_nonneg (projectionResolventWeight_pos i).le (norm_nonneg y)
  have hprefix : ∑ i ∈ Finset.range j, projectionResolventTerm H n i y = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hterm,ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi))]
  rw [← hs.sum_add_tsum_nat_add j,hprefix,zero_add]
  simp only [hterm,show ∀ i : ℕ, j ≤ i+j from fun _ => Nat.le_add_left _ _,ite_eq_left]
  have he : (∑' i : ℕ, projectionResolventWeight (i+j) • y) =
      (∑' i : ℕ, projectionResolventWeight (i+j)) • y :=
    ((summable_nat_add_iff j).mpr summable_projectionResolventWeight).tsum_smul_const y
  rw [he,tsum_projectionResolventWeight_tail]

theorem adaptedBlock_in_weight_domain (hn : Monotone n) (ht : Tendsto n atTop atTop) (j : ℕ) (x : H) :
    adaptedBlock H n j x ∈ (adaptedWeight H n ht).domain := by
  refine ⟨(j+1:ℝ) • adaptedBlock H n j x,?_⟩
  change adaptedResolvent H n ((j+1:ℝ) • adaptedBlock H n j x) = _
  rw [map_smul,adaptedResolvent_block H n hn j x,smul_smul]
  have h : (j+1:ℝ)*(1/(j+1:ℝ)) = 1 := by field_simp
  rw [h,one_smul]

theorem adaptedWeight_block (hn : Monotone n) (ht : Tendsto n atTop atTop) (j : ℕ) (x : H) :
    adaptedWeight H n ht ⟨adaptedBlock H n j x,adaptedBlock_in_weight_domain H n hn ht j x⟩ =
      (j+1:ℝ) • adaptedBlock H n j x := by
  apply adaptedResolvent_injective H n ht
  rw [adaptedResolvent_weight,map_smul,adaptedResolvent_block H n hn j x,smul_smul]
  have h : (j+1:ℝ)*(1/(j+1:ℝ)) = 1 := by field_simp
  rw [h,one_smul]

def partialWeight (N : ℕ) : H →L[ℝ] H :=
  ∑ j ∈ Finset.range N, finiteTail H (n j)

omit [CompleteSpace H] in
theorem finiteTail_adaptedBlock (hn : Monotone n) (h0 : n 0 = 0) (i j : ℕ) :
    finiteTail H (n i) * adaptedBlock H n j = if i ≤ j then adaptedBlock H n j else 0 := by
  rcases i with _ | i
  · rw [h0,finiteTail,finiteProjection_zero,sub_zero,one_mul,ite_eq_left (Nat.zero_le _)]
  · rw [finiteTail,sub_mul,one_mul,finiteProjection_adaptedBlock H n hn i j]
    by_cases h : j ≤ i
    · rw [ite_eq_left h,ite_eq_right (by omega),sub_self]
    · rw [ite_eq_right h,ite_eq_left (by omega),sub_zero]

omit [CompleteSpace H] in
theorem partialWeight_block (hn : Monotone n) (h0 : n 0 = 0) (N j : ℕ) (hN : j < N) (x : H) :
    partialWeight H n N (adaptedBlock H n j x) = (j+1:ℝ) • adaptedBlock H n j x := by
  rw [partialWeight,sum_apply]
  have he (i : ℕ) : finiteTail H (n i) (adaptedBlock H n j x) =
      if i ≤ j then adaptedBlock H n j x else 0 := by
    have h := congrArg (fun L : H →L[ℝ] H => L x) (finiteTail_adaptedBlock H n hn h0 i j)
    change finiteTail H (n i) (adaptedBlock H n j x) = (if i ≤ j then adaptedBlock H n j else 0) x at h
    rw [h]
    split_ifs <;> rfl
  simp_rw [he]
  rw [← Finset.sum_filter,show (Finset.range N).filter (· ≤ j) = Finset.range (j+1) from by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega,Finset.sum_const,Finset.card_range]
  rw [← Nat.cast_add_one,Nat.cast_smul_eq_nsmul ℝ]

theorem partialWeight_symmetric (N : ℕ) : IsSelfAdjoint (partialWeight H n N) := by
  apply isSelfAdjoint_sum
  intro j _
  exact (show IsSelfAdjoint (1 : H →L[ℝ] H) from star_one _).sub (finiteProjection_star H _)

theorem adaptedResolvent_tail_sum (hn : Monotone n) (h0 : n 0 = 0) (ht : Tendsto n atTop atTop)
    (x : H) (hx : Summable fun i => finiteTail H (n i) x) :
    adaptedResolvent H n (∑' i, finiteTail H (n i) x) = x := by
  let y := ∑' i, finiteTail H (n i) x
  have hy : Tendsto (fun N => partialWeight H n N x) atTop (𝓝 y) := by
    simpa only [partialWeight,sum_apply] using hx.hasSum.tendsto_sum_nat
  let P := Submodule.span ℝ (⋃ j, Set.range (adaptedBlock H n j))
  apply (adaptedBlock_span_dense H n ht h0).eq_of_inner_left ℝ
  intro z hz
  change z ∈ P at hz
  apply Submodule.span_induction (p:=fun z _ => ⟪adaptedResolvent H n y,z⟫_ℝ = ⟪x,z⟫_ℝ)
    ?_ (by simp) (fun a b _ _ ha hb => by simp only [inner_add_right,ha,hb])
    (fun a b _ hb => by simp only [inner_smul_right,hb]) hz
  intro z hz
  obtain ⟨j,v,rfl⟩ := mem_iUnion.mp hz
  let b := adaptedBlock H n j v
  rw [adaptedResolvent_inner_symm,adaptedResolvent_block H n hn]
  have hL : Tendsto (fun N => ⟪partialWeight H n N x,(1/(j+1:ℝ)) • b⟫_ℝ) atTop
      (𝓝 ⟪y,(1/(j+1:ℝ)) • b⟫_ℝ) :=
    (continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hy
  have hEq : (fun N => ⟪partialWeight H n N x,(1/(j+1:ℝ)) • b⟫_ℝ) =ᶠ[atTop] (fun _ => ⟪x,b⟫_ℝ) := by
    filter_upwards [eventually_gt_atTop j] with N hN
    have hs := (partialWeight_symmetric H n N).star_eq
    have h : partialWeight H n N ((1/(j+1:ℝ)) • b) = b := by
      rw [map_smul,partialWeight_block H n hn h0 N j hN v,smul_smul]
      have he : (1/(j+1:ℝ))*(j+1:ℝ) = 1 := by field_simp
      rw [he,one_smul]
    nth_rw 1 [← hs]
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,h]
  exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' hEq.symm)

theorem adaptedWeight_of_summable_tail (hn : Monotone n) (h0 : n 0 = 0) (ht : Tendsto n atTop atTop)
    (x : H) (hx : Summable fun i => finiteTail H (n i) x) :
    x ∈ (adaptedWeight H n ht).domain :=
  ⟨_,adaptedResolvent_tail_sum H n hn h0 ht x hx⟩

end Bost.Amenable.HigsonKasparov
