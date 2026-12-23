module

public import Bost.Amenable.HigsonKasparovAdaptedEigen
public import Bost.Amenable.HigsonKasparovProjectionCommutator
public import Bost.Amenable.HigsonKasparovAdaptiveExhaustion

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H] [CompleteSpace H]
  (n : ℕ → ℕ)

theorem finiteTail_star (j : ℕ) : IsSelfAdjoint (finiteTail H j) :=
  (show IsSelfAdjoint (1 : H →L[ℝ] H) from star_one _).sub (finiteProjection_star H j)

theorem partialWeight_commutator (h0 : n 0 = 0) (U : H →L[ℝ] H) (N : ℕ) :
    partialWeight H n (N+1)*U-U*partialWeight H n (N+1) =
      (∑ j ∈ Finset.range N, forwardProjectionCross H n U j) -
        star (∑ j ∈ Finset.range N, forwardProjectionCross H n (star U) j) := by
  induction N with
  | zero =>
    simp only [Nat.zero_add,partialWeight,Finset.range_one,Finset.sum_singleton, Finset.range_zero,Finset.sum_empty,
      h0,finiteTail,finiteProjection_zero,sub_zero,one_mul,mul_one,sub_self,star_zero]
  | succ N ih =>
    have hW : partialWeight H n (N+1+1) = partialWeight H n (N+1)+finiteTail H (n (N+1)) :=
      Finset.sum_range_succ _ _
    rw [hW,Finset.sum_range_succ,Finset.sum_range_succ,star_add]
    have he : star (forwardProjectionCross H n (star U) N) =
        finiteProjection H (n (N+1))*U*finiteTail H (n (N+1)) := by
      rw [forwardProjectionCross,star_mul,star_mul,(finiteProjection_star H _).star_eq,
        (finiteTail_star H _).star_eq,star_star,mul_assoc]
    rw [he]
    have hc : finiteTail H (n (N+1))*U-U*finiteTail H (n (N+1)) =
        forwardProjectionCross H n U N - finiteProjection H (n (N+1))*U*finiteTail H (n (N+1)) := by
      unfold forwardProjectionCross finiteTail
      noncomm_ring
    calc
      _ = (partialWeight H n (N+1)*U-U*partialWeight H n (N+1))+
        (finiteTail H (n (N+1))*U-U*finiteTail H (n (N+1))) := by noncomm_ring
      _ = _ := by rw [ih,hc]; abel

theorem partialWeight_commutator_bound (hn : Monotone n) (h0 : n 0 = 0) (U : H →L[ℝ] H)
    (C D : ℝ)
    (hC : ∀ N, ∑ j ∈ Finset.range N, ‖forwardProjectionError H n U j‖ ≤ C)
    (hD : ∀ N, ∑ j ∈ Finset.range N, ‖forwardProjectionError H n (star U) j‖ ≤ D) (N : ℕ) :
    ‖partialWeight H n (N+1)*U-U*partialWeight H n (N+1)‖ ≤ 2*‖U‖+C+D := by
  rw [partialWeight_commutator H n h0]
  refine (norm_sub_le _ _).trans ?_
  have hs := norm_star (∑ j ∈ Finset.range N, forwardProjectionCross H n (star U) j)
  have hu := norm_star U
  linarith [forwardProjectionCross_sum_bound H n hn h0 U C hC N,
    forwardProjectionCross_sum_bound H n hn h0 (star U) D hD N]

theorem adaptedWeight_from_tail_sum (hn : Monotone n) (h0 : n 0 = 0) (ht : Tendsto n atTop atTop)
    (x : H) (hs : Summable fun i => finiteTail H (n i) x) :
    adaptedWeight H n ht ⟨x,adaptedWeight_of_summable_tail H n hn h0 ht x hs⟩ =
      ∑' i, finiteTail H (n i) x := by
  apply adaptedResolvent_injective H n ht
  rw [adaptedResolvent_weight,adaptedResolvent_tail_sum H n hn h0 ht x hs]

omit [CompleteSpace H] in
theorem summable_tail_of_finite_span (hn : Monotone n) (j : ℕ) (x : H)
    (hx : x ∈ denseFiniteSpan H (n j)) : Summable fun k => finiteTail H (n k) x := by
  apply summable_of_ne_finset_zero (s:=Finset.range j)
  intro k hk
  have he : j ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
  rw [finiteTail_apply,finiteProjection_self H _ _ (denseFiniteSpan_mono H (hn he) hx),sub_self]

variable {H n} {G : Type*} [Group G] [TopologicalSpace G] (A : AffineData H G)

def adaptedLinearOp (g : G) : H →L[ℝ] H := (A.linear g).toLinearIsometry.toContinuousLinearMap

omit [SeparableSpace H] [TopologicalSpace G] in
theorem adaptedLinearOp_star (g : G) : star (adaptedLinearOp A g) = adaptedLinearOp A g⁻¹ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  change ⟪x,A.linear g y⟫_ℝ = ⟪A.linear g⁻¹ x,y⟫_ℝ
  rw [← (A.linear g).inner_map_map (A.linear g⁻¹ x) y]
  have h : A.linear g (A.linear g⁻¹ x) = x := by
    change (A.linear g * A.linear g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [h]

omit [CompleteSpace H] in
theorem summable_adaptedLinearTail (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G) (g : G) :
    let n := adaptedExhaustion A hlinear hcocycle K
    Summable fun j => ‖affineLinearTail A (n j) (n (j+1)) g‖ := by
  obtain ⟨j,hj⟩ := K.exists_mem g
  rw [← summable_nat_add_iff j]
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_nat_add_iff j).mpr summable_adaptiveTolerance)
  intro k
  exact (adaptedExhaustion_succ A hlinear hcocycle K (k+j)).2.2 g (K.subset (Nat.le_add_left j k) hj)

theorem summable_adaptedForwardError (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G) (g : G) :
    let n := adaptedExhaustion A hlinear hcocycle K
    Summable fun j => ‖forwardProjectionError H n (adaptedLinearOp A g) j‖ := by
  let n := adaptedExhaustion A hlinear hcocycle K
  let a (j : ℕ) := ‖affineLinearTail A (n j) (n (j+1)) g‖
  have ha : Summable a := summable_adaptedLinearTail A hlinear hcocycle K g
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (((summable_nat_add_iff 1).mpr ha).add ha)
  intro j
  exact forwardProjectionError_norm H n (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone
    (adaptedLinearOp A g) j

theorem summable_adaptedLinear_finite_span (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (K : CompactExhaustion G) (g : G)
    (j : ℕ) (x : H) (hx : x ∈ denseFiniteSpan H (adaptedExhaustion A hlinear hcocycle K j)) :
    let n := adaptedExhaustion A hlinear hcocycle K
    Summable fun k => finiteTail H (n k) (A.linear g x) := by
  let n := adaptedExhaustion A hlinear hcocycle K
  let a (k : ℕ) := ‖affineLinearTail A (n k) (n (k+1)) g‖*‖x‖
  have ha : Summable a := (summable_adaptedLinearTail A hlinear hcocycle K g).mul_right ‖x‖
  rw [← summable_nat_add_iff (j+1)]
  apply Summable.of_norm_bounded ((summable_nat_add_iff j).mpr ha)
  intro k
  have hp : finiteProjection H (n (k+j)) x = x :=
    finiteProjection_self H _ x (denseFiniteSpan_mono H
      ((adaptedExhaustion_strictMono A hlinear hcocycle K).monotone (Nat.le_add_left j k)) hx)
  have hb := (affineLinearTail A (n (k+j)) (n (k+j+1)) g).le_opNorm x
  change ‖finiteTail H (n (k+j+1)) (A.linear g (finiteProjection H (n (k+j)) x))‖ ≤ _ at hb
  rw [hp] at hb
  change ‖finiteTail H (n (k+(j+1))) (A.linear g x)‖ ≤ a (k+j)
  simpa only [a,Nat.add_assoc] using hb

end Bost.Amenable.HigsonKasparov
