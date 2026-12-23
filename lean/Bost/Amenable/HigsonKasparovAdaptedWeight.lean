module

public import Bost.Amenable.HigsonKasparovWeightDomain
public import Bost.Amenable.HigsonKasparovWeightContinuity
public import Bost.Amenable.HigsonKasparovStageEquivariance

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

section Positive

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]
  [CompleteSpace H] (n : ℕ → ℕ)

theorem inner_adaptedResolvent_two (y x : H) :
    ⟪y,adaptedResolvent H n x⟫_ℝ=
      ∑' j,projectionResolventWeight j*⟪y,finiteProjection H (n (j+1)) x⟫_ℝ := by
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ H x)
  change L (∑' j,projectionResolventTerm H n j)=_
  rw [L.map_tsum (summable_projectionResolventTerm H n)]
  refine tsum_congr fun j => ?_
  change ⟪y,projectionResolventWeight j • finiteProjection H (n (j+1)) x⟫_ℝ=_
  rw [inner_smul_right]

theorem adaptedResolvent_norm_sq_le (x : H) :
    ‖adaptedResolvent H n x‖^2 ≤ ⟪adaptedResolvent H n x,x⟫_ℝ := by
  set y := adaptedResolvent H n x with hy
  have hs (z : H) := summable_inner_adaptedResolvent H n z
  have hw : ∑' j,projectionResolventWeight j ≤ 1 :=
    Real.tsum_le_of_sum_range_le (fun j => (projectionResolventWeight_pos j).le) fun N => by
      rw [sum_projectionResolventWeight]
      exact sub_le_self _ (by positivity)
  have h₁ : ∑' j,projectionResolventWeight j*‖finiteProjection H (n (j+1)) y‖^2 ≤ ‖y‖^2 := by
    refine ((hs y).tsum_le_tsum (fun j => ?_)
      (summable_projectionResolventWeight.mul_right (‖y‖^2))).trans ?_
    · refine mul_le_mul_of_nonneg_left ?_ (projectionResolventWeight_pos j).le
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((denseFiniteSpan H (n (j+1))).norm_starProjection_apply_le y) 2
    · rw [tsum_mul_right]
      exact mul_le_of_le_one_left (sq_nonneg _) hw
  have h₂ : ‖y‖^2 ≤
      ((∑' j,projectionResolventWeight j*‖finiteProjection H (n (j+1)) y‖^2)+
        ∑' j,projectionResolventWeight j*‖finiteProjection H (n (j+1)) x‖^2)/2 := by
    have he : ‖y‖^2=∑' j,projectionResolventWeight j*⟪y,finiteProjection H (n (j+1)) x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [hy]
      exact inner_adaptedResolvent_two H n y x
    have hsum : Summable fun j =>
        projectionResolventWeight j*⟪y,finiteProjection H (n (j+1)) x⟫_ℝ := by
      have h := ((innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ H x)).summable
        (summable_projectionResolventTerm H n)
      refine h.congr fun j => ?_
      change ⟪y,projectionResolventWeight j • finiteProjection H (n (j+1)) x⟫_ℝ=_
      rw [inner_smul_right]
    rw [he,← (hs y).tsum_add (hs x),← tsum_div_const]
    refine hsum.tsum_le_tsum (fun j => ?_) (((hs y).add (hs x)).div_const 2)
    rw [← mul_add,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (projectionResolventWeight_pos j).le
    let P := denseFiniteSpan H (n (j+1))
    have hp : ⟪y,finiteProjection H (n (j+1)) x⟫_ℝ=
        ⟪finiteProjection H (n (j+1)) y,finiteProjection H (n (j+1)) x⟫_ℝ := by
      change ⟪y,P.starProjection x⟫_ℝ=⟪P.starProjection y,P.starProjection x⟫_ℝ
      rw [P.inner_starProjection_left_eq_right,
        P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem x)]
    rw [hp]
    refine (real_inner_le_norm _ _).trans ?_
    linarith [two_mul_le_add_sq ‖finiteProjection H (n (j+1)) y‖
      ‖finiteProjection H (n (j+1)) x‖]
  have h₃ : ⟪y,x⟫_ℝ=∑' j,projectionResolventWeight j*‖finiteProjection H (n (j+1)) x‖^2 := by
    rw [real_inner_comm,hy,inner_adaptedResolvent]
  rw [h₃]
  linarith

end Positive

section Weight

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]
  [CompleteSpace H] {G : Type*} [Group G] [TopologicalSpace G] (A : AffineData H G)
  (hlinear : ∀ x,Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)
  (K : CompactExhaustion G)

def adaptedCompactWeight : CompactWeight H where
  resolvent := adaptedResolvent H (adaptedN A hlinear hcocycle K)
  compact := adaptedResolvent_compact H _
  symmetric := adaptedResolvent_inner_symm H _
  injective := adaptedResolvent_injective H _ (adaptedHt A hlinear hcocycle K)
  positive := adaptedResolvent_norm_sq_le H _

theorem adaptedCompactWeight_weight (x : (adaptedCompactWeight A hlinear hcocycle K).domain) :
    (adaptedCompactWeight A hlinear hcocycle K).weight x=
      adaptedWeight H (adaptedN A hlinear hcocycle K) (adaptedHt A hlinear hcocycle K)
        ⟨x,x.property⟩-(x:H) := by
  rw [CompactWeight.weight_apply]
  congr 1

theorem dense_adaptedCompactWeight_domain :
    Dense ((adaptedCompactWeight A hlinear hcocycle K).domain : Set H) :=
  adaptedResolvent_denseRange H _ (adaptedHt A hlinear hcocycle K)

theorem adapted_adaptedCompactWeight : (adaptedCompactWeight A hlinear hcocycle K).Adapted A := by
  let h := adaptedCompactWeight A hlinear hcocycle K
  have hlin (g : G) (x : H) (hx : x ∈ h.domain) : A.linear g x ∈ h.domain :=
    adaptedWeight_linear_domain A hlinear hcocycle K g ⟨x,hx⟩
  refine ⟨hlin,fun g => adaptedWeight_cocycle_domain A hlinear hcocycle K g,fun g => ?_⟩
  let T : H →L[ℝ] H :=
    -((adaptedCommutator A hlinear hcocycle K g).comp (adaptedLinearOp A g⁻¹))
  have hinv (x : H) : A.linear g⁻¹ x=(A.linear g).symm x := by
    rw [map_inv]
    rfl
  have he (x : H) (hx : x ∈ h.domain) (hx' : (A.linear g).symm x ∈ h.domain) :
      A.linear g (h.weight ⟨(A.linear g).symm x,hx'⟩)=h.weight ⟨x,hx⟩+T x := by
    have h₁ := adaptedWeight_commutator A hlinear hcocycle K g ⟨(A.linear g).symm x,hx'⟩
    have h₂ : (⟨A.linear g ((A.linear g).symm x),
        adaptedWeight_linear_domain A hlinear hcocycle K g ⟨(A.linear g).symm x,hx'⟩⟩ :
        (adaptedWeight H (adaptedN A hlinear hcocycle K)
          (adaptedHt A hlinear hcocycle K)).domain)=⟨x,hx⟩ :=
      Subtype.ext ((A.linear g).apply_symm_apply x)
    rw [h₂,sub_eq_iff_eq_add] at h₁
    have h₃ : T x=-(adaptedCommutator A hlinear hcocycle K g ((A.linear g).symm x)) := by
      change -(adaptedCommutator A hlinear hcocycle K g (A.linear g⁻¹ x))=_
      rw [hinv]
    rw [adaptedCompactWeight_weight,adaptedCompactWeight_weight,map_sub,
      (A.linear g).apply_symm_apply,h₃,h₁]
    abel
  have hs (x y : H) (hx : x ∈ h.domain) (hy : y ∈ h.domain) : ⟪T x,y⟫_ℝ=⟪x,T y⟫_ℝ := by
    have hx' : (A.linear g).symm x ∈ h.domain := by
      rw [← hinv]
      exact hlin g⁻¹ x hx
    have hy' : (A.linear g).symm y ∈ h.domain := by
      rw [← hinv]
      exact hlin g⁻¹ y hy
    have h₁ : T x=A.linear g (h.weight ⟨_,hx'⟩)-h.weight ⟨x,hx⟩ := by
      rw [he x hx hx',add_sub_cancel_left]
    have h₂ : T y=A.linear g (h.weight ⟨_,hy'⟩)-h.weight ⟨y,hy⟩ := by
      rw [he y hy hy',add_sub_cancel_left]
    have h₃ : ⟪A.linear g (h.weight ⟨_,hx'⟩),y⟫_ℝ=⟪x,A.linear g (h.weight ⟨_,hy'⟩)⟫_ℝ := by
      have h₄ := (A.linear g).inner_map_map (h.weight ⟨_,hx'⟩) ((A.linear g).symm y)
      have h₅ := (A.linear g).inner_map_map ((A.linear g).symm x) (h.weight ⟨_,hy'⟩)
      rw [(A.linear g).apply_symm_apply] at h₄ h₅
      rw [h₄,h₅]
      exact h.weight_symmetric ⟨_,hx'⟩ ⟨_,hy'⟩
    rw [h₁,h₂,inner_sub_left,inner_sub_right,h₃,h.weight_symmetric ⟨x,hx⟩ ⟨y,hy⟩]
  have hd : DenseRange (Subtype.val : h.domain → H) := by
    rw [DenseRange,Subtype.range_coe]
    exact dense_adaptedCompactWeight_domain A hlinear hcocycle K
  refine ⟨T,isSelfAdjoint_iff_isSymmetric.mpr fun x y => ?_,he⟩
  change ⟪T x,y⟫_ℝ=⟪x,T y⟫_ℝ
  refine hd.induction_on₂ (p:=fun x y => ⟪T x,y⟫_ℝ=⟪x,T y⟫_ℝ) ?_
    (fun a b => hs a b a.property b.property) x y
  exact isClosed_eq ((T.continuous.comp continuous_fst).inner continuous_snd)
    (continuous_fst.inner (T.continuous.comp continuous_snd))

end Weight

theorem CompactWeight.Adapted.comap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {G M : Type*} [Group G] [Group M] {h : CompactWeight H} {A : AffineData H G}
    (hA : h.Adapted A) (B : AffineData H M) (φ : M → G)
    (hl : ∀ m,B.linear m=A.linear (φ m)) (hc : ∀ m,B.cocycle m ∈ h.domain) : h.Adapted B where
  linear_mem m x hx := by
    rw [hl]
    exact hA.linear_mem (φ m) x hx
  cocycle_mem := hc
  bounded m := by
    rw [hl]
    exact hA.bounded (φ m)

end Bost.Amenable.HigsonKasparov
