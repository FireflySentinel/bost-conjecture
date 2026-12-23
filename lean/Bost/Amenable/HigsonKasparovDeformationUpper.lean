module

public import Bost.Amenable.HigsonKasparovDeformationFiniteSymbol
public import Bost.Amenable.HigsonKasparovDeformationSandwich
public import Bost.Amenable.HigsonKasparovDeformationPartition
public import Bost.Amenable.HigsonKasparovDeformationClip

@[expose] public noncomputable section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace BoundedContinuousFunction FourierTransform

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]
  (f : I → E →ᵇ ℂ) (k : I → E → ℂ) (hk : ∀ i, Continuous (k i)) (hki : ∀ i, Integrable (k i))
  {r : ℝ} (hr : 0 < r) (P : PositionPartition f r)

def partitionOp (j : P.index) : L2 E →L[ℂ] L2 E := mulOp (P.weight j)

omit [Fintype I] in
theorem partitionOp_selfAdjoint (j : P.index) : IsSelfAdjoint (partitionOp f P j) := by
  change star (mulOp (P.weight j))=mulOp (P.weight j)
  rw [← mulOp_star,P.weight_selfAdjoint]

omit [Fintype I] in
theorem partitionOp_sum_square : ∑ j, partitionOp f P j*partitionOp f P j=1 := by
  have he : ∑ j, P.weight j*P.weight j=1 := by
    apply BoundedContinuousFunction.ext
    intro x
    simp only [BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.mul_apply]
    exact P.sum_square x
  change ∑ j, mulOp (P.weight j)*mulOp (P.weight j)=1
  simp_rw [← mulOp_mul]
  change ∑ j, mulOpCLM (P.weight j*P.weight j)=1
  rw [← map_sum,he]
  exact mulOp_one

def partitionSandwich (a : ℝ) : L2 E →L[ℂ] L2 E :=
  ∑ j, partitionOp f P j * finiteQuantization f k hk hki a * partitionOp f P j

theorem partitionSandwich_defect (a : ℝ) :
    partitionSandwich f k hk hki P a - finiteQuantization f k hk hki a =
      ∑ j, partitionOp f P j * (finiteQuantization f k hk hki a * partitionOp f P j -
        partitionOp f P j * finiteQuantization f k hk hki a) := by
  let Q := finiteQuantization f k hk hki a
  let V := partitionOp f P
  change (∑ j, V j*Q*V j)-Q=∑ j,V j*(Q*V j-V j*Q)
  have hV : ∑ j, V j*V j=1 := partitionOp_sum_square f P
  simp only [mul_sub,← mul_assoc,Finset.sum_sub_distrib,← Finset.sum_mul,hV,one_mul]

theorem partitionSandwich_defect_tendsto :
    Tendsto (fun a : ℝ => partitionSandwich f k hk hki P a-finiteQuantization f k hk hki a)
      (𝓝 0) (𝓝 0) := by
  have h (j : P.index) := finiteQuantization_commutator f k hk hki (P.weight j) (P.uniformWeight j)
  have h' (j : P.index) : Tendsto (fun a : ℝ => partitionOp f P j *
      (finiteQuantization f k hk hki a * partitionOp f P j -
        partitionOp f P j * finiteQuantization f k hk hki a)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,partitionOp] using (h j).const_mul (partitionOp f P j)
  simp_rw [partitionSandwich_defect]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => h' j)

def frozenSandwich (a : ℝ) : L2 E →L[ℂ] L2 E :=
  ∑ j, partitionOp f P j * frozenQuantization f k hk hki (P.sample j) a * partitionOp f P j

theorem norm_frozenSandwich_le (C : ℝ) (hC : 0 ≤ C) (h : ∀ x p, ‖finiteSymbol f k x p‖ ≤ C) (a : ℝ) :
    ‖frozenSandwich f k hk hki P a‖ ≤ C :=
  sandwich_norm_bound (partitionOp f P) (fun j => frozenQuantization f k hk hki (P.sample j) a) C hC
    (partitionOp_selfAdjoint f P) (partitionOp_sum_square f P)
    (fun j => norm_frozenQuantization f k hk hki C hC h (P.sample j) a)

def clippedDifference (j : P.index) (i : I) : E →ᵇ ℂ :=
  clipFunction r hr (f i) (f i (P.sample j))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I] in
theorem partition_weight_clip (j : P.index) (i : I) :
    P.weight j * (f i - BoundedContinuousFunction.const E (f i (P.sample j))) =
      P.weight j * clippedDifference f hr P j i := by
  apply BoundedContinuousFunction.ext
  intro x
  change P.weight j x*(f i x-f i (P.sample j)) =
    P.weight j x*clipScalar r (f i x-f i (P.sample j))
  by_cases h : P.weight j x=0
  · rw [h,zero_mul,zero_mul]
  · rw [clipScalar_eq r hr _ (P.support_close j i x h)]

omit [Fintype I] in
theorem partitionOp_clip (j : P.index) (i : I) :
    partitionOp f P j * (mulOp (f i)-f i (P.sample j) • 1) =
      partitionOp f P j * mulOp (clippedDifference f hr P j i) := by
  let c := f i (P.sample j)
  have hconst : mulOp (BoundedContinuousFunction.const E c) = c • 1 := by
    have h : BoundedContinuousFunction.const E c = c • (1:E→ᵇ ℂ) := by
      ext x
      simp
    rw [h,mulOp_smul,mulOp_one]
  have hsub : mulOp (f i)-c • 1 = mulOp (f i-BoundedContinuousFunction.const E c) := by
    rw [← hconst]
    exact (map_sub mulOpCLM _ _).symm
  rw [hsub,partitionOp,← mulOp_mul,← mulOp_mul,partition_weight_clip]

def clippedQuantization (j : P.index) (a : ℝ) : L2 E →L[ℂ] L2 E :=
  ∑ i, mulOp (clippedDifference f hr P j i)*convolutionOp (k i) (hk i) (hki i) a

theorem partitionSandwich_difference (a : ℝ) :
    partitionSandwich f k hk hki P a - frozenSandwich f k hk hki P a =
      ∑ j, partitionOp f P j * clippedQuantization f k hk hki hr P j a * partitionOp f P j := by
  rw [partitionSandwich,frozenSandwich,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_mul,← mul_sub,finiteQuantization,frozenQuantization,clippedQuantization,← Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let V := partitionOp f P j
  let G := convolutionOp (k i) (hk i) (hki i) a
  let c := f i (P.sample j)
  have he : mulOp (f i)*G-c • G=(mulOp (f i)-c • 1)*G := by
    apply ContinuousLinearMap.ext
    intro u
    change mulOp (f i) (G u)-c • G u=(mulOp (f i)-c • 1) (G u)
    rw [sub_apply,smul_apply,one_apply_eq_self]
  rw [he,← mul_assoc,partitionOp_clip,mul_assoc]

def momentSum : ℝ := ∑ i, ∫ v, ‖k i v‖

theorem momentSum_nonneg : 0 ≤ momentSum k := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

theorem norm_clippedQuantization_le (j : P.index) (a : ℝ) :
    ‖clippedQuantization f k hk hki hr P j a‖ ≤ r*momentSum k := by
  rw [clippedQuantization,momentSum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul ((mulOp_norm _).trans (norm_clipFunction_le r hr _ _))
    (norm_convolutionOp _ _ _ _) (norm_nonneg _) hr.le)

include hr in
theorem norm_partitionSandwich_difference_le (a : ℝ) :
    ‖partitionSandwich f k hk hki P a-frozenSandwich f k hk hki P a‖ ≤ r*momentSum k := by
  rw [partitionSandwich_difference f k hk hki hr P a]
  exact sandwich_norm_bound (partitionOp f P) (fun j => clippedQuantization f k hk hki hr P j a) _
    (mul_nonneg hr.le (momentSum_nonneg k)) (partitionOp_selfAdjoint f P) (partitionOp_sum_square f P)
    (fun j => norm_clippedQuantization_le f k hk hki hr P j a)

theorem finiteQuantization_upper (hf : ∀ i, UniformContinuous (f i)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x p, ‖finiteSymbol f k x p‖ ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝 0, ‖finiteQuantization f k hk hki a‖ ≤ C+ε := by
  let r := ε/(2*(momentSum k+1))
  have hr : 0 < r := div_pos hε (by linarith [momentSum_nonneg k])
  let P := positionPartition hf r hr
  have hD := (partitionSandwich_defect_tendsto f k hk hki P).norm
  rw [norm_zero] at hD
  filter_upwards [hD.eventually (gt_mem_nhds (half_pos hε))] with a ha
  have hF := norm_frozenSandwich_le f k hk hki P C hC h a
  have hS := norm_partitionSandwich_difference_le f k hk hki hr P a
  have hb : r*momentSum k ≤ ε/2 := by
    dsimp [r]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith [momentSum_nonneg k])]
    nlinarith [momentSum_nonneg k]
  have hT : ‖finiteQuantization f k hk hki a‖ ≤
      ‖partitionSandwich f k hk hki P a-finiteQuantization f k hk hki a‖+
      (‖partitionSandwich f k hk hki P a-frozenSandwich f k hk hki P a‖+‖frozenSandwich f k hk hki P a‖) := by
    have h₁ := norm_le_norm_sub_add
      (finiteQuantization f k hk hki a) (partitionSandwich f k hk hki P a)
    rw [norm_sub_rev] at h₁
    have h₂ := norm_le_norm_sub_add
      (partitionSandwich f k hk hki P a) (frozenSandwich f k hk hki P a)
    exact h₁.trans (add_le_add le_rfl h₂)
  linarith

end Bost.Amenable.HigsonKasparov.Deformation
