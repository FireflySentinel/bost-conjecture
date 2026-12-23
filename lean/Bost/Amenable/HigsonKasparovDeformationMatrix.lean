module

public import Bost.Amenable.HigsonKasparovDeformationEvaluation
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

private def cstarIterate {A : Type*} [Mul A] [Star A] (x : A) : ℕ → A
  | 0 => x
  | n+1 => star (cstarIterate x n)*cstarIterate x n

private theorem map_cstarIterate {A B : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B] (f : A →⋆ₙₐ[ℂ] B) (x : A) (n : ℕ) :
    f (cstarIterate x n)=cstarIterate (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cstarIterate,map_mul,map_star,ih]

private theorem norm_cstarIterate {A : Type*} [NonUnitalCStarAlgebra A] (x : A) (n : ℕ) :
    ‖cstarIterate x n‖=‖x‖^(2^n : ℕ) := by
  induction n with
  | zero => simp [cstarIterate]
  | succ n ih => rw [cstarIterate,CStarRing.norm_star_mul_self,ih,pow_succ,pow_mul,pow_two]

private theorem exists_iterate_exponent (C a b : ℝ) (ha : 0 ≤ a) (hab : a<b) :
    ∃ n : ℕ, C*a^(2^n : ℕ)<b^(2^n : ℕ) := by
  rcases ha.eq_or_lt with (ha₀|hp)
  · refine ⟨0,?_⟩
    simp only [pow_zero,pow_one,← ha₀,mul_zero]
    exact ha₀.trans_lt hab
  · have hr : 1 < b/a := (lt_div_iff₀ hp).mpr (by simpa only [one_mul] using hab)
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hr
    have hpow : n ≤ 2^n := Nat.le_of_lt Nat.lt_two_pow_self
    have h : C < (b/a)^(2^n : ℕ) := hn.trans_le (pow_le_pow_right₀ hr.le hpow)
    rw [div_pow] at h
    exact ⟨n,(lt_div_iff₀ (pow_pos hp _)).mp h⟩

private def matrixNormSum {I A : Type*} [Fintype I] [Norm A] (x : CStarMatrix I I A) : ℝ :=
  ∑ i, ∑ j, ‖x i j‖

open CStarMatrix WithCStarModule in
private theorem norm_le_matrixNormSum {I A : Type*} [Fintype I] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (x : CStarMatrix I I A) :
    ‖x‖ ≤ matrixNormSum x := by
  rw [CStarMatrix.norm_def]
  refine (toCLM x).opNorm_le_bound (by unfold matrixNormSum; positivity) fun v => ?_
  have h (i : I) : ‖toCLM x v i‖ ≤ ∑ j, ‖x j i‖*‖v‖ := by
    rw [toCLM_apply_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul_le _ _).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_norm v j) (norm_nonneg (x j i))
  refine ((pi_norm_le_sum_norm _).trans (Finset.sum_le_sum fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_comm]
  simp only [matrixNormSum,Finset.sum_mul]

private theorem matrixNormSum_le_norm {I A : Type*} [Fintype I] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (x : CStarMatrix I I A) :
    matrixNormSum x ≤ ((Fintype.card I : ℝ)^2)*‖x‖ := by
  calc
    matrixNormSum x ≤ ∑ _ : I, ∑ _ : I, ‖x‖ :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => CStarMatrix.norm_entry_le_norm
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two,mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {I : Type*} [Fintype I]

local instance deformationOrder : PartialOrder (DeformationAlgebra E) := CStarAlgebra.spectralOrder _
local instance deformationStarOrder : StarOrderedRing (DeformationAlgebra E) :=
  CStarAlgebra.spectralOrderedRing _
local instance symbolOrder : PartialOrder C₀(E × E,ℂ) := CStarAlgebra.spectralOrder _
local instance symbolStarOrder : StarOrderedRing C₀(E × E,ℂ) := CStarAlgebra.spectralOrderedRing _
local instance operatorOrder : PartialOrder (Operators E) := CStarAlgebra.spectralOrder _
local instance operatorStarOrder : StarOrderedRing (Operators E) := CStarAlgebra.spectralOrderedRing _

instance deformationAddMonoid : AddMonoid (DeformationAlgebra E) :=
  (deformationCStar (E:=E)).toNonUnitalNormedRing.toNonUnitalRing.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.toAddCommMonoid.toAddMonoid

instance deformationMatrixAddMonoid : AddMonoid (CStarMatrix I I (DeformationAlgebra E)) :=
  CStarMatrix.instAddMonoid

def matrixEvaluateAt (t : Time) :
    CStarMatrix I I (DeformationAlgebra E) →⋆ₙₐ[ℂ] CStarMatrix I I (Operators E) :=
  CStarMatrix.mapₙₐ (evaluationTime t)

def matrixEvaluateZero :
    CStarMatrix I I (DeformationAlgebra E) →⋆ₙₐ[ℂ] CStarMatrix I I C₀(E × E,ℂ) :=
  CStarMatrix.mapₙₐ evaluationZero

theorem matrixEvaluateZero_surjective :
    Function.Surjective (matrixEvaluateZero (I:=I) (E:=E)) := by
  intro y
  choose x hx using fun i j => evaluationZero_surjective (y i j)
  exact ⟨CStarMatrix.ofMatrix x,CStarMatrix.ext hx⟩

private theorem matrixNormSum_tendsto (x : CStarMatrix I I (DeformationAlgebra E)) :
    Tendsto (fun t : Time => matrixNormSum (matrixEvaluateAt t x)) zeroFilter
      (𝓝 (matrixNormSum (matrixEvaluateZero x))) := by
  unfold matrixNormSum
  exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
    norm_evaluation_tendsto (x i j)))

theorem norm_matrixEvaluate_tendsto (x : CStarMatrix I I (DeformationAlgebra E)) :
    Tendsto (fun t : Time => ‖matrixEvaluateAt t x‖) zeroFilter (𝓝 ‖matrixEvaluateZero x‖) := by
  let C := (Fintype.card I : ℝ)^2
  let z := ‖matrixEvaluateZero x‖
  apply tendsto_order.2
  constructor
  · intro c hcz
    by_cases hc : 0 ≤ c
    · obtain ⟨n,hn⟩ := exists_iterate_exponent C c z hc hcz
      let y := cstarIterate x n
      have hz : ‖matrixEvaluateZero y‖ = z^(2^n : ℕ) := by
        rw [show y=cstarIterate x n from rfl,map_cstarIterate,norm_cstarIterate]
      have h := (matrixNormSum_tendsto y).eventually
        (lt_mem_nhds (hn.trans_le (hz.symm.trans_le (norm_le_matrixNormSum (matrixEvaluateZero y)))))
      filter_upwards [h] with t ht
      change C*c^(2^n : ℕ) < matrixNormSum (matrixEvaluateAt t y) at ht
      by_contra! htc
      have ht' := matrixNormSum_le_norm (matrixEvaluateAt t y)
      change matrixNormSum (matrixEvaluateAt t y) ≤ C*‖matrixEvaluateAt t y‖ at ht'
      rw [show y=cstarIterate x n from rfl,map_cstarIterate,norm_cstarIterate] at ht'
      rw [show y=cstarIterate x n from rfl,map_cstarIterate] at ht
      exact (not_lt_of_ge (ht'.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) htc _) (by unfold C; positivity)))) ht
    · exact Eventually.of_forall fun t => (lt_of_not_ge hc).trans_le (norm_nonneg _)
  · intro c hzc
    obtain ⟨n,hn⟩ := exists_iterate_exponent C z c (norm_nonneg _) hzc
    let y := cstarIterate x n
    have hz : ‖matrixEvaluateZero y‖ = z^(2^n : ℕ) := by
      rw [show y=cstarIterate x n from rfl,map_cstarIterate,norm_cstarIterate]
    have hs : matrixNormSum (matrixEvaluateZero y) < c^(2^n : ℕ) := by
      refine (matrixNormSum_le_norm _).trans_lt ?_
      change C * ‖matrixEvaluateZero y‖ < _
      rwa [hz]
    have h := (matrixNormSum_tendsto y).eventually (gt_mem_nhds hs)
    filter_upwards [h] with t ht
    change matrixNormSum (matrixEvaluateAt t y) < c^(2^n : ℕ) at ht
    have ht' := (norm_le_matrixNormSum (matrixEvaluateAt t y)).trans_lt ht
    rw [show y=cstarIterate x n from rfl,map_cstarIterate,norm_cstarIterate] at ht'
    exact lt_of_pow_lt_pow_left₀ _ ((norm_nonneg (matrixEvaluateZero x)).trans hzc.le) ht'

end Bost.Amenable.HigsonKasparov.Deformation
