module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace Bost.Amenable.HigsonKasparov

namespace HilbertSum

variable {I : Type*} {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

abbrev Space := lp E 2

omit [∀ i, InnerProductSpace ℂ (E i)] in
theorem sum_sq_mul_norm (M : ℝ) (x : Space (E:=E)) (s : Finset I) :
    ∑ i ∈ s, (M*‖x i‖)^2 ≤ (M*‖x‖)^2 := by
  simp only [mul_pow,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p:=2) (by norm_num) x s

theorem sum_sq_blocks_le (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hT : ∀ i, ‖T i‖ ≤ M)
    (x : Space (E:=E)) (s : Finset I) : ∑ i ∈ s, ‖T i (x i)‖^2 ≤ (M*‖x‖)^2 :=
  (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((T i).le_of_opNorm_le (hT i) (x i)) 2)).trans
    (sum_sq_mul_norm M x s)

def fromBlocksLinear (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hT : ∀ i, ‖T i‖ ≤ M) :
    Space (E:=E) →ₗ[ℂ] Space (E:=E) where
  toFun x := ⟨fun i => T i (x i),memℓp_gen' (C:=(M*‖x‖)^2) (fun s => by
       simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using sum_sq_blocks_le T M hT x s)⟩
  map_add' x y := lp.ext (funext fun i => map_add (T i) (x i) (y i))
  map_smul' a x := lp.ext (funext fun i => map_smul (T i) a (x i))

theorem fromBlocksLinear_bound (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M)
    (x : Space (E:=E)) : ‖fromBlocksLinear T M hT x‖ ≤ M*‖x‖ := by
  refine lp.norm_le_of_forall_sum_le (p:=2) (by norm_num) (mul_nonneg hM (norm_nonneg _)) fun s => ?_
  change ∑ i ∈ s, ‖T i (x i)‖ ^ (2:ℝ≥0∞).toReal ≤ (M*‖x‖) ^ (2:ℝ≥0∞).toReal
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using sum_sq_blocks_le T M hT x s

def fromBlocks (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M) :
    Space (E:=E) →L[ℂ] Space (E:=E) :=
  LinearMap.mkContinuous (fromBlocksLinear T M hT) M (fromBlocksLinear_bound T M hM hT)

theorem fromBlocks_apply (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M)
    (x : Space (E:=E)) (i : I) : fromBlocks T M hM hT x i = T i (x i) := rfl

theorem norm_fromBlocks (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M) :
    ‖fromBlocks T M hM hT‖ ≤ M := LinearMap.mkContinuous_norm_le _ hM (fromBlocksLinear_bound T M hM hT)

theorem fromBlocks_symmetric (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M)
    (hs : ∀ i x y, ⟪T i x,y⟫_ℂ = ⟪x,T i y⟫_ℂ) (x y : Space (E:=E)) :
    ⟪fromBlocks T M hM hT x,y⟫_ℂ = ⟪x,fromBlocks T M hM hT y⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun i => hs i (x i) (y i)

def finiteBlocks [DecidableEq I] (T : ∀ i, E i →L[ℂ] E i) (S : Finset I) :
    Space (E:=E) →L[ℂ] Space (E:=E) :=
  ∑ i ∈ S, (lp.singleContinuousLinearMap ℂ E 2 i).comp ((T i).comp (lp.evalCLM ℂ E 2 i))

theorem finiteBlocks_apply [DecidableEq I] (T : ∀ i, E i →L[ℂ] E i) (S : Finset I)
    (x : Space (E:=E)) (i : I) : finiteBlocks T S x i = if i ∈ S then T i (x i) else 0 := by
  simp only [finiteBlocks,sum_apply,lp.coeFn_sum,Finset.sum_apply,comp_apply,lp.singleContinuousLinearMap_apply]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,Finset.sum_eq_single i]
    · rw [lp.single_apply_self]
      rfl
    · intro j _ hj
      rw [lp.single_apply_ne _ _ _ (Ne.symm hj)]
    · exact fun h => (h hi).elim
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj => lp.single_apply_ne _ _ _ (fun h : i=j => hi (h.symm ▸ hj))

theorem finiteBlocks_compact [DecidableEq I] [∀ i, FiniteDimensional ℂ (E i)]
    (T : ∀ i, E i →L[ℂ] E i) (S : Finset I) : IsCompactOperator (finiteBlocks T S) := by
  change finiteBlocks T S ∈ compactOperator (RingHom.id ℂ) _ _
  apply Submodule.sum_mem
  intro i _
  have : ProperSpace (E i) := FiniteDimensional.proper ℂ _
  exact ((isCompactOperator_of_locallyCompactSpace_dom (T i)).comp_clm
    (lp.evalCLM ℂ E 2 i)).clm_comp (lp.singleContinuousLinearMap ℂ E 2 i)

theorem norm_fromBlocks_sub_finiteBlocks_le [DecidableEq I]
    (T : ∀ i, E i →L[ℂ] E i) (M : ℝ) (hM : 0≤M) (hT : ∀ i, ‖T i‖≤M)
    (S : Finset I) (C : ℝ) (hC : 0≤C) (ht : ∀ i ∉ S, ‖T i‖≤C) :
    ‖fromBlocks T M hM hT-finiteBlocks T S‖≤C := by
  apply opNorm_le_bound _ hC
  intro x
  have hp (i : I) : ‖((fromBlocks T M hM hT-finiteBlocks T S) x) i‖≤C*‖x i‖ := by
    change ‖fromBlocks T M hM hT x i-finiteBlocks T S x i‖≤_
    rw [fromBlocks_apply,finiteBlocks_apply]
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi,sub_self,norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
    · rw [ite_eq_right hi,sub_zero]
      exact (T i).le_of_opNorm_le (ht i hi) _
  refine lp.norm_le_of_forall_sum_le (p:=2) (by norm_num) (mul_nonneg hC (norm_nonneg _)) fun s => ?_
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  exact (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hp i) 2)).trans (sum_sq_mul_norm C x s)

theorem fromBlocks_compact [∀ i, FiniteDimensional ℂ (E i)] (T : ∀ i, E i →L[ℂ] E i) (M : ℝ)
    (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M) (ht : Tendsto (fun i => ‖T i‖) cofinite (𝓝 0)) :
    IsCompactOperator (fromBlocks T M hM hT) := by
  classical
  let _ : ∀ i : I, CompleteSpace (E i) := fun i => FiniteDimensional.complete ℂ (E i)
  apply isClosed_setOfPred_isCompactOperator.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let C := ε/2
  have hC : 0 < C := half_pos hε
  have hfin : {i | ¬‖T i‖ < C}.Finite := Filter.eventually_cofinite.mp
    ((tendsto_nhds.mp ht) (Iio C) isOpen_Iio hC)
  let S := hfin.toFinset
  refine ⟨finiteBlocks T S,finiteBlocks_compact T S,?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_fromBlocks_sub_finiteBlocks_le T M hM hT S C hC.le (fun i hi => ?_))
    (half_lt_self hε)
  exact (not_not.mp (fun h => hi (hfin.mem_toFinset.mpr h))).le

end HilbertSum

end Bost.Amenable.HigsonKasparov
