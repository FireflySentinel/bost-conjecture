module

public import Bost.KK.BottOscillatorBlock
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace
open ContinuousLinearMap Set

namespace Bost.KK.BottOscillator

variable (𝕜 : Type) [RCLike 𝕜]

abbrev OscillatorSpace := lp (fun n : Level => Block 𝕜 n) 2

def blockLift (T : ∀ n : Level, Block 𝕜 n →L[𝕜] Block 𝕜 n) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ n x, ‖T n x‖ ≤ M * ‖x‖) : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => T n (x n),
        memℓp_gen' (C := (M*‖x‖)^2) fun s => by
          have h2 : ((2:ℝ≥0∞).toReal) = 2 := by norm_num
          simp only [h2,Real.rpow_two]
          have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
          simp only [h2,Real.rpow_two] at h
          calc
            ∑ i ∈ s, ‖T i (x i)‖^2 ≤ ∑ i ∈ s, (M*‖x i‖)^2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hT i (x i)) 2
            _ = M^2 * ∑ i ∈ s, ‖x i‖^2 := by simp only [mul_pow,Finset.mul_sum]
            _ ≤ (M*‖x‖)^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h (sq_nonneg _)⟩
      map_add' x y := lp.ext (funext fun n => map_add (T n) (x n) (y n))
      map_smul' a x := lp.ext (funext fun n => map_smul (T n) a (x n)) }
    M (fun x => by
      refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (mul_nonneg hM (norm_nonneg _)) fun s => ?_
      have h2 : ((2:ℝ≥0∞).toReal) = 2 := by norm_num
      have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
      simp only [h2,Real.rpow_two,LinearMap.coe_mk,AddHom.coe_mk] at h ⊢
      calc
        ∑ i ∈ s, ‖T i (x i)‖^2 ≤ ∑ i ∈ s, (M*‖x i‖)^2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hT i (x i)) 2
        _ = M^2 * ∑ i ∈ s, ‖x i‖^2 := by simp only [mul_pow,Finset.mul_sum]
        _ ≤ (M*‖x‖)^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h (sq_nonneg _))

@[simp] theorem blockLift_apply (T : ∀ n : Level, Block 𝕜 n →L[𝕜] Block 𝕜 n) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ n x, ‖T n x‖ ≤ M * ‖x‖) (x : OscillatorSpace 𝕜) (n : Level) :
    blockLift 𝕜 T M hM hT x n = T n (x n) := rfl

theorem blockLift_norm (T : ∀ n : Level, Block 𝕜 n →L[𝕜] Block 𝕜 n) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ n x, ‖T n x‖ ≤ M * ‖x‖) : ‖blockLift 𝕜 T M hM hT‖ ≤ M := LinearMap.mkContinuous_norm_le _ hM _

theorem blockLift_selfAdjoint (T : ∀ n : Level, Block 𝕜 n →L[𝕜] Block 𝕜 n) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ n x, ‖T n x‖ ≤ M * ‖x‖) (hs : ∀ n x y, ⟪T n x,y⟫_𝕜=⟪x,T n y⟫_𝕜)
    (x y : OscillatorSpace 𝕜) : ⟪blockLift 𝕜 T M hM hT x,y⟫_𝕜 = ⟪x,blockLift 𝕜 T M hM hT y⟫_𝕜 := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun n => hs n _ _

def clipLift (T : ∀ n : Level, Block 𝕜 n →L[𝕜] Block 𝕜 n) (S : Finset Level) : OscillatorSpace 𝕜 →L[𝕜] OscillatorSpace 𝕜 :=
  ∑ n ∈ S, (lp.singleContinuousLinearMap 𝕜 (fun n : Level => Block 𝕜 n) 2 n).comp
    ((T n).comp (lp.evalCLM 𝕜 (fun n : Level => Block 𝕜 n) 2 n))

theorem clipLift_compact (T : ∀ n : Level, Block 𝕜 n →L[𝕜] Block 𝕜 n) (S : Finset Level) :
    IsCompactOperator (clipLift 𝕜 T S) := by
  change clipLift 𝕜 T S ∈ compactOperator (RingHom.id 𝕜) _ _
  apply Submodule.sum_mem
  intro n _
  have : ProperSpace (Block 𝕜 n) := FiniteDimensional.proper 𝕜 _
  exact ((isCompactOperator_of_locallyCompactSpace_dom (T n)).comp_clm
    (lp.evalCLM 𝕜 (fun n : Level => Block 𝕜 n) 2 n)).clm_comp
    (lp.singleContinuousLinearMap 𝕜 (fun n : Level => Block 𝕜 n) 2 n)

theorem clipLift_apply (T : ∀ n : Level, Block 𝕜 n →L[𝕜] Block 𝕜 n) (S : Finset Level)
    (x : OscillatorSpace 𝕜) (n : Level) : clipLift 𝕜 T S x n = if n ∈ S then T n (x n) else 0 := by
  classical
  simp only [clipLift,sum_apply,lp.coeFn_sum,Finset.sum_apply,comp_apply,lp.singleContinuousLinearMap_apply]
  by_cases hn : n ∈ S
  · rw [ite_eq_left hn,Finset.sum_eq_single n]
    · rw [lp.single_apply_self]
      rfl
    · intro j hj hnen
      rw [lp.single_apply_ne _ _ _ (Ne.symm hnen)]
    · exact fun h => False.elim (h hn)
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro j hj
    exact lp.single_apply_ne _ _ _ (fun h : n=j => hn (h.symm ▸ hj))

theorem blockLift_compact (T : ∀ n : Level, Block 𝕜 n →L[𝕜] Block 𝕜 n) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ n x, ‖T n x‖ ≤ M * ‖x‖)
    (htail : ∀ ε > 0, ∃ S : Finset Level, ∀ n ∉ S, ∀ x, ‖T n x‖ ≤ ε * ‖x‖) :
    IsCompactOperator (blockLift 𝕜 T M hM hT) := by
  classical
  apply isClosed_setOfPred_isCompactOperator.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨S,hS⟩ := htail (ε/2) (half_pos hε)
  refine ⟨clipLift 𝕜 T S,clipLift_compact 𝕜 T S,?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_) (half_lt_self hε)
  have hpt (n : Level) : ‖((blockLift 𝕜 T M hM hT - clipLift 𝕜 T S) x) n‖ ≤ ε/2 * ‖x n‖ := by
    change ‖blockLift 𝕜 T M hM hT x n-clipLift 𝕜 T S x n‖ ≤ _
    rw [blockLift_apply,clipLift_apply]
    split_ifs with hn
    · rw [sub_self,norm_zero]; positivity
    · rw [sub_zero]; exact hS n hn (x n)
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity) fun t => ?_
  have h2 : ((2:ℝ≥0∞).toReal) = 2 := by norm_num
  simp only [h2,Real.rpow_two]
  calc
    ∑ n ∈ t, ‖((blockLift 𝕜 T M hM hT - clipLift 𝕜 T S) x) n‖^2 ≤ ∑ n ∈ t, (ε/2*‖x n‖)^2 :=
      Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hpt n) 2
    _ = (ε/2)^2 * (∑ n ∈ t, ‖x n‖^2) := by simp only [mul_pow,Finset.mul_sum]
    _ ≤ (ε/2*‖x‖)^2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [h2,Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x t

theorem energy_finite (A : ℝ) : {n : Level | energy n ≤ A}.Finite := by
  let k : ℕ := ⌈max 0 A⌉₊
  have hfin : (Set.univ : Set (Fin 8 → Fin (k+1))).Finite := finite_univ
  refine (hfin.image (fun v j => (v j).val)).subset ?_
  intro n hn
  have H (j : Fin 8) : n j ≤ k := by
    have h : (n j:ℝ) ≤ ∑ l : Fin 8, (n l:ℝ) := Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    have hA : 2*∑ l : Fin 8, (n l:ℝ) ≤ A := hn
    have hk : A ≤ (k:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have hn' : (n j:ℝ) ≤ (k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (n j)]
    exact_mod_cast hn'
  exact ⟨fun j => ⟨n j,Nat.lt_succ_of_le (H j)⟩,mem_univ _,rfl⟩

end Bost.KK.BottOscillator
