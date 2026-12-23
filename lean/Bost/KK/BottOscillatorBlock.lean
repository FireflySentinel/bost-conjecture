module

public import Bost.KK.BottOscillatorAlgebra
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

namespace Bost.KK.BottOscillator

open BottClifford

variable (𝕜 : Type) [RCLike 𝕜]

abbrev Level := Fin 8 → ℕ

def energy (n : Level) : ℝ := 2 * ∑ i, (n i : ℝ)

theorem energy_nonneg (n : Level) : 0 ≤ energy n := by unfold energy; positivity

def weight (n : Level) (i : Fin 8) : 𝕜 := (Real.sqrt (2*n i) : ℝ)

theorem weight_real (n : Level) (i : Fin 8) : star (weight 𝕜 n i) = weight 𝕜 n i := by
  simp [weight,RCLike.star_def]

theorem weight_mul_self (n : Level) (i : Fin 8) : weight 𝕜 n i * weight 𝕜 n i = ((2*n i : ℝ) : 𝕜) := by
  rw [weight,← RCLike.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]

theorem sum_sq_of_anticomm {R ι : Type*} [Ring R] (T : ι → R)
    (hT : ∀ i j, i ≠ j → T i * T j = -(T j * T i)) (s : Finset ι) :
    (∑ i ∈ s, T i)*(∑ i ∈ s, T i) = ∑ i ∈ s, T i*T i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have hc : T a*(∑ i ∈ s,T i)+(∑ i ∈ s,T i)*T a=0 := by
      rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hT a i (fun h => ha (h.symm ▸ hi)),neg_add_cancel]
    calc
      _ = T a*T a + (∑ i ∈ s,T i)*(∑ i ∈ s,T i) +
        (T a*(∑ i ∈ s,T i)+(∑ i ∈ s,T i)*T a) := by noncomm_ring
      _ = _ := by rw [hc,add_zero,ih]

def blockMat (n : Level) : PairMat 𝕜 := ∑ i, weight 𝕜 n i • X 𝕜 i

theorem blockMat_square (n : Level) : blockMat 𝕜 n * blockMat 𝕜 n = (energy n : 𝕜) • 1 := by
  rw [blockMat, sum_sq_of_anticomm _ (fun i j hij => by
    rw [smul_mul_smul_comm,smul_mul_smul_comm,X_anticomm 𝕜 hij,smul_neg,mul_comm (weight 𝕜 n i)])]
  simp only [smul_mul_smul_comm,X_square,weight_mul_self,← Finset.sum_smul]
  congr 1
  unfold energy
  push_cast
  rw [Finset.mul_sum]

theorem blockMat_star (n : Level) : star (blockMat 𝕜 n) = blockMat 𝕜 n := by
  simp [blockMat,star_sum,star_smul,weight_real,X_star]

def matrixCLM : PairMat 𝕜 ≃⋆ₐ[𝕜] (SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜) := Matrix.toEuclideanCLM

def Xop (i : Fin 8) : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 := (matrixCLM 𝕜) (X 𝕜 i)
def Jop (i : Fin 8) : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 := (matrixCLM 𝕜) (J 𝕜 i)
def Pop : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 := (matrixCLM 𝕜) (P 𝕜)

def rawBlock (n : Level) : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 := (matrixCLM 𝕜) (blockMat 𝕜 n)

theorem rawBlock_eq (n : Level) : rawBlock 𝕜 n = ∑ i, weight 𝕜 n i • Xop 𝕜 i := by
  simp [rawBlock,blockMat,Xop,map_sum,map_smul]

theorem rawBlock_square (n : Level) : rawBlock 𝕜 n * rawBlock 𝕜 n = (energy n : 𝕜) • 1 := by
  rw [rawBlock,← map_mul (matrixCLM 𝕜),blockMat_square,map_smul,map_one]

theorem rawBlock_selfAdjoint (n : Level) (x y : SpinSpace 𝕜) :
    ⟪rawBlock 𝕜 n x,y⟫_𝕜 = ⟪x,rawBlock 𝕜 n y⟫_𝕜 := by
  have h : star (rawBlock 𝕜 n) = rawBlock 𝕜 n := by rw [rawBlock,← map_star (matrixCLM 𝕜),blockMat_star]
  rw [← h,star_eq_adjoint,adjoint_inner_left,← star_eq_adjoint,h]

theorem Jop_Xop_other {i j : Fin 8} (h : i ≠ j) : Commute (Jop 𝕜 i) (Xop 𝕜 j) := by
  exact (J_X_other 𝕜 h).map (matrixCLM 𝕜)

theorem Pop_Jop (i : Fin 8) : Commute (Pop 𝕜) (Jop 𝕜 i) := (P_J 𝕜 i).map (matrixCLM 𝕜)

theorem Pop_Xop (i : Fin 8) : Pop 𝕜 * Xop 𝕜 i = -(Xop 𝕜 i * Pop 𝕜) := by
  rw [Pop,Xop,← map_mul (matrixCLM 𝕜),P_X,map_neg,map_mul]

def Block (n : Level) : Submodule 𝕜 (SpinSpace 𝕜) where
  carrier := {x | ∀ i, n i=0 → Jop 𝕜 i x=x}
  zero_mem' := by simp
  add_mem' hx hy := fun i hi => by rw [map_add,hx i hi,hy i hi]
  smul_mem' a x hx := fun i hi => by rw [map_smul,hx i hi]

theorem rawBlock_preserves (n : Level) (x : SpinSpace 𝕜) (hx : x ∈ Block 𝕜 n) : rawBlock 𝕜 n x ∈ Block 𝕜 n := by
  intro j hj
  rw [rawBlock_eq]
  simp only [sum_apply,smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : j=i
  · subst i; simp [weight,hj]
  · have he := congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T x) (Jop_Xop_other 𝕜 h).eq
    change Jop 𝕜 j (Xop 𝕜 i x) = Xop 𝕜 i (Jop 𝕜 j x) at he
    rw [he,hx j hj]

def blockOperator (n : Level) : Block 𝕜 n →L[𝕜] Block 𝕜 n :=
  ((rawBlock 𝕜 n).toLinearMap.restrict (rawBlock_preserves 𝕜 n)).toContinuousLinearMap

@[simp] theorem blockOperator_val (n : Level) (x : Block 𝕜 n) : (blockOperator 𝕜 n x).val = rawBlock 𝕜 n x.val := rfl

theorem blockOperator_selfAdjoint (n : Level) (x y : Block 𝕜 n) :
    ⟪blockOperator 𝕜 n x,y⟫_𝕜 = ⟪x,blockOperator 𝕜 n y⟫_𝕜 := rawBlock_selfAdjoint 𝕜 n x.val y.val

theorem blockOperator_square (n : Level) (x : Block 𝕜 n) :
    blockOperator 𝕜 n (blockOperator 𝕜 n x) = (energy n : 𝕜) • x :=
  Subtype.ext (congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T x.val) (rawBlock_square 𝕜 n))

theorem blockOperator_norm_sq (n : Level) (x : Block 𝕜 n) : ‖blockOperator 𝕜 n x‖^2 = energy n * ‖x‖^2 := by
  have h := blockOperator_selfAdjoint 𝕜 n x (blockOperator 𝕜 n x)
  rw [blockOperator_square] at h
  have hr : ⟪x, (energy n : 𝕜) • x⟫_𝕜 = (energy n : 𝕜) * ⟪x,x⟫_𝕜 := inner_smul_right x x (energy n : 𝕜)
  rw [hr,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  exact RCLike.ofReal_injective (by push_cast; exact h)

theorem Pop_preserves (n : Level) (x : SpinSpace 𝕜) (hx : x ∈ Block 𝕜 n) : Pop 𝕜 x ∈ Block 𝕜 n := by
  intro j hj
  have he := congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T x) (Pop_Jop 𝕜 j).symm.eq
  change Jop 𝕜 j (Pop 𝕜 x) = Pop 𝕜 (Jop 𝕜 j x) at he
  rw [he,hx j hj]

def blockParity (n : Level) : Block 𝕜 n →L[𝕜] Block 𝕜 n :=
  ((Pop 𝕜).toLinearMap.restrict (Pop_preserves 𝕜 n)).toContinuousLinearMap

theorem blockParity_square (n : Level) (x : Block 𝕜 n) : blockParity 𝕜 n (blockParity 𝕜 n x) = x := by
  apply Subtype.ext
  change Pop 𝕜 (Pop 𝕜 x.val) = x.val
  have he : Pop 𝕜 * Pop 𝕜 = 1 := by rw [Pop,← map_mul (matrixCLM 𝕜),P_square,map_one]
  exact congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T x.val) he

theorem blockParity_selfAdjoint (n : Level) (x y : Block 𝕜 n) :
    ⟪blockParity 𝕜 n x,y⟫_𝕜 = ⟪x,blockParity 𝕜 n y⟫_𝕜 := by
  change ⟪Pop 𝕜 x.val,y.val⟫_𝕜 = ⟪x.val,Pop 𝕜 y.val⟫_𝕜
  have he : star (Pop 𝕜) = Pop 𝕜 := by rw [Pop,← map_star (matrixCLM 𝕜),P_star]
  rw [← he,star_eq_adjoint,adjoint_inner_left,← star_eq_adjoint,he]

theorem blockParity_norm (n : Level) (x : Block 𝕜 n) : ‖blockParity 𝕜 n x‖ = ‖x‖ := by
  have h := blockParity_selfAdjoint 𝕜 n x (blockParity 𝕜 n x)
  rw [blockParity_square,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_injective (by push_cast; exact h))

theorem blockParity_odd (n : Level) (x : Block 𝕜 n) :
    blockParity 𝕜 n (blockOperator 𝕜 n x) = -blockOperator 𝕜 n (blockParity 𝕜 n x) := by
  apply Subtype.ext
  change Pop 𝕜 (rawBlock 𝕜 n x.val) = -rawBlock 𝕜 n (Pop 𝕜 x.val)
  have hM : P 𝕜 * blockMat 𝕜 n = -(blockMat 𝕜 n * P 𝕜) := by
    rw [blockMat,Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_smul,Matrix.smul_mul,P_X,smul_neg]
  have he : Pop 𝕜 * rawBlock 𝕜 n = -(rawBlock 𝕜 n * Pop 𝕜) := by
    simpa [Pop,rawBlock,map_mul,map_neg] using congrArg (matrixCLM 𝕜) hM
  exact congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T x.val) he

end Bost.KK.BottOscillator
