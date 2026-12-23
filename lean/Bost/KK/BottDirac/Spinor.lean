module

public import Bost.KK.BottDirac.RealForm
public import Bost.KK.BottClifford
public import Bost.KK.BottDirac.SpinMatrix

@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
open ContinuousLinearMap Bost.KK.BottClifford

namespace Bost.KK.BottDirac

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type) [RCLike 𝕜]

abbrev HS := PiLp 2 (fun _ : Spin => EucL2 𝕜)
abbrev Op := EucL2 𝕜 →L[𝕜] EucL2 𝕜
abbrev SOp := HS 𝕜 →L[𝕜] HS 𝕜

def tensorMat (A : Bost.KK.BottClifford.Mat 𝕜) (T : Op 𝕜) : SOp 𝕜 := opMatrix (fun i j => A i j • T)

theorem tensorMat_apply (A : Bost.KK.BottClifford.Mat 𝕜) (T : Op 𝕜) (x : HS 𝕜) (i : Spin) :
    tensorMat 𝕜 A T x i = ∑ j, A i j • T (x j) := by simp [tensorMat,opMatrix_apply]

theorem tensorMat_mul (A B : Bost.KK.BottClifford.Mat 𝕜) (T S : Op 𝕜) :
    tensorMat 𝕜 A T * tensorMat 𝕜 B S = tensorMat 𝕜 (A*B) (T*S) := by
  rw [tensorMat,tensorMat,← opMatrix_mul,tensorMat]
  congr 1
  funext i j
  simp [Matrix.mul_apply,smul_smul]
  calc
    ∑ k, (B k j*A i k) • (T*S) = ∑ k, (A i k*B k j) • (T*S) := Finset.sum_congr rfl (fun k _ => by rw [mul_comm (B k j)])
    _ = _ := (Finset.sum_smul (f := fun k : Spin => A i k*B k j) (s := Finset.univ) (x := T*S)).symm

theorem tensorMat_neg_left (A : Bost.KK.BottClifford.Mat 𝕜) (T : Op 𝕜) : tensorMat 𝕜 (-A) T = -tensorMat 𝕜 A T := by
  ext1 x; apply PiLp.ext; intro i
  simp [tensorMat_apply,neg_smul,Finset.sum_neg_distrib]

theorem tensorMat_neg_right (A : Bost.KK.BottClifford.Mat 𝕜) (T : Op 𝕜) : tensorMat 𝕜 A (-T) = -tensorMat 𝕜 A T := by
  ext1 x; apply PiLp.ext; intro i
  simp [tensorMat_apply,Finset.sum_neg_distrib]

theorem tensorMat_sub_right (A : Bost.KK.BottClifford.Mat 𝕜) (T S : Op 𝕜) : tensorMat 𝕜 A (T-S) = tensorMat 𝕜 A T-tensorMat 𝕜 A S := by
  ext1 x; apply PiLp.ext; intro i
  simp [tensorMat_apply,smul_sub,Finset.sum_sub_distrib]

theorem tensorMat_star (A : Bost.KK.BottClifford.Mat 𝕜) (T : Op 𝕜) : star (tensorMat 𝕜 A T) = tensorMat 𝕜 (star A) (star T) := by
  rw [tensorMat,opMatrix_star,tensorMat]
  congr 1
  funext i j
  simp [Matrix.star_apply,star_smul]

theorem tensorMat_one_apply (T : Op 𝕜) (x : HS 𝕜) (i : Spin) : tensorMat 𝕜 1 T x i = T (x i) := by
  rw [tensorMat_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem tensorMat_one : tensorMat 𝕜 1 1 = 1 := by ext1 x; apply PiLp.ext; intro i; simp [tensorMat_one_apply]

def spinInject (i : Spin) : EucL2 𝕜 →L[𝕜] HS 𝕜 :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Spin => EucL2 𝕜)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => if i = j then 1 else 0)

theorem spinInject_apply (i j : Spin) (x : EucL2 𝕜) : spinInject 𝕜 i x j = if i=j then x else 0 := by
  simp [spinInject]
  split <;> simp_all

def spinBlock (A : Bost.KK.BottClifford.Mat 𝕜) (T : Op 𝕜) (i j : Spin) : SOp 𝕜 :=
  (spinInject 𝕜 i).comp ((A i j • T).comp (PiLp.proj 2 (fun _ : Spin => EucL2 𝕜) j))

theorem spinBlock_apply (A : Bost.KK.BottClifford.Mat 𝕜) (T : Op 𝕜) (i j k : Spin) (x : HS 𝕜) :
    spinBlock 𝕜 A T i j x k = if i=k then A i j • T (x j) else 0 := by
  change spinInject 𝕜 i ((A i j • T) (x j)) k = _
  rw [spinInject_apply,smul_apply]

theorem spinBlock_compact (A : Bost.KK.BottClifford.Mat 𝕜) {T : Op 𝕜} (hT : IsCompactOperator T) (i j : Spin) :
    IsCompactOperator (spinBlock 𝕜 A T i j) := by
  change IsCompactOperator (fun x => spinInject 𝕜 i ((A i j • T) ((PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Spin => EucL2 𝕜) j) x)))
  exact ((hT.smul (A i j)).comp_clm (PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Spin => EucL2 𝕜) j)).clm_comp (spinInject 𝕜 i)

theorem tensorMat_eq_blockSum (A : Bost.KK.BottClifford.Mat 𝕜) (T : Op 𝕜) : tensorMat 𝕜 A T = ∑ i, ∑ j, spinBlock 𝕜 A T i j := by
  ext1 x
  apply PiLp.ext
  intro k
  rw [tensorMat_apply]
  simp only [sum_apply]
  change ∑ j, A k j • T (x j) = (PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Spin => EucL2 𝕜) k) (∑ i, ∑ j, spinBlock 𝕜 A T i j x)
  simp only [map_sum]
  change _ = ∑ i, ∑ j, spinBlock 𝕜 A T i j x k
  simp_rw [spinBlock_apply]
  symm
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem tensorMat_compact (A : Bost.KK.BottClifford.Mat 𝕜) {T : Op 𝕜} (hT : IsCompactOperator T) : IsCompactOperator (tensorMat 𝕜 A T) := by
  rw [tensorMat_eq_blockSum]
  change _ ∈ compactOperator (RingHom.id 𝕜) (HS 𝕜) (HS 𝕜)
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => spinBlock_compact 𝕜 A hT i j

def gamma : SOp 𝕜 := tensorMat 𝕜 (BottMatrix.parity 𝕜) 1

def Fterm (j : Fin 8) : SOp 𝕜 := tensorMat 𝕜 (D 𝕜 j) (coord 𝕜 j)
def F : SOp 𝕜 := ∑ j, Fterm 𝕜 j

def Q (a : ℝ) (ha : 0 < a) : SOp 𝕜 := tensorMat 𝕜 1 (qCoord 𝕜 a ha)
def R (a : ℝ) (ha : 0 < a) : SOp 𝕜 := ∑ j, tensorMat 𝕜 (D 𝕜 j) (rCoord 𝕜 a ha j)

def rep (f : Euc →ᵇ 𝕜) : SOp 𝕜 := tensorMat 𝕜 1 (mulOp f)

theorem gamma_star : star (gamma 𝕜) = gamma 𝕜 := by simp [gamma,tensorMat_star,BottMatrix.parity_star]
theorem gamma_square : gamma 𝕜 * gamma 𝕜 = 1 := by simp [gamma,tensorMat_mul,BottMatrix.parity_square,tensorMat_one]

theorem F_star : star (F 𝕜) = F 𝕜 := by
  unfold F
  change (ContinuousLinearMap.adjoint (∑ j, Fterm 𝕜 j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← ContinuousLinearMap.star_eq_adjoint]
  simp [Fterm,tensorMat_star,D_star,coord_star,tensorMat_neg_left,tensorMat_neg_right]

theorem parity_D (j : Fin 8) : BottMatrix.parity 𝕜 * D 𝕜 j = -(D 𝕜 j * BottMatrix.parity 𝕜) := by
  rw [D,← mul_assoc,BottMatrix.parity_square,one_mul,mul_assoc,C_parity,mul_neg,neg_neg,← mul_assoc,BottMatrix.parity_square,one_mul]

theorem gamma_F : gamma 𝕜 * F 𝕜 = -(F 𝕜 * gamma 𝕜) := by
  simp [F,Fterm,gamma,Finset.mul_sum,Finset.sum_mul,tensorMat_mul,parity_D,tensorMat_neg_left,Finset.sum_neg_distrib]

theorem rep_gamma (f : Euc →ᵇ 𝕜) : Commute (rep 𝕜 f) (gamma 𝕜) := by
  change rep 𝕜 f * gamma 𝕜 = gamma 𝕜 * rep 𝕜 f
  simp [rep,gamma,tensorMat_mul]

theorem Fterm_anticomm {i j : Fin 8} (h : i ≠ j) : Fterm 𝕜 i * Fterm 𝕜 j = -(Fterm 𝕜 j * Fterm 𝕜 i) := by
  simp [Fterm,tensorMat_mul,D_anticomm 𝕜 h,(coord_commute 𝕜 i j).eq,tensorMat_neg_left]

theorem Fterm_square (i : Fin 8) : Fterm 𝕜 i * Fterm 𝕜 i = -tensorMat 𝕜 1 (coord 𝕜 i * coord 𝕜 i) := by
  simp [Fterm,tensorMat_mul,D_square,tensorMat_neg_left]

theorem sum_square_of_anticommute {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Ring A] [Module 𝕜 A] (T : ι → A) (hT : ∀ i j, i≠j → T i*T j= -(T j*T i)) :
    (∑ i,T i)*(∑ i,T i)=∑ i,T i*T i := by
  suffices h : (2:𝕜) • ((∑ i,T i)*(∑ i,T i)) = (2:𝕜) • ∑ i,T i*T i by
    simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (2:𝕜) ≠ 0),one_smul] using
      congrArg (fun a : A => (2:𝕜)⁻¹ • a) h
  have h₂ (a : A) : (2:𝕜) • a=a+a := two_smul 𝕜 a
  rw [h₂,h₂]
  simp only [Finset.sum_mul,Finset.mul_sum]
  nth_rw 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib,Finset.sum_eq_single i]
  · intro j _ hj
    rw [hT i j hj.symm,add_neg_cancel]
  · simp

theorem F_square : F 𝕜 * F 𝕜 = ∑ i, Fterm 𝕜 i * Fterm 𝕜 i :=
  sum_square_of_anticommute 𝕜 (Fterm 𝕜) (fun _ _ h => Fterm_anticomm 𝕜 h)

theorem F_defect : 1-F 𝕜 * F 𝕜 = Q 𝕜 1 zero_lt_one := by
  rw [F_square,Q,← coord_square_sum]
  ext1 x; apply PiLp.ext; intro i
  simp [Fterm_square,tensorMat_one_apply,sub_eq_add_neg]

def repHom : (Euc →ᵇ 𝕜) →⋆ₐ[𝕜] SOp 𝕜 where
  toFun := rep 𝕜
  map_one' := by simp [rep,mulOp_one,tensorMat_one]
  map_zero' := by ext1 x; apply PiLp.ext; intro i; simp [rep,tensorMat_one_apply,show mulOp (0 : Euc →ᵇ 𝕜) = 0 by exact map_zero mulOpCLM]
  map_add' f g := by ext1 x; apply PiLp.ext; intro i; simp [rep,tensorMat_one_apply,mulOp_add]
  map_mul' f g := by simp [rep,mulOp_mul,tensorMat_mul]
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    ext1 x; apply PiLp.ext; intro i
    simp [rep,tensorMat_one_apply,mulOp_smul,mulOp_one]
  map_star' f := by simp [rep,mulOp_star,tensorMat_star]

end Bost.KK.BottDirac
