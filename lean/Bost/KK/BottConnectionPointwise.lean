module

public import Bost.KK.BottOscillatorPointwise
public import Bost.KK.BottConnectionLinear
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public noncomputable section

open Matrix ContinuousLinearMap
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Bost.KK.BottConnection

open BottClifford BottOscillator BottMatrix

variable (𝕜 : Type) [RCLike 𝕜]

set_option backward.isDefEq.respectTransparency false

def spinTensor (u w : EuclideanSpace 𝕜 Spin) : SpinSpace 𝕜 :=
  WithLp.toLp 2 (fun j : SpinPair=>u j.1*w j.2)

@[simp] theorem spinTensor_apply (u w : EuclideanSpace 𝕜 Spin) (j : SpinPair) :
    spinTensor 𝕜 u w j=u j.1*w j.2 := rfl

def spinMatrixOp (A : BottClifford.Mat 𝕜) : EuclideanSpace 𝕜 Spin →L[𝕜] EuclideanSpace 𝕜 Spin :=
  (Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=Spin)) A

theorem spinMatrixOp_apply (A : BottClifford.Mat 𝕜) (u : EuclideanSpace 𝕜 Spin) (i : Spin) :
    spinMatrixOp 𝕜 A u i=∑ j : Spin,A i j*u j := by
  change ((Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=Spin)) A u).ofLp i=_
  rw [Matrix.ofLp_toEuclideanCLM]
  rfl

theorem conjMat_parity_real : conjMat 𝕜 (BottMatrix.parity 𝕜)=BottMatrix.parity 𝕜 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [conjMat,BottMatrix.parity,Matrix.compRingEquiv_apply,Matrix.one_apply]

theorem conjMat_C (i : Fin 8) : conjMat 𝕜 (C 𝕜 i)=C 𝕜 i := by
  ext ⟨j,a⟩ ⟨k,b⟩
  fin_cases j <;> fin_cases k <;>
    simp [conjMat,C,cliffLinear,Matrix.compRingEquiv_apply,BottMatrix.linear,Matrix.star_apply,
      RCLike.star_def,RCLike.conj_ofReal]

theorem conjMat_D (i : Fin 8) : conjMat 𝕜 (D 𝕜 i)=D 𝕜 i := by
  rw [D,conjMat_mul,conjMat_parity_real,conjMat_C]

theorem spinTensor_smul_left (c : 𝕜) (u w : EuclideanSpace 𝕜 Spin) :
    spinTensor 𝕜 (c•u) w=c•spinTensor 𝕜 u w := by
  ext j
  simp only [spinTensor_apply,PiLp.smul_apply,smul_eq_mul,mul_assoc]

theorem spinTensor_smul_right (c : 𝕜) (u w : EuclideanSpace 𝕜 Spin) :
    spinTensor 𝕜 u (c•w)=c•spinTensor 𝕜 u w := by
  ext j
  simp only [spinTensor_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem spinTensor_add_left (u v w : EuclideanSpace 𝕜 Spin) :
    spinTensor 𝕜 (u+v) w=spinTensor 𝕜 u w+spinTensor 𝕜 v w := by
  ext j
  simp only [spinTensor_apply,PiLp.add_apply,add_mul]

theorem norm_spinTensor (u w : EuclideanSpace 𝕜 Spin) :
    ‖spinTensor 𝕜 u w‖=‖u‖*‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  calc
    ‖spinTensor 𝕜 u w‖^2 = ∑ j : SpinPair,‖u j.1*w j.2‖^2 := EuclideanSpace.norm_sq_eq _
    _ = (∑ i : Spin,‖u i‖^2)*(∑ j : Spin,‖w j‖^2) := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul,mul_pow]
    _ = (‖u‖*‖w‖)^2 := by rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]

def spinTensorCLM (w : EuclideanSpace 𝕜 Spin) : EuclideanSpace 𝕜 Spin →L[𝕜] SpinSpace 𝕜 :=
  ({toFun := fun u=>spinTensor 𝕜 u w
    map_add' := fun u v=>spinTensor_add_left 𝕜 u v w
    map_smul' := fun c u=>spinTensor_smul_left 𝕜 c u w} :
    EuclideanSpace 𝕜 Spin →ₗ[𝕜] SpinSpace 𝕜).mkContinuous ‖w‖ (fun u=>by
      change ‖spinTensor 𝕜 u w‖ ≤ ‖w‖*‖u‖
      rw [norm_spinTensor,mul_comm])

@[simp] theorem spinTensorCLM_apply (u w : EuclideanSpace 𝕜 Spin) :
    spinTensorCLM 𝕜 w u=spinTensor 𝕜 u w := rfl

theorem spinTensor_hasLineDerivAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u : E→EuclideanSpace 𝕜 Spin} {u' w : EuclideanSpace 𝕜 Spin} {x v : E}
    (h : HasLineDerivAt ℝ u u' x v) :
    HasLineDerivAt ℝ (fun t=>spinTensor 𝕜 (u t) w) (spinTensor 𝕜 u' w) x v := by
  let T := (spinTensorCLM 𝕜 w).restrictScalars ℝ
  change HasDerivAt (fun t : ℝ=>u (x+t•v)) u' 0 at h
  change HasDerivAt (fun t : ℝ=>T (u (x+t•v))) (T u') 0
  exact T.hasFDerivAt.comp_hasDerivAt 0 h

theorem spinTensor_smul_hasLineDerivAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E→𝕜} {f' : 𝕜}
    {u : E→EuclideanSpace 𝕜 Spin} {u' w : EuclideanSpace 𝕜 Spin} {x v : E}
    (hf : HasLineDerivAt ℝ f f' x v) (hu : HasLineDerivAt ℝ u u' x v) :
    HasLineDerivAt ℝ (fun t=>f t•spinTensor 𝕜 (u t) w)
      (f x•spinTensor 𝕜 u' w+f'•spinTensor 𝕜 (u x) w) x v := by
  have h := spinTensor_hasLineDerivAt 𝕜 (w:=w) hu
  change HasDerivAt (fun t : ℝ=>f (x+t•v)) f' 0 at hf
  change HasDerivAt (fun t : ℝ=>spinTensor 𝕜 (u (x+t•v)) w) (spinTensor 𝕜 u' w) 0 at h
  change HasDerivAt (fun t : ℝ=>f (x+t•v)•spinTensor 𝕜 (u (x+t•v)) w) _ 0
  have h' := hf.smul h
  rw [show x+(0:ℝ)•v=x by simp] at h'
  exact h'

theorem spinTensor_memLp {E : Type*} [MeasurableSpace E] {μ : MeasureTheory.Measure E}
    {p : ENNReal} {u : E→EuclideanSpace 𝕜 Spin} (w : EuclideanSpace 𝕜 Spin) (hu : MeasureTheory.MemLp u p μ) :
    MeasureTheory.MemLp (fun x=>spinTensor 𝕜 (u x) w) p μ :=
  (spinTensorCLM 𝕜 w).comp_memLp' hu

theorem spinTensor_matrix (A B : BottClifford.Mat 𝕜) (u w : EuclideanSpace 𝕜 Spin) :
    matrixCLM 𝕜 (A ⊗ₖ B) (spinTensor 𝕜 u w) =
      spinTensor 𝕜 (spinMatrixOp 𝕜 A u) (spinMatrixOp 𝕜 B w) := by
  apply PiLp.ext
  rintro ⟨a,b⟩
  change ((Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=SpinPair)) (A ⊗ₖ B) (spinTensor 𝕜 u w)).ofLp (a,b)=_
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [spinTensor_apply,spinMatrixOp_apply]
  change (∑ j : SpinPair,(A ⊗ₖ B) (a,b) j*(u j.1*w j.2)) =
    (∑ i : Spin,A a i*u i)*(∑ j : Spin,B b j*w j)
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.kroneckerMap_apply]
  ring

theorem Xop_spinTensor (i : Fin 8) (u w : EuclideanSpace 𝕜 Spin) :
    Xop 𝕜 i (spinTensor 𝕜 u w)=spinTensor 𝕜 u (spinMatrixOp 𝕜 (C 𝕜 i) w) := by
  rw [Xop,X,spinTensor_matrix]
  have h : spinMatrixOp 𝕜 1 u=u := by
    unfold spinMatrixOp
    rw [map_one]
    rfl
  rw [h]

theorem Yop_spinTensor (i : Fin 8) (u w : EuclideanSpace 𝕜 Spin) (ε : 𝕜)
    (hw : betaGamma 𝕜 w=ε•w) :
    Yop 𝕜 i (spinTensor 𝕜 u w)=(-ε)•spinTensor 𝕜 (spinMatrixOp 𝕜 (D 𝕜 i) u) w := by
  rw [Yop,Y,conjMat_D,map_neg,_root_.neg_apply,spinTensor_matrix]
  have h : spinMatrixOp 𝕜 (BottMatrix.parity 𝕜) w=ε•w := hw
  rw [h,spinTensor_smul_right,neg_smul]

end Bost.KK.BottConnection
