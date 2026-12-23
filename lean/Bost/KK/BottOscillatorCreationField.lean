module
public import Bost.KK.BottOscillatorField
public import Bost.KK.BottOscillatorGrading
public import Bost.KK.BottConnection
@[expose] public section
noncomputable section
open scoped Kronecker BoundedContinuousFunction InnerProductSpace Matrix.Norms.L2Operator
open ContinuousLinearMap
namespace Bost.KK.BottOscillator
open BottClifford BottMatrix BottDirac BottConnection
variable (𝕜 : Type) [RCLike 𝕜]

theorem conjMat_parity : conjMat 𝕜 (parity 𝕜) = parity 𝕜 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> by_cases h : a=b <;>
    simp [conjMat,parity,Matrix.compRingEquiv_apply,h]

theorem actualGrading_inject (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (x : HS 𝕜) :
    actualGrading 𝕜 (inject 𝕜 v f x) =
      inject 𝕜 (Matrix.toEuclideanCLM (n:=Spin) (𝕜:=𝕜) (parity 𝕜) v) f (gamma 𝕜 x) := by
  apply PiLp.ext
  intro j
  rw [actualGrading_eq_physical,physicalGrading,opMatrix_apply,inject_apply,gamma,tensorMat_apply]
  simp only [smul_apply,one_apply_eq_self,inject_apply,P,conjMat_parity,Matrix.kroneckerMap_apply]
  change (∑ k : SpinPair, (parity 𝕜 j.1 k.1 * parity 𝕜 j.2 k.2) • (v k.2 • mulOp f (x k.1))) =
    (Matrix.toEuclideanCLM (n:=Spin) (𝕜:=𝕜) (parity 𝕜) v) j.2 • mulOp f (∑ k : Spin, parity 𝕜 j.1 k • x k)
  have hp : (Matrix.toEuclideanCLM (n:=Spin) (𝕜:=𝕜) (parity 𝕜) v) j.2 = ∑ k : Spin,parity 𝕜 j.2 k*v k := by
    rw [Matrix.ofLp_toEuclideanCLM]
    rfl
  rw [hp,Fintype.sum_prod_type,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro l _
  simp only [smul_smul]
  congr 1
  ring

def radialSpinCoeff (v : EuclideanSpace 𝕜 Spin) (b : Spin) : Euc →ᵇ 𝕜 :=
  ∑ c : Spin, v c • (∑ i : Fin 8,C 𝕜 i b c • radialCoeffBCF 𝕜 i)

theorem radialSpinCoeff_apply (v : EuclideanSpace 𝕜 Spin) (b : Spin) (x : Euc) :
    radialSpinCoeff 𝕜 v b x = Matrix.mulVec (BottRadial.bounded 𝕜 x) v.ofLp b := by
  rw [Matrix.mulVec,BottRadial.bounded,cliffLinear_sum,Finset.smul_sum]
  simp only [radialSpinCoeff,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
    radialCoeffBCF,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro c _
  change v c * (∑ i : Fin 8,C 𝕜 i b c * (radialCoeff x i : 𝕜)) =
    (∑ i : Fin 8,(((BottRadial.denom x)⁻¹:ℝ):𝕜) * (((x i:ℝ):𝕜) * C 𝕜 i b c)) * v c
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [radialCoeff,BottRadial.denom,rho,RCLike.ofReal_div,RCLike.ofReal_inv]
  ring

theorem radialFieldCoeff_diag (j k : SpinPair) :
    radialFieldCoeff 𝕜 j k = (1:BottClifford.Mat 𝕜) j.1 k.1 • (∑ i : Fin 8,C 𝕜 i j.2 k.2 • radialCoeffBCF 𝕜 i) := by
  simp only [radialFieldCoeff,X,Matrix.kroneckerMap_apply,Finset.smul_sum,mul_smul]

theorem radialActual_inject_apply (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) (x : HS 𝕜) (j : SpinPair) :
    radialActual 𝕜 (inject 𝕜 v f x) j = mulOp (radialSpinCoeff 𝕜 v j.2*f) (x j.1) := by
  rw [radialActual_eq_field,opMatrix_apply,Fintype.sum_prod_type]
  simp_rw [inject_apply,radialFieldCoeff_diag,mulOp_smul,smul_apply]
  rw [Finset.sum_eq_single j.1]
  · simp only [Matrix.one_apply_eq,one_smul]
    rw [radialSpinCoeff,mulOp_mul]
    change (∑ c : Spin, mulOp (∑ i : Fin 8, C 𝕜 i j.2 c • radialCoeffBCF 𝕜 i) (v c • mulOp f (x j.1))) =
      mulOpCLM (∑ c : Spin, v c • (∑ i : Fin 8,C 𝕜 i j.2 c • radialCoeffBCF 𝕜 i)) (mulOp f (x j.1))
    rw [map_sum,sum_apply]
    apply Finset.sum_congr rfl
    intro c _
    change mulOp (∑ i : Fin 8,C 𝕜 i j.2 c • radialCoeffBCF 𝕜 i) (v c • mulOp f (x j.1)) =
      mulOp (v c • (∑ i : Fin 8,C 𝕜 i j.2 c • radialCoeffBCF 𝕜 i)) (mulOp f (x j.1))
    rw [mulOp_smul,smul_apply,map_smul]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem radialActual_inject (v : EuclideanSpace 𝕜 Spin) (f : Euc →ᵇ 𝕜) :
    (radialActual 𝕜).comp (inject 𝕜 v f) =
      ∑ b : Spin, inject 𝕜 (EuclideanSpace.single b 1) (radialSpinCoeff 𝕜 v b*f) := by
  ext1 x
  apply PiLp.ext
  intro j
  rw [comp_apply,radialActual_inject_apply,sum_apply]
  let pr : ActualSpace 𝕜 →L[𝕜] EuclideanL2 𝕜 := PiLp.proj 2 (fun _ : SpinPair => EuclideanL2 𝕜) j
  change _ = pr (∑ b : Spin, inject 𝕜 (EuclideanSpace.single b 1) (radialSpinCoeff 𝕜 v b*f) x)
  rw [map_sum,Finset.sum_eq_single j.2]
  · change _ = inject 𝕜 (EuclideanSpace.single j.2 1) (radialSpinCoeff 𝕜 v j.2*f) x j
    rw [inject_apply]
    simp
  · intro b _ hb
    change inject 𝕜 (EuclideanSpace.single b 1) (radialSpinCoeff 𝕜 v b*f) x j = 0
    rw [inject_apply]
    simp [Ne.symm hb]
  · simp

end Bost.KK.BottOscillator
