module
public import Bost.KK.BottOscillatorRadialActual
public import Bost.KK.BottRadial
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal Kronecker BoundedContinuousFunction
open ContinuousLinearMap
namespace Bost.KK.BottOscillator
open BottClifford BottMatrix Amenable
variable (𝕜 : Type) [RCLike 𝕜]

theorem linearReal_smul (a : ℝ) (x : Fin 8→ℝ) : linearReal (a • x)=a • linearReal x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linearReal,Bott.oct,Pi.smul_apply,smul_eq_mul]

theorem cliffLinear_smul (a : ℝ) (x : Fin 8→ℝ) : cliffLinear 𝕜 (a • x)=(a:𝕜) • cliffLinear 𝕜 x := by
  have h : linear 𝕜 (a • x)=(a:𝕜) • linear 𝕜 x := by
    ext i j
    simp [linear,linearReal_smul]
  unfold cliffLinear
  rw [h,star_smul,RCLike.star_def,RCLike.conj_ofReal]
  ext ⟨i,b⟩ ⟨j,c⟩
  fin_cases i <;> fin_cases j <;> simp [Matrix.compRingEquiv_apply,RCLike.real_smul_eq_coe_mul]

theorem cliffLinear_zero : cliffLinear 𝕜 (0 : Fin 8→ℝ)=0 := by
  have h := cliffLinear_add 𝕜 (0 : Fin 8→ℝ) 0
  rw [add_zero] at h
  have he : cliffLinear 𝕜 0+0=cliffLinear 𝕜 0+cliffLinear 𝕜 0 := by simpa using h
  exact (add_left_cancel he).symm

theorem cliffLinear_sum (x : Fin 8→ℝ) : cliffLinear 𝕜 x = ∑ i, (x i:𝕜) • C 𝕜 i := by
  have he : (∑ i : Fin 8,x i • coordinate i) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [coordinate]
    · intro i _ hi
      simp [coordinate,Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  have hs (S : Finset (Fin 8)) : cliffLinear 𝕜 (∑ i∈S,x i • coordinate i) = ∑ i∈S,(x i:𝕜) • C 𝕜 i := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [cliffLinear_zero]
    | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,cliffLinear_add,cliffLinear_smul,ih]; rfl
  exact (congrArg (cliffLinear 𝕜) he).symm.trans (hs Finset.univ)

theorem radialField_matrix (x : Eu 8) : (1:BottClifford.Mat 𝕜) ⊗ₖ BottRadial.bounded 𝕜 x =
    ∑ i, (radialCoeff x i : 𝕜) • X 𝕜 i := by
  rw [BottRadial.bounded,cliffLinear_sum,Finset.smul_sum]
  ext j k
  simp only [smul_smul,Matrix.kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,X,radialCoeff]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [BottRadial.denom,rho,RCLike.ofReal_div,RCLike.ofReal_inv]
  ring

def radialFieldCoeff (j k : SpinPair) : Eu 8 →ᵇ 𝕜 := ∑ i : Fin 8,X 𝕜 i j k • radialCoeffBCF 𝕜 i

theorem radialFieldCoeff_apply (j k : SpinPair) (x : Eu 8) : radialFieldCoeff 𝕜 j k x=
    ((1:BottClifford.Mat 𝕜) ⊗ₖ BottRadial.bounded 𝕜 x) j k := by
  rw [radialField_matrix]
  simp [radialFieldCoeff,radialCoeffBCF,Matrix.sum_apply,Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.real_smul_eq_coe_mul,mul_comm]

theorem radialActual_eq_field : radialActual 𝕜 = BottDirac.opMatrix (fun j k => BottDirac.mulOp (radialFieldCoeff 𝕜 j k)) := by
  rw [radialActual]
  congr 1
  funext j k
  unfold radialFieldCoeff
  change (∑ i : Fin 8, X 𝕜 i j k • BottDirac.mulOp (radialCoeffBCF 𝕜 i)) = BottDirac.mulOpCLM (∑ i : Fin 8, X 𝕜 i j k • radialCoeffBCF 𝕜 i)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => (map_smul BottDirac.mulOpCLM _ _).symm)


theorem radialActual_star : star (radialActual 𝕜)=radialActual 𝕜 := by
  rw [radialActual_eq_field,BottDirac.opMatrix_star]
  congr 1
  funext j k
  rw [← BottDirac.mulOp_star]
  congr 1
  ext x
  rw [BoundedContinuousFunction.star_apply,radialFieldCoeff_apply,radialFieldCoeff_apply]
  have h : star ((1:BottClifford.Mat 𝕜) ⊗ₖ BottRadial.bounded 𝕜 x) =
      (1:BottClifford.Mat 𝕜) ⊗ₖ BottRadial.bounded 𝕜 x := by rw [kron_star,star_one,BottRadial.bounded_star]
  exact congrArg (fun A : PairMat 𝕜 => A j k) h

end Bost.KK.BottOscillator
