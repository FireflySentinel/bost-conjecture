module
public import Bost.KK.BottOscillatorCore
public import Bost.KK.BottDirac.Multiplication
public import Bost.KK.BottDirac.SpinMatrix
@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
open ContinuousLinearMap MeasureTheory Filter
namespace Bost.KK.BottOscillator
open Amenable
variable (𝕜 : Type) [RCLike 𝕜]

def radialCoeffBCF (i : Fin 8) : Eu 8 →ᵇ 𝕜 :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => (radialCoeff x i:𝕜),RCLike.continuous_ofReal.comp (continuous_radialCoeff i)⟩ 2 (by
    intro x y
    change dist (radialCoeff x i:𝕜) (radialCoeff y i:𝕜)≤2
    have hx : ‖(radialCoeff x i:𝕜)‖≤1 := by rw [RCLike.norm_ofReal]; exact radialCoeff_bound x i
    have hy : ‖(radialCoeff y i:𝕜)‖≤1 := by rw [RCLike.norm_ofReal]; exact radialCoeff_bound y i
    exact (dist_le_norm_add_norm _ _).trans (by linarith))

def radialActual : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜 :=
  BottDirac.opMatrix (fun j k => ∑ i : Fin 8, X 𝕜 i j k • BottDirac.mulOp (radialCoeffBCF 𝕜 i))

theorem radialActual_apply (u : ActualSpace 𝕜) (j : SpinPair) :
    radialActual 𝕜 u j = ∑ k : SpinPair, ∑ i : Fin 8, X 𝕜 i j k • BottDirac.mulOp (radialCoeffBCF 𝕜 i) (u k) := by
  rw [radialActual,BottDirac.opMatrix_apply]
  simp only [sum_apply,smul_apply]

theorem radialP_coord (x : Eu 8) (v : SpinSpace 𝕜) (j : SpinPair) :
    radialP 𝕜 x v j = ∑ k : SpinPair, ∑ i : Fin 8, X 𝕜 i j k * ((radialCoeff x i:𝕜)*v k) := by
  unfold radialP
  simp_rw [RCLike.real_smul_eq_coe_smul (K:=𝕜)]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
  have hx (i : Fin 8) : Xop 𝕜 i v j = ∑ k : SpinPair, X 𝕜 i j k * v k := by
    change (Matrix.toEuclideanCLM (n:=SpinPair) (𝕜:=𝕜) (X 𝕜 i) v).ofLp j = _
    rw [Matrix.ofLp_toEuclideanCLM]
    rfl
  simp_rw [hx,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem radialActual_ae {u : ActualSpace 𝕜} {sectionU : Eu 8→SpinSpace 𝕜}
    (hu : ∀ k : SpinPair, ⇑(u k)=ᵐ[volume] fun x => sectionU x k) (j : SpinPair) :
    ⇑(radialActual 𝕜 u j)=ᵐ[volume] fun x => radialP 𝕜 x (sectionU x) j := by
  rw [radialActual_apply]
  have hf : (fun x => radialP 𝕜 x (sectionU x) j) = ∑ k : SpinPair, ∑ i : Fin 8, (fun x => X 𝕜 i j k*((radialCoeff x i:𝕜)*sectionU x k)) := by
    funext x
    simp only [radialP_coord,Finset.sum_apply]
  rw [hf]
  refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun k _ => ?_)
  refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => ?_)
  filter_upwards [Lp.coeFn_smul (X 𝕜 i j k) (BottDirac.mulOp (radialCoeffBCF 𝕜 i) (u k)),BottDirac.mulOp_ae (radialCoeffBCF 𝕜 i) (u k),hu k] with x h h' h''
  rw [h,Pi.smul_apply,h',h'',smul_eq_mul]
  rfl

theorem core_weak_radial (S : Finset CoreIndex) (c : CoreIndex→𝕜) :
    -128*‖coreVector 𝕜 S c‖^2 ≤ 2*RCLike.re ⟪coreBVector 𝕜 S c,radialActual 𝕜 (coreVector 𝕜 S c)⟫_𝕜 := by
  rw [coreVector_norm_sq,actualInner_integral 𝕜 (coreBVector_ae 𝕜 S c) (radialActual_ae 𝕜 (coreVector_ae 𝕜 S c))]
  exact pointB_lower 𝕜 S c

end Bost.KK.BottOscillator
