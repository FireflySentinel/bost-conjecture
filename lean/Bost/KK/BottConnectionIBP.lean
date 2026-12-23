module
public import Bost.KK.BottOscillatorWeak
@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace Bost.KK.BottConnection
open Amenable
variable (𝕜 : Type) [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency false

def scalarPairLin : 𝕜 →ₗ[ℝ] 𝕜 →ₗ[ℝ] 𝕜 :=
  LinearMap.mk₂ ℝ (fun x y => star x*y)
    (fun x y z => by simp [star_add,add_mul])
    (fun r x y => by rw [star_smul,star_trivial,smul_mul_assoc])
    (fun x y z => by rw [mul_add])
    (fun r x y => by rw [mul_smul_comm])

def scalarPair : 𝕜 →L[ℝ] 𝕜 →L[ℝ] 𝕜 :=
  (scalarPairLin 𝕜).mkContinuous₂ 1 (fun x y => by
    change ‖star x*y‖ ≤ 1*‖x‖*‖y‖
    rw [norm_mul,norm_star,one_mul])

theorem scalarPair_apply (x y : 𝕜) : scalarPair 𝕜 x y = star x*y := rfl

theorem scalarPair_integrable {u v : Eu 8 → 𝕜} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => scalarPair 𝕜 (u x) (v x)) := by
  refine (hu.norm.integrable_mul hv.norm).mono' ((scalarPair 𝕜).aestronglyMeasurable_comp₂ hu.aestronglyMeasurable hv.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by rw [scalarPair_apply,norm_mul,norm_star]; rfl

theorem scalar_ibp {u du v dv : Eu 8 → 𝕜} (i : Fin 8)
    (hu : MemLp u 2 volume) (hdu : MemLp du 2 volume) (hv : MemLp v 2 volume) (hdv : MemLp dv 2 volume)
    (hU : ∀ x, HasLineDerivAt ℝ u (du x) x (EuclideanSpace.single i 1))
    (hV : ∀ x, HasLineDerivAt ℝ v (dv x) x (EuclideanSpace.single i 1)) :
    (∫ x,star (du x)*v x) = -(∫ x,star (u x)*dv x) := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=scalarPair 𝕜) (scalarPair_integrable 𝕜 hdu hv) (scalarPair_integrable 𝕜 hu hdv)
    (scalarPair_integrable 𝕜 hu hv) (fun x _ => hU x) (fun x _ => hV x)
  have h' := congrArg Neg.neg h
  simpa only [scalarPair_apply,neg_neg] using h'.symm

open BottOscillator
open scoped InnerProductSpace

def spinProj (j : BottOscillator.SpinPair) : SpinSpace 𝕜 →L[ℝ] 𝕜 :=
  (PiLp.proj (𝕜:=𝕜) 2 (fun _ : BottOscillator.SpinPair => 𝕜) j).restrictScalars ℝ

def spinPair : SpinSpace 𝕜 →L[ℝ] SpinSpace 𝕜 →L[ℝ] 𝕜 :=
  ∑ j : BottOscillator.SpinPair, ((ContinuousLinearMap.compL ℝ (SpinSpace 𝕜) 𝕜 𝕜).flip (spinProj 𝕜 j)).comp
    ((scalarPair 𝕜).comp (spinProj 𝕜 j))

theorem spinPair_apply (v w : SpinSpace 𝕜) : spinPair 𝕜 v w = ⟪v,w⟫_𝕜 := by
  simp only [spinPair,sum_apply,comp_apply,flip_apply,compL_apply,scalarPair_apply,spinProj,coe_restrictScalars',PiLp.proj_apply,PiLp.inner_apply,RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem spinPair_integrable {u v : Eu 8 → SpinSpace 𝕜} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => spinPair 𝕜 (u x) (v x)) := by
  refine (hu.norm.integrable_mul hv.norm).mono' ((spinPair 𝕜).aestronglyMeasurable_comp₂ hu.aestronglyMeasurable hv.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by
    rw [spinPair_apply]
    exact norm_inner_le_norm _ _

theorem spin_ibp {u du v dv : Eu 8 → SpinSpace 𝕜} (i : Fin 8)
    (hu : MemLp u 2 volume) (hdu : MemLp du 2 volume) (hv : MemLp v 2 volume) (hdv : MemLp dv 2 volume)
    (hU : ∀ x, HasLineDerivAt ℝ u (du x) x (EuclideanSpace.single i 1))
    (hV : ∀ x, HasLineDerivAt ℝ v (dv x) x (EuclideanSpace.single i 1)) :
    (∫ x,⟪du x,v x⟫_𝕜) = -(∫ x,⟪u x,dv x⟫_𝕜) := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=spinPair 𝕜) (spinPair_integrable 𝕜 hdu hv) (spinPair_integrable 𝕜 hu hdv)
    (spinPair_integrable 𝕜 hu hv) (fun x _ => hU x) (fun x _ => hV x)
  have h' := congrArg Neg.neg h
  simpa only [spinPair_apply,neg_neg] using h'.symm

end Bost.KK.BottConnection
