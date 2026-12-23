module

public import Bost.Criterion.Haar.Lift
public import Bost.Analytic.RelativeK

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup

open CategoryTheory MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal

namespace Bost.KK.ScalarIndex

open Analytic Statement LocallyCompact LocallyCompact.HaarCrossedProduct

universe u

variable {𝕜 : Type} [RCLike 𝕜]

abbrev singletonGroup := PUnit.{1}

instance singletonGroupMeasurable : MeasurableSpace singletonGroup := ⊤
instance singletonGroupBorel : BorelSpace singletonGroup := ⟨by change (⊤ : MeasurableSpace singletonGroup) = _; exact (borel_eq_top_of_discrete).symm⟩

abbrev singletonMeasure : Measure singletonGroup := Measure.dirac 1

instance singletonMeasureLeftInvariant : IsMulLeftInvariant singletonMeasure where
  map_mul_left_eq_self g := by
    have h : (fun x : singletonGroup => g*x) = id := funext fun x => Subsingleton.elim _ _
    rw [h,Measure.map_id]

variable (A : Obj.{u} 𝕜 singletonGroup)

local notation "L" => GAlgebra.Crossed singletonMeasure A.alg
local notation "B" => A.alg.carrier

theorem singleton_norm (x : L) : ‖x‖ = ‖x 1‖ := by
  rw [norm_eq,integral_dirac]

theorem singleton_ae_eval {f g : singletonGroup → B} (h : f =ᵐ[singletonMeasure] g) : f 1=g 1 := by
  rw [singletonMeasure,ae_dirac_eq] at h
  exact Filter.eventually_pure.mp h

theorem singleton_eval_add (x y : L) : (x+y) 1=x 1+y 1 :=
  singleton_ae_eval A (HaarCrossedProduct.coe_add x y)

theorem singleton_eval_mul (x y : L) : (x*y) 1=x 1*y 1 := by
  have h := singleton_ae_eval A (HaarCrossedProduct.coe_mul x y)
  rw [show (x*y) 1 = twistedConvolution A.alg.action singletonMeasure x y 1 from h]
  rw [twistedConvolution,integral_dirac,convolutionKernel,productKernel]
  have h₁ : (1 : singletonGroup)⁻¹ * 1=1 := Subsingleton.elim _ _
  rw [h₁,A.alg.action.one_apply]

def singletonEval : L →ₙₐ[𝕜] B where
  toFun x := x 1
  map_zero' := singleton_ae_eval A (HaarCrossedProduct.coe_zero (α := A.alg.action) (μ := singletonMeasure))
  map_add' := singleton_eval_add A
  map_mul' := singleton_eval_mul A
  map_smul' r x := singleton_ae_eval A (HaarCrossedProduct.coe_smul r x)

theorem singletonEval_isometry : Isometry (singletonEval A) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => (singleton_norm A x).symm)

theorem singletonEval_surjective : Function.Surjective (singletonEval A) := by
  intro b
  let x := HaarCrossedProduct.ofIntegrable (α := A.alg.action) (μ := singletonMeasure) (fun _ => b) (integrable_const b)
  exact ⟨x,singleton_ae_eval A (coe_ofIntegrable _ _)⟩

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

def singletonKEquiv (j : ℤ) : NonUnitalK 𝕜 (I := L) j ≃+ NonUnitalK 𝕜 (I := B) j :=
  AddEquiv.ofBijective (nonUnitalKComparisonMap (singletonEval A) (singletonEval_isometry A).continuous j)
    (nonUnitalKComparisonMap_bijective (singletonEval A) (singletonEval_isometry A).isEmbedding
      (singletonEval_surjective A) (singletonEval_isometry A).continuous j)

end Bost.KK.ScalarIndex
