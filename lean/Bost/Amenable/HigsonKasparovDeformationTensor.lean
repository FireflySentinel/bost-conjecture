module

public import Bost.Amenable.HigsonKasparovDeformationNorm
public import Bost.Amenable.HigsonKasparovDeformationTensorClosure

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : E ≃ₗᵢ[ℝ] WithLp 2 (V × W))

def deformationTensorValue (x : DeformationAlgebra V) (y : DeformationAlgebra W) :
    DeformationAlgebra E :=
  ⟨sectionTensor e x.val y.val,sectionTensor_deformation e x.property y.property⟩

theorem deformationTensorValue_add_left (x x' : DeformationAlgebra V) (y : DeformationAlgebra W) :
    deformationTensorValue e (x+x') y=
      deformationTensorValue e x y+deformationTensorValue e x' y :=
  Subtype.ext (sectionTensor_add_left e x.val x'.val y.val)

theorem deformationTensorValue_add_right (x : DeformationAlgebra V) (y y' : DeformationAlgebra W) :
    deformationTensorValue e x (y+y')=
      deformationTensorValue e x y+deformationTensorValue e x y' :=
  Subtype.ext (sectionTensor_add_right e x.val y.val y'.val)

theorem deformationTensorValue_smul_left (a : ℂ) (x : DeformationAlgebra V)
    (y : DeformationAlgebra W) :
    deformationTensorValue e (a • x) y=a • deformationTensorValue e x y :=
  Subtype.ext (sectionTensor_smul_left e a x.val y.val)

theorem deformationTensorValue_smul_right (a : ℂ) (x : DeformationAlgebra V)
    (y : DeformationAlgebra W) :
    deformationTensorValue e x (a • y)=a • deformationTensorValue e x y :=
  Subtype.ext (sectionTensor_smul_right e a x.val y.val)

def deformationTensor : DeformationAlgebra V →L[ℂ] DeformationAlgebra W →L[ℂ]
    DeformationAlgebra E :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (deformationTensorValue e) (deformationTensorValue_add_left e)
      (deformationTensorValue_smul_left e) (deformationTensorValue_add_right e)
      (deformationTensorValue_smul_right e))
    1 fun x y => by
      rw [one_mul]
      exact norm_sectionTensor_le e x.val y.val

theorem evaluationZero_deformationTensor (x : DeformationAlgebra V) (y : DeformationAlgebra W)
    (ξ η : E) :
    evaluationZero (deformationTensor e x y) (ξ,η)=
      evaluationZero x ((e ξ).fst,(e η).fst)*evaluationZero y ((e ξ).snd,(e η).snd) := rfl

theorem evaluationTime_deformationTensor (a : Time) (x : DeformationAlgebra V)
    (y : DeformationAlgebra W) :
    evaluationTime a (deformationTensor e x y)=
      operatorTensor e (evaluationTime a x) (evaluationTime a y) := rfl

theorem deformationTensor_mul (x x' : DeformationAlgebra V) (y y' : DeformationAlgebra W) :
    deformationTensor e (x*x') (y*y')=deformationTensor e x y*deformationTensor e x' y' :=
  Subtype.ext (sectionTensor_mul e x.val x'.val y.val y'.val)

theorem deformationTensor_star (x : DeformationAlgebra V) (y : DeformationAlgebra W) :
    deformationTensor e (star x) (star y)=star (deformationTensor e x y) :=
  Subtype.ext (sectionTensor_star e x.val y.val)

theorem norm_deformationTensor_le (x : DeformationAlgebra V) (y : DeformationAlgebra W) :
    ‖deformationTensor e x y‖≤‖x‖*‖y‖ := norm_sectionTensor_le e x.val y.val

theorem deformationTensor_elementary (f g : C₀(V,ℂ)) (h i : C₀(W,ℂ)) :
    deformationTensor e ⟨elementarySection f g,elementary_in_deformation f g⟩
        ⟨elementarySection h i,elementary_in_deformation h i⟩=
      ⟨elementarySection (c0Tensor e f h) (c0Tensor e g i),elementary_in_deformation _ _⟩ :=
  Subtype.ext (sectionTensor_elementary e f g h i)

end Bost.Amenable.HigsonKasparov.Deformation
