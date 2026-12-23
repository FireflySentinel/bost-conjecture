module

public import Bost.KK.BottDirac.CoefficientDefects

@[expose] public noncomputable section
open CategoryTheory TopologicalSpace Set Filter ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.KK.BottDirac
open Analytic Statement Criterion.Universal BottTensor BottScalarCycle Suspension

universe u v
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=B₀)
local notation "H" => HS 𝕜
local notation "L" => HilbertTensor.hilb M H
local notation "W" => C₀(Euc,B₀)
local notation "A" => C₀(openCube 8,B₀)

local instance coefficientActionFact : Fact (IsCStar 𝕜 B₀) := ⟨X.admissible.2.1⟩
local instance coefficientActionStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

theorem dirac_rep_equivariant (g : G) (a : A) :
    (diracModule X).translateMap g (diracRepresentation X a) =
      diracRepresentation X ((X.suspN 8).alg.action g a) := by
  let f : W := pullHom X a
  let actCoeff : B₀ →L[𝕜] B₀ :=
    ({toFun := X.alg.action g
      map_add' := map_add (X.alg.action g)
      map_smul' := X.alg.action.map_smul g} : B₀ →ₗ[𝕜] B₀).mkContinuous 1
        (fun b => by
          change ‖X.alg.action g b‖ ≤ 1 * ‖b‖
          rw [X.alg.action.norm_apply,one_mul])
  let β : W →L[𝕜] W := constField actCoeff
  have he : pullHom X ((X.suspN 8).alg.action g a) = β f := by
    ext t
    rfl
  change (diracModule X).translateMap g (coefficientRepCLM (𝕜:=𝕜) B₀ f) =
    coefficientRepCLM (𝕜:=𝕜) B₀ (pullHom X ((X.suspN 8).alg.action g a))
  rw [he]
  refine dense_coefficient_induction (𝕜:=𝕜) B₀
    (fun f => (diracModule X).translateMap g (coefficientRepCLM (𝕜:=𝕜) B₀ f) =
      coefficientRepCLM (𝕜:=𝕜) B₀ (β f)) ?_ ?_ ?_ f
  · exact isClosed_eq (((diracModule X).translateMap g).continuous.comp (coefficientRepCLM (𝕜:=𝕜) B₀).continuous)
      ((coefficientRepCLM (𝕜:=𝕜) B₀).continuous.comp β.continuous)
  · intro f g hf hg
    rw [map_add,map_add,map_add,hf,hg,map_add]
  · intro φ b
    have hβ : β (scalarCoefficientSection φ b) = scalarCoefficientSection φ (X.alg.action g b) := by
      ext t
      change X.alg.action g (φ t • b) = φ t • X.alg.action g b
      exact X.alg.action.map_smul g _ _
    rw [hβ]
    apply HilbertTensor.ext_tmul M H
    intro v n
    change (diracModule X).act g (coefficientRepCLM (𝕜:=𝕜) B₀ (scalarCoefficientSection φ b)
      ((diracModule X).act g⁻¹ (HilbertTensor.tmul M H v n))) = _
    rw [tensor_act_tmul,coefficientRepCLM_elementary_apply,tensor_act_tmul,
      coefficientRepCLM_elementary_apply,map_mul,← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply]

theorem diracOperator_translate (g : G) :
    (diracModule X).translateMap g (diracOperator X).val = (diracOperator X).val :=
  congrArg Subtype.val (amp_equivariant X H (unitVector (𝕜:=𝕜)) unitVector_norm g (-F 𝕜))

def alphaCycle : (X.suspN 8).Cycle X where
  E := diracModule X
  countablyGenerated := tensor_countablyGenerated X H
  grading := diracGrading X
  grading_star := diracGrading_star X
  grading_square := diracGrading_square X
  grading_equivariant g := amp_equivariant X H (unitVector (𝕜:=𝕜)) unitVector_norm g (gamma 𝕜)
  representation := diracRepresentation X
  representation_star a := coefficientRepCLM_adjoint B₀ (pullHom X a)
  representation_bound a := (coefficientRepCLM_norm B₀ (pullHom X a)).trans_eq
    (BottCube.pull_norm (BottCube.homeo 8).symm a)
  representation_even a := coeff_grading_even X (pullHom X a)
  representation_equivariant := dirac_rep_equivariant X
  operator := diracOperator X
  operator_odd := diracOperator_odd X
  compact_commutator a := coeff_commutator_compact X (pullHom X a)
  compact_square a := coeff_square_compact X (pullHom X a)
  compact_adjoint a := by rw [diracOperator_star,sub_self,zero_mul]; exact Submodule.zero_mem _
  compact_equivariance g a := by
    rw [diracOperator_translate X g,sub_self,zero_mul]
    exact Submodule.zero_mem _
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := inferInstance
  continuous_equivariance_defect a := by
    change Continuous (fun g : G =>
      ((diracModule X).translateMap g (diracOperator X).val - (diracOperator X).val) *
        diracRepresentation X (show A from a))
    apply (continuous_const : Continuous (fun _ : G => (0 : (L).V →L[𝕜] (L).V))).congr
    intro g
    rw [diracOperator_translate X g,sub_self,zero_mul]


def alphaClass : (X.suspN 8).Classes X := Quotient.mk _ (alphaCycle X)

end Bost.KK.BottDirac
