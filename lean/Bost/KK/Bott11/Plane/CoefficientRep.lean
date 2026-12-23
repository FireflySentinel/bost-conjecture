module

public import Bost.KK.Bott11.Plane.CoefficientRepBase

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap TensorProduct
open scoped ENNReal InnerProductSpace BoundedContinuousFunction ZeroAtInfty TensorProduct

namespace Bost.KK.Bott11.Plane
open Analytic Statement RealCStar Fiber.PreHilbert Criterion.Universal BottTensor
open L2GeneralTensor L2Module

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] (B : Type*)
 [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
 [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
 [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

local notation "H" => HS 𝕜
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=B)
local notation "P" => HilbertTensor.pre M H
local notation "Q" => l2Pre M (volume : Measure Euc)
local notation "L" => HilbertTensor.hilb M H
local notation "A" => C₀(Euc,𝕜)
local notation "W" => C₀(Euc,B)

local instance coefficientRepSelfStar : StarRing (M).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable M
local instance coefficientRepStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

local instance coefficientRepReal₂ : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance coefficientRepTower₂ : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance coefficientRepScalarReal₂ : NormedSpace ℝ 𝕜 := RCLike.toInnerProductSpaceReal.toNormedSpace

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem dense_coefficient_induction (p : W → Prop) (hp : IsClosed {f | p f})
    (ha : ∀ f g, p f → p g → p (f+g))
    (he : ∀ f : A, ∀ b : B, p (scalarCoefficientSection f b)) : ∀ f, p f := by
  intro f
  refine isClosed_property (denseRange_c0CoefficientTensor (𝕜:=𝕜) (X:=Euc) (V:=B)) hp (fun z => ?_) f
  induction z with
  | tmul f b => exact he f b
  | add z w hz hw => rw [map_add]; exact ha _ _ hz hw

theorem coefficientRepCLM_mul (f g : W) :
    coefficientRepCLM (𝕜:=𝕜) B (f*g) = coefficientRepCLM (𝕜:=𝕜) B f * coefficientRepCLM (𝕜:=𝕜) B g := by
  apply dense_coefficient_induction (𝕜:=𝕜) B (fun f => coefficientRepCLM (𝕜:=𝕜) B (f*g) = coefficientRepCLM (𝕜:=𝕜) B f * coefficientRepCLM (𝕜:=𝕜) B g)
  · exact isClosed_eq ((coefficientRepCLM (𝕜:=𝕜) B).continuous.comp (continuous_id.mul continuous_const))
      ((coefficientRepCLM (𝕜:=𝕜) B).continuous.mul continuous_const)
  · intro f f' hf hf'
    rw [add_mul,map_add,hf,hf',map_add,add_mul]
  · intro φ b
    apply dense_coefficient_induction (𝕜:=𝕜) B (fun g => coefficientRepCLM (𝕜:=𝕜) B (scalarCoefficientSection φ b*g) =
      coefficientRepCLM (𝕜:=𝕜) B (scalarCoefficientSection φ b)*coefficientRepCLM (𝕜:=𝕜) B g)
    · exact isClosed_eq ((coefficientRepCLM (𝕜:=𝕜) B).continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul (coefficientRepCLM (𝕜:=𝕜) B).continuous)
    · intro g g' hg hg'
      rw [mul_add,map_add,hg,hg',map_add,mul_add]
    · intro ψ a
      have he : scalarCoefficientSection φ b * scalarCoefficientSection ψ a =
          scalarCoefficientSection (φ*ψ) (b*a) := by ext t; simp [scalarCoefficientSection_apply,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]
      rw [he]
      apply HilbertTensor.ext_tmul M H
      intro v n
      rw [coefficientRepCLM_elementary_apply]
      change _ = coefficientRepCLM (𝕜:=𝕜) B (scalarCoefficientSection φ b)
        (coefficientRepCLM (𝕜:=𝕜) B (scalarCoefficientSection ψ a) (HilbertTensor.tmul M H v n))
      rw [coefficientRepCLM_elementary_apply,coefficientRepCLM_elementary_apply,mul_assoc]
      have hh := map_mul (repHom 𝕜) φ.toBCF ψ.toBCF
      change rep 𝕜 (φ*ψ).toBCF = rep 𝕜 φ.toBCF * rep 𝕜 ψ.toBCF at hh
      rw [hh]
      rfl

theorem coeff_scalar_comm_generic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (S : V →L[𝕜] V) (T : (M).adjointable) :
    (coeffAmp V B M T).val * (scalarAmpCLM' V B M S).val =
    (scalarAmpCLM' V B M S).val * (coeffAmp V B M T).val := by
  apply HilbertTensor.ext_tmul M V
  intro v a
  change (coeffAmp V B M T).val ((scalarAmpCLM' V B M S).val (HilbertTensor.tmul M V v a)) =
    (scalarAmpCLM' V B M S).val ((coeffAmp V B M T).val (HilbertTensor.tmul M V v a))
  rw [scalarAmpCLM'_tmul,coeffAmp_tmul,coeffAmp_tmul,scalarAmpCLM'_tmul]

omit [Fact (IsCStar 𝕜 B)] in
theorem leftAdj_star_aux (b : B) : star (leftAdj (𝕜:=𝕜) B b) = leftAdj (𝕜:=𝕜) B (star b) := by
  apply Subtype.ext
  exact ((M).isAdjoint_star (leftAdj B b)).unique (selfLeft_isAdjoint b)

theorem scalarAmp_adjoint_generic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (S : V →L[𝕜] V) :
    (HilbertTensor.hilb M V).IsAdjoint (scalarAmpCLM' V B M S).val (scalarAmpCLM' V B M (star S)).val := by
  have h := (HilbertTensor.hilb M V).isAdjoint_star (scalarAmpCLM' V B M S)
  rw [map_star]
  exact h

theorem coeffAmp_adjoint_generic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (b : B) :
    (HilbertTensor.hilb M V).IsAdjoint (coeffAmp V B M (leftAdj B b)).val (coeffAmp V B M (leftAdj B (star b))).val := by
  have h := (HilbertTensor.hilb M V).isAdjoint_star (coeffAmp V B M (leftAdj B b))
  rw [← map_star,leftAdj_star_aux] at h
  exact h

theorem coefficientRepCLM_adjoint (f : W) :
    (L).IsAdjoint (coefficientRepCLM (𝕜:=𝕜) B f) (coefficientRepCLM (𝕜:=𝕜) B (star f)) := by
  apply dense_coefficient_induction (𝕜:=𝕜) B (fun f => (L).IsAdjoint (coefficientRepCLM (𝕜:=𝕜) B f) (coefficientRepCLM (𝕜:=𝕜) B (star f)))
  · rw [show {f : W | (L).IsAdjoint (coefficientRepCLM (𝕜:=𝕜) B f) (coefficientRepCLM (𝕜:=𝕜) B (star f))} = (⋂ x : (L).V, ⋂ y : (L).V,
      {f : W | (L).inner (coefficientRepCLM (𝕜:=𝕜) B f x) y = (L).inner x (coefficientRepCLM (𝕜:=𝕜) B (star f) y)}) by
      ext f; simp [HilbertModule.IsAdjoint]]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro y
    exact isClosed_eq ((L).continuous_inner_left y |>.comp ((coefficientRepCLM (𝕜:=𝕜) B).continuous.clm_apply continuous_const))
      (((L).innerCLM x).continuous.comp (((coefficientRepCLM (𝕜:=𝕜) B).continuous.comp continuous_star).clm_apply continuous_const))
  · intro f g hf hg
    rw [star_add,map_add,map_add]
    exact hf.add hg
  · intro φ b
    have he : star (scalarCoefficientSection φ b) = scalarCoefficientSection (star φ) (star b) := by ext t; simp [scalarCoefficientSection_apply,star_smul]
    rw [he,coefficientRepCLM_elementary,coefficientRepCLM_elementary]
    have hcomm := coeff_scalar_comm_generic B (rep 𝕜 (star φ).toBCF) (leftAdj B (star b))
    rw [← hcomm]
    have hs := scalarAmp_adjoint_generic B (rep 𝕜 φ.toBCF)
    have hstar : star (rep 𝕜 φ.toBCF) = rep 𝕜 (star φ).toBCF := (map_star (repHom 𝕜) φ.toBCF).symm
    rw [hstar] at hs
    have hb := coeffAmp_adjoint_generic (𝕜:=𝕜) (V:=H) B b
    exact hs.mul hb

def coefficientRepresentation : W →ₙₐ[𝕜] ((L).V →L[𝕜] (L).V) where
  toFun := coefficientRepCLM (𝕜:=𝕜) B
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' := coefficientRepCLM_mul B


end Bost.KK.Bott11.Plane
