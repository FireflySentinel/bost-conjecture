module

public import Bost.KK.BottDirac.CoefficientNorm
public import Bost.KK.BottDirac.Spinor
public import Bost.Analytic.C0CoefficientTensor

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap TensorProduct
open scoped ENNReal InnerProductSpace BoundedContinuousFunction ZeroAtInfty TensorProduct

namespace Bost.KK.BottDirac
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

def scalarRepLinear : A →ₗ[𝕜] SOp 𝕜 where
  toFun f := rep 𝕜 f.toBCF
  map_add' f g := map_add (repHom 𝕜) f.toBCF g.toBCF
  map_smul' c f := map_smul (repHom 𝕜) c f.toBCF

def rawScalarRep : A →ₗ[𝕜] Module.End 𝕜 (H ⊗[𝕜] B) :=
  (scalarAlgCLM H B M).toLinearMap.comp (scalarRepLinear (𝕜:=𝕜))

def rawCoeffRep : B →ₗ[𝕜] Module.End 𝕜 (H ⊗[𝕜] B) :=
  (coeffAlg H B M).toLinearMap.comp (leftAdjLin (𝕜:=𝕜) B)

def rawMultiplier : A ⊗[𝕜] B →ₗ[𝕜] Module.End 𝕜 (H ⊗[𝕜] B) :=
  TensorProduct.lift
    {toFun f := (LinearMap.mul 𝕜 _ (rawScalarRep B f)).comp (rawCoeffRep B)
     map_add' f g := by ext b x; simp
     map_smul' c f := by ext b x; simp}

omit [Fact (IsCStar 𝕜 B)] in
theorem rawMultiplier_tmul (f : A) (b : B) (v : H) (a : B) :
    rawMultiplier B (f ⊗ₜ b) (v ⊗ₜ a) = (rep 𝕜 f.toBCF v) ⊗ₜ (b*a) := rfl

omit [Fact (IsCStar 𝕜 B)] in
theorem rawMultiplier_ae (z : A ⊗[𝕜] B) (x : H ⊗[𝕜] B) (i : BottClifford.Spin) :
    (spinRaw B i (rawMultiplier B z x) : Euc → B) =ᵐ[volume]
      fun t => c0CoefficientTensor z t * spinRaw B i x t := by
  induction z with
  | tmul f b =>
    induction x with
    | tmul v a =>
      rw [rawMultiplier_tmul,spinRaw_tmul,spinRaw_tmul,c0CoefficientTensor_tmul]
      have he : (rep 𝕜 f.toBCF v) i = mulOp f.toBCF (v i) := tensorMat_one_apply 𝕜 _ v i
      rw [he]
      filter_upwards [scalarRaw_ae M volume (b*a) (mulOp f.toBCF (v i)),
        scalarRaw_ae M volume a (v i),mulOp_ae f.toBCF (v i)] with t h1 h2 h3
      rw [h1,h2,h3,scalarCoefficientSection_apply,mul_smul,smul_mul_assoc,mul_smul_comm]
      rfl
    | add x y hx hy =>
      simp only [map_add]
      filter_upwards [hx,hy,Lp.coeFn_add (spinRaw B i (rawMultiplier B (f ⊗ₜ b) x)) (spinRaw B i (rawMultiplier B (f ⊗ₜ b) y)),
        Lp.coeFn_add (spinRaw B i x) (spinRaw B i y)] with t h1 h2 h3 h4
      simp only [h3,h4,Pi.add_apply,h1,h2,mul_add]
  | add z w hz hw =>
    simp only [map_add,LinearMap.add_apply]
    filter_upwards [hz,hw,Lp.coeFn_add (spinRaw B i (rawMultiplier B z x)) (spinRaw B i (rawMultiplier B w x))] with t h1 h2 h3
    rw [h3,Pi.add_apply,h1,h2]
    change _ = (c0CoefficientTensor z t + c0CoefficientTensor w t) * _
    rw [add_mul]

theorem rawMultiplier_norm (z : A ⊗[𝕜] B) (x : H ⊗[𝕜] B) :
    ‖(P).pair (rawMultiplier B z x) (rawMultiplier B z x)‖ ≤
      ‖c0CoefficientTensor z‖^2 * ‖(P).pair x x‖ := by
  apply spinRaw_norm_bound B x (rawMultiplier B z x) (c0CoefficientTensor z) ‖c0CoefficientTensor z‖
    (fun t => (c0CoefficientTensor z).toBCF.norm_coe_le_norm t)
  exact rawMultiplier_ae B z x

def completedMultiplier (z : A ⊗[𝕜] B) : (L).V →L[𝕜] (L).V :=
  (P).extend (P) (rawMultiplier B z) ‖c0CoefficientTensor z‖ (norm_nonneg _) (rawMultiplier_norm B z)

theorem completedMultiplier_embed (z : A ⊗[𝕜] B) (x : H ⊗[𝕜] B) :
    completedMultiplier B z ((P).embed x) = (P).embed (rawMultiplier B z x) :=
  (P).extend_embed (P) _ _ _ _ x

theorem completedMultiplier_norm (z : A ⊗[𝕜] B) :
    ‖completedMultiplier B z‖ ≤ ‖c0CoefficientTensor z‖ := (P).norm_extend_le (P) _ _ _ _

def completedMultiplierLinear : A ⊗[𝕜] B →ₗ[𝕜] ((L).V →L[𝕜] (L).V) where
  toFun := completedMultiplier B
  map_add' z w := (P).ext_embed fun x => by
    change completedMultiplier B (z+w) ((P).embed x) = _
    rw [add_apply,completedMultiplier_embed,completedMultiplier_embed,completedMultiplier_embed,map_add,LinearMap.add_apply,map_add]
  map_smul' c z := (P).ext_embed fun x => by
    change completedMultiplier B (c • z) ((P).embed x) = _
    rw [smul_apply,completedMultiplier_embed,completedMultiplier_embed,map_smul,LinearMap.smul_apply,map_smul]
    rfl


end Bost.KK.BottDirac
