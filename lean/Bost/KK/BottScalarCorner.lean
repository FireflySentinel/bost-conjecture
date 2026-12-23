module
public import Bost.KK.BottScalarCycle
public import Bost.KK.BottTensorCovariant
@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace
namespace Bost.KK.BottScalarCycle
open Analytic Statement Criterion Criterion.Universal
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G) (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [SeparableSpace H] (v₀ : H) (hv : ‖v₀‖=1)
local notation "A" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local notation "V" => spinorSpace (G:=G) H v₀ hv
local notation "BaseE" => selfEquivariantModule X.alg.action
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩
set_option backward.isDefEq.respectTransparency false

abbrev vacuumCorner : CornerData X where
  E := tensorModule X H v₀ hv
  countablyGenerated := tensor_countablyGenerated X H
  create := HilbertTensor.create BaseE V v₀
  annihilate := HilbertTensor.annihilate BaseE V v₀ hv
  adjoint := HilbertTensor.create_adjoint BaseE V v₀ hv
  annihilate_create := HilbertTensor.annihilate_create BaseE V v₀ hv
  create_equivariant g b := by rw [HilbertTensor.create,tensor_act_tmul]
  annihilate_equivariant g x := by
    let F : (L).V →L[𝕜] A := HilbertTensor.annihilate BaseE V v₀ hv
    let gE : (L).V →L[𝕜] (L).V := ((tensorModule X H v₀ hv).act g).toLinearIsometry.toContinuousLinearMap
    let gA : A →L[𝕜] A := ((BaseE).act g).toLinearIsometry.toContinuousLinearMap
    have he : F.comp gE = gA.comp F := by
      apply BottTensor.ext_tmul_to H
      intro w b
      change F ((tensorModule X H v₀ hv).act g (HilbertTensor.tmul M H w b)) =
        (BaseE).act g (F (HilbertTensor.tmul M H w b))
      rw [tensor_act_tmul]
      have h (u : H) (a : A) : F (HilbertTensor.tmul M H u a) = inner 𝕜 v₀ u • a :=
        HilbertTensor.annihilate_tmul BaseE V v₀ hv u a
      change F (HilbertTensor.tmul M H w (X.alg.action g b)) = X.alg.action g (F (HilbertTensor.tmul M H w b))
      rw [h,h,X.alg.action.map_smul]
    exact DFunLike.congr_fun he x

local notation "D" => vacuumCorner X H v₀ hv

theorem cornerProjection_amp : CornerData.cornerProjection D =
    matrixAmp X H (InnerProductSpace.rankOne 𝕜 v₀ v₀) := by
  apply Subtype.ext
  apply HilbertTensor.ext_tmul M H
  intro w b
  change HilbertTensor.tmul M H v₀ (HilbertTensor.annihilate BaseE V v₀ hv (HilbertTensor.tmul M H w b)) =
    (matrixAmp X H (InnerProductSpace.rankOne 𝕜 v₀ v₀)).val (HilbertTensor.tmul M H w b)
  rw [HilbertTensor.annihilate_tmul,matrixAmp_tmul,map_smul]
  change _ = HilbertTensor.tmul M H (inner 𝕜 v₀ w • v₀) b
  rw [map_smul,smul_apply]

end Bost.KK.BottScalarCycle
