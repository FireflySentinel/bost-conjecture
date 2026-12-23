module

public import Bost.Criterion.Universal.CompactConjugation
public import Bost.KK.Existence.TensorRepresentation
public import Bost.KK.RealCStar.IsometricHom

@[expose] public noncomputable section
open ContinuousLinearMap

namespace Bost.Criterion.Universal.CompactStabilization

open Analytic Statement KK KK.Uniqueness RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (c : KasparovCycle β γ) (M : HilbertModule 𝕜 B) (P : HilbertModule 𝕜 C)
  (U : (c.tensorHilbert M).V ≃ₗᵢ[𝕜] P.V)
  (hI : ∀ x y, P.inner (U x) (U y) = (c.tensorHilbert M).inner x y)


local notation "I" => c.tensorHilbert M
local notation "T" => c.generalTensorCreation M

def transportedAmp : M.adjointable →⋆ₙₐ[𝕜] P.adjointable :=
  ((conjAdjHom U.symm (inner_symm_both U hI)).comp (c.tensorAmpHom M)).toNonUnitalStarAlgHom

local notation "A" => transportedAmp c M P U hI

include hI in
theorem transportedAmp_creation (S : M.adjointable) (m : M.V) (y : c.E.hilbert.V) :
    (A S).val (U (T m y)) = U (T (S.val m) y) := by
  change U ((c.tensorAmpHom M S).val (U.symm (U (T m y)))) = _
  rw [U.symm_apply_apply,KasparovCycle.tensorAmpHom_creation]

include hI in
theorem transportedAmp_injective (hf : Function.Injective c.representation) : Function.Injective A := by
  intro S R h
  have hT (m : M.V) (y : c.E.hilbert.V) : T (S.val m) y = T (R.val m) y := by
    apply U.injective
    rw [← transportedAmp_creation c M P U hI,← transportedAmp_creation c M P U hI,h]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro m
  let z := S.val m-R.val m
  have hz (y : c.E.hilbert.V) : T z y=0 := by
    dsimp [z]
    rw [map_sub,sub_apply,hT,sub_self]
  have hK : M.inner z z=0 := by
    apply hf
    apply ContinuousLinearMap.ext
    intro y
    apply c.E.hilbert.eq_of_inner_eq
    intro x
    have hxy := c.generalTensorCreation_inner M z z x y
    rw [hz,hz,(I).inner_zero_left] at hxy
    change c.E.hilbert.inner x (c.representation (M.inner z z) y) = c.E.hilbert.inner x (c.representation 0 y)
    rw [map_zero,zero_apply,c.E.hilbert.inner_zero_right]
    exact hxy.symm
  have hn : ‖z‖^2=0 := by rw [← M.inner_norm,hK,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg z]))

include hI in
theorem transportedAmp_norm_eq (hf : Function.Injective c.representation) (S : M.adjointable) :
    ‖A S‖ = ‖S‖ :=
  norm_map_eq_of_injective (adjointable_isCStar M) (adjointable_isCStar P) A
    (transportedAmp_injective c M P U hI hf) S

def transportedAmpCLM (hf : Function.Injective c.representation) : M.adjointable →L[𝕜] P.adjointable :=
  ({toFun := A, map_add' := (A).map_add', map_smul' := (A).map_smul'} : M.adjointable →ₗ[𝕜] P.adjointable).mkContinuous
    1 fun S => by
      change ‖A S‖ ≤ 1 * ‖S‖
      rw [transportedAmp_norm_eq c M P U hI hf,one_mul]

end Bost.Criterion.Universal.CompactStabilization
