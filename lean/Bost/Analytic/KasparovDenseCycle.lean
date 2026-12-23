module

public import Bost.Analytic.KasparovCycle
public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open Set ContinuousLinearMap

namespace Bost.Analytic


variable {𝕜 A B : Type*} [RCLike 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    (M : HilbertModule 𝕜 B)

def HilbertModule.trivialEquivariantModule : EquivariantHilbertModule (IsometricAction.trivial (𝕜 := 𝕜) (G := PUnit) (A := B)) where
  hilbert := M
  act _ := LinearIsometryEquiv.refl 𝕜 M.V
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_right _ _ _ := rfl
  act_inner _ _ _ := rfl

variable [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

omit [StarRing A] [CStarRing A] [StarModule 𝕜 B] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem continuous_coefficientRepresentation
    (π : A →ₙₐ[𝕜] (M.V →L[𝕜] M.V)) (hπ : ∀ a, ‖π a‖ ≤ ‖a‖) : Continuous π :=
  (({ toFun := π
      map_add' := map_add π
      map_smul' := map_smul π } : A →ₗ[𝕜] (M.V →L[𝕜] M.V)).mkContinuous 1
    (fun a => (hπ a).trans_eq (one_mul _).symm)).continuous

def KasparovCycle.ofDenseOrdinary (hM : M.CountablyGenerated)
    (Γ F : M.adjointable) (hΓ : star Γ = Γ) (hΓ₂ : Γ*Γ = 1)
    (π : A →ₙₐ[𝕜] (M.V →L[𝕜] M.V)) (hπ : ∀ a, ‖π a‖ ≤ ‖a‖)
    (hπstar : ∀ a, M.IsAdjoint (π a) (π (star a)))
    (hπeven : ∀ a, Γ.val*π a = π a*Γ.val) (hFodd : Γ*F = -(F*Γ))
    {S : Set A} (hS : Dense S)
    (hcomm : ∀ a ∈ S, F.val*π a - π a*F.val ∈ M.compactOperators)
    (hsq : ∀ a ∈ S, (F.val*F.val - 1)*π a ∈ M.compactOperators)
    (hadj : ∀ a ∈ S, (F.val - (star F).val)*π a ∈ M.compactOperators) :
    KasparovCycle (IsometricAction.trivial (𝕜 := 𝕜) (G := PUnit) (A := A))
      (IsometricAction.trivial (𝕜 := 𝕜) (G := PUnit) (A := B)) := by
  let : NormedAddCommGroup M.V := M.normedGroup
  let : NormedSpace 𝕜 M.V := M.normedSpace
  let : NormedRing (M.V →L[𝕜] M.V) := ContinuousLinearMap.toNormedRing
  let : ContinuousSub (M.V →L[𝕜] M.V) := IsTopologicalAddGroup.to_continuousSub
  have hCont := continuous_coefficientRepresentation M π hπ
  refine
    { E := M.trivialEquivariantModule
      countablyGenerated := hM
      grading := Γ
      grading_star := hΓ
      grading_square := hΓ₂
      grading_equivariant := ?_
      representation := π
      representation_star := hπstar
      representation_bound := hπ
      representation_even := hπeven
      representation_equivariant := ?_
      operator := F
      operator_odd := hFodd
      compact_commutator := ?_
      compact_square := ?_
      compact_adjoint := ?_
      compact_equivariance := ?_ }
  · intro g
    apply Subtype.ext
    exact ContinuousLinearMap.ext (fun _ => rfl)
  · intro g a
    exact ContinuousLinearMap.ext (fun _ => rfl)
  · intro a
    let f (b : A) := F.val*π b - π b*F.val
    have hf : Continuous f := (continuous_const.mul hCont).sub (hCont.mul continuous_const)
    exact closure_minimal hcomm (M.isClosed_compactOperators.preimage hf) (hS a)
  · intro a
    let f (b : A) := (F.val*F.val - 1)*π b
    have hf : Continuous f := continuous_const.mul hCont
    exact closure_minimal hsq (M.isClosed_compactOperators.preimage hf) (hS a)
  · intro a
    let f (b : A) := (F.val - (star F).val)*π b
    have hf : Continuous f := continuous_const.mul hCont
    exact closure_minimal hadj (M.isClosed_compactOperators.preimage hf) (hS a)
  · intro g a
    let R : M.V →L[𝕜] M.V := M.trivialEquivariantModule.translateMap g F.val
    have h : R = F.val :=
      ContinuousLinearMap.ext (fun _ => rfl)
    change (R - F.val) * π a ∈ M.compactOperators
    rw [h,sub_self,zero_mul]
    exact M.compactOperators.zero_mem

end Bost.Analytic
