module

public import Bost.Analytic.C0Multiplier
public import Bost.Analytic.GradedMultiplierCycle
public import Bost.LocallyCompact.C0SectionAction

@[expose] public noncomputable section

open Bost.LocallyCompact ContinuousLinearMap TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Analytic

variable {X B G : Type*} [TopologicalSpace X] [CStarAlgebra B]
  [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]
  (T : SectionTransport G X B)

local notation "S" => C₀(X,B)
local notation "M" => selfHilbertModule (𝕜 := ℂ) (B := S)
local notation "E₀" => selfEquivariantModule T.action

local instance sectionMultiplierStar : StarRing (M).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable M

variable (f : X → B) (hf : Continuous f) (hBound : ∀ x, ‖f x‖ ≤ 1)

def sectionMultiplierBounded : X →ᵇ B :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf 1 hBound

def sectionMultiplierOp : (M).adjointable :=
  ⟨sectionLeftCLM (sectionMultiplierBounded f hf hBound),
    sectionLeftCLM (star (sectionMultiplierBounded f hf hBound)), sectionLeftCLM_adjoint _⟩

local notation "F" => sectionMultiplierOp f hf hBound

theorem sectionMultiplierOp_apply (u : S) (x : X) : (F).val u x = f x*u x := rfl

theorem sectionMultiplierOp_star (hStar : ∀ x, star (f x)=f x) : star F = F := by
  have he : star (sectionMultiplierBounded f hf hBound) = sectionMultiplierBounded f hf hBound :=
    BoundedContinuousFunction.ext hStar
  apply Subtype.ext
  have h := (M).isAdjoint_star F
  exact h.unique (by
    have h' := sectionLeftCLM_adjoint (sectionMultiplierBounded f hf hBound)
    rw [he] at h'
    exact h')

theorem sectionMultiplierOp_odd (κ : CoefficientGrading T.action) (q : B →⋆ₐ[ℂ] B)
    (hκ : ∀ u x, κ.grade u x = q (u x)) (hOdd : ∀ x, q (f x) = -f x) (u : S) :
    κ.grade ((F).val u) = -(F).val (κ.grade u) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [hκ,sectionMultiplierOp_apply,map_mul,hOdd]
  change -(f x) * q (u x) = -(f x * κ.grade u x)
  rw [hκ,neg_mul]

theorem sectionMultiplierOp_square (D : S) (hD : ∀ x, f x*f x-1 = D x) :
    (F).val*(F).val-1 = selfLeft (𝕜 := ℂ) D := by
  apply ContinuousLinearMap.ext
  intro u
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change f x*(f x*u x)-u x = D x*u x
  rw [← hD,sub_mul,one_mul,mul_assoc]

theorem sectionMultiplierOp_translation (g : G) (D : S)
    (hD : ∀ x, T.transport g x (f (g⁻¹ • x))-f x = D x) :
    (E₀).translateMap g (F).val-(F).val = selfLeft (𝕜 := ℂ) D := by
  apply ContinuousLinearMap.ext
  intro u
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change T.action g ((F).val (T.action g⁻¹ u)) x-f x*u x = D x*u x
  rw [T.action_apply]
  change T.transport g x (f (g⁻¹ • x)*T.action g⁻¹ u (g⁻¹ • x))-f x*u x = _
  rw [map_mul,← hD,sub_mul]
  have he := T.action.mul_apply g g⁻¹ u
  rw [mul_inv_cancel,T.action.one_apply] at he
  have hx : T.transport g x (T.action g⁻¹ u (g⁻¹ • x)) = u x :=
    (T.action_apply g (T.action g⁻¹ u) x).symm.trans (congrArg (fun s : S => s x) he.symm)
  rw [hx]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space X] [SeparableSpace C₀(X,B)]

include f hf hBound in
def gradedSectionMultiplierCycle (κ : CoefficientGrading T.action) (q : B →⋆ₐ[ℂ] B)
    (hκ : ∀ u x, κ.grade u x = q (u x)) (hEven : ∀ x, star (f x)=f x)
    (hOdd : ∀ x, q (f x) = -f x) (D : S) (hD : ∀ x, f x*f x-1 = D x)
    (Gd : G → S) (hGd : ∀ g x, T.transport g x (f (g⁻¹ • x))-f x = Gd g x)
    (hGdCont : Continuous Gd) :
    GradedKasparovCycle (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ G ℂ)) κ :=
  gradedMultiplierCycle κ F
    (sectionMultiplierOp_odd T f hf hBound κ q hκ hOdd)
    (sectionMultiplierOp_star f hf hBound hEven)
    ((sectionMultiplierOp_square f hf hBound D hD).symm ▸ cstarSelfLeft_compact D)
    (fun g => (sectionMultiplierOp_translation T f hf hBound g (Gd g) (hGd g)).symm ▸
      cstarSelfLeft_compact (Gd g))
    (((ContinuousLinearMap.mul ℂ S).continuous.comp hGdCont).congr fun g =>
      (sectionMultiplierOp_translation T f hf hBound g (Gd g) (hGd g)).symm)

end Bost.Analytic
