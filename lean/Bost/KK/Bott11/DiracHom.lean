module

public import Bost.KK.Bott11.DiracRep
public import Bost.KK.Bott11.Plane.Identities

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)
local notation "H" => Plane.HS ℝ
local notation "L" => HilbertTensor.hilb M H
local notation "W" => C₀(Plane.Euc, B₀)

local instance homFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance homStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

attribute [local irreducible] rho flipOp

def pairValue (e o : W) : (L).V →L[ℝ] (L).V := rho X e + rho X o * flipOp X

theorem pairValue_mul (e o e' o' : W) (he' : mirrorCLM e' = e') (ho' : mirrorCLM o' = -o') :
    pairValue X e o * pairValue X e' o' =
      pairValue X (e * e' - o * o') (e * o' + o * e') := by
  have h₁ : flipOp X * rho X e' = rho X e' * flipOp X := by rw [flip_rho, he']
  have h₂ : flipOp X * rho X o' = -(rho X o' * flipOp X) := by
    rw [flip_rho, ho', rho_neg, neg_mul]
  have h := Plane.pair_identity (rho X e) (rho X o) (rho X e') (rho X o') (flipOp X) (flip_flip X) h₁ h₂
  refine h.trans ?_
  unfold pairValue
  rw [rho_sub, rho_add, rho_mul, rho_mul, rho_mul, rho_mul]

def diracValue (f : sub X) : (L).V →L[ℝ] (L).V := pairValue X (evenPart X f) (oddPart X f)

theorem diracValue_mul (f g : sub X) : diracValue X (f * g) = diracValue X f * diracValue X g := by
  unfold diracValue
  rw [pairValue_mul X _ _ _ _ (mirror_evenPart X g) (mirror_oddPart X g), evenPart_mul,
    oddPart_mul]

theorem isAdjoint_rho (f : W) : (L).IsAdjoint (rho X f) (rho X (star f)) := by
  unfold rho
  exact Plane.coefficientRepCLM_adjoint (𝕜 := ℝ) B₀ f

theorem isAdjoint_flip : (L).IsAdjoint (flipOp X) (flipOp X) := by
  have h : star (amp2 X (Plane.reflection ℝ)) = amp2 X (Plane.reflection ℝ) := by
    have h' : star (Plane.reflection ℝ) = Plane.reflection ℝ := by
      rw [Plane.reflection, Plane.tensorMat_star, star_one, Plane.reflect_star]
    exact ((map_star (scalarAmpCLM' H B₀ M) _).symm.trans (congrArg _ h'))
  have hh := (L).isAdjoint_star (amp2 X (Plane.reflection ℝ))
  rw [h] at hh
  unfold flipOp
  exact hh

theorem isAdjoint_diracValue (f : sub X) :
    (L).IsAdjoint (diracValue X f) (diracValue X (star f)) := by
  have h : diracValue X (star f) =
      rho X (star (evenPart X f)) + flipOp X * rho X (star (oddPart X f)) := by
    have ho : mirrorCLM (star (oddPart X f)) = -star (oddPart X f) := by
      have hs : mirrorCLM (star (oddPart X f)) = star (mirrorCLM (oddPart X f)) :=
        ZeroAtInftyContinuousMap.ext fun _ => rfl
      rw [hs, mirror_oddPart, star_neg]
    rw [diracValue, pairValue, evenPart_star, oddPart_star, flip_rho, ho]
  rw [h]
  exact (isAdjoint_rho X (evenPart X f)).add
    ((isAdjoint_rho X (oddPart X f)).mul (isAdjoint_flip X))

def diracAdjointable (f : sub X) : (L).adjointable :=
  ⟨diracValue X f, diracValue X (star f), isAdjoint_diracValue X f⟩

def diracHom : sub X →⋆ₙₐ[ℝ] (L).adjointable where
  toFun := diracAdjointable X
  map_smul' r f := Subtype.ext <| by
    change diracValue X (r • f) = r • diracValue X f
    rw [diracValue, diracValue, pairValue, pairValue, evenPart_smul, oddPart_smul, rho_smul,
      rho_smul, smul_add, smul_mul_assoc]
  map_zero' := Subtype.ext <| by
    change diracValue X 0 = 0
    have h₁ : evenPart X 0 = 0 := by
      have h := evenPart_smul X 0 (0 : sub X)
      rwa [zero_smul, zero_smul] at h
    have h₂ : oddPart X 0 = 0 := by
      have h := oddPart_smul X 0 (0 : sub X)
      rwa [zero_smul, zero_smul] at h
    rw [diracValue, pairValue, h₁, h₂, rho_zero, zero_mul, add_zero]
  map_add' f g := Subtype.ext <| by
    change diracValue X (f + g) = diracValue X f + diracValue X g
    rw [diracValue, diracValue, diracValue, pairValue, pairValue, pairValue, evenPart_add,
      oddPart_add, rho_add, rho_add, add_mul]
    abel
  map_mul' f g := Subtype.ext (diracValue_mul X f g)
  map_star' f := Subtype.ext (((L).isAdjoint_star (diracAdjointable X f)).unique
    (isAdjoint_diracValue X f)).symm

end Bost.KK.Bott11
