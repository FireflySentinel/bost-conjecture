module

public import Bost.KK.External.DiagonalC0Tensor
public import Bost.KK.External.TensorSectionTransport
public import Bost.KK.External.GradedTensorModule
public import Bost.LocallyCompact.C0DiagonalAction

@[expose] public noncomputable section

open Bost.Analytic Bost.LocallyCompact OAI.WeakPureInfiniteness TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.KK.External

universe u v w

section SectionGrade

variable {G : Type v} [Group G] [TopologicalSpace G]
  {X : Type w} {D : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NonUnitalCStarAlgebra D] (T : SectionTransport G X D)
  (γ : D →⋆ₙₐ[ℂ] D) (hγ : Function.Involutive γ)
  (hComm : ∀ g x d, γ (T.transport g x d) = T.transport g x (γ d))

def transportCoefficientGrading : CoefficientGrading T.action where
  grade := sectionHom γ (nonUnitalStarHom_continuous γ)
  involutive f := ZeroAtInftyContinuousMap.ext fun x => hγ (f x)
  equivariant g f := ZeroAtInftyContinuousMap.ext fun x => hComm g x (f (g⁻¹ • x))

@[simp] theorem transportCoefficientGrading_apply (f : C₀(X,D)) (x : X) :
    (transportCoefficientGrading T γ hγ hComm).grade f x = γ (f x) := rfl

end SectionGrade

section DiagonalTransport

variable {G : Type v} [Group G] [TopologicalSpace G]
  {X N D : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra D]
  (α : IsometricAction ℂ G N) [α.PreservesStar] [α.StronglyContinuous]
  (T : SectionTransport G X D)

def diagonalTensorTransport : SectionTransport G X (MinimalTensor N D) where
  transport := minimalSectionTransport α T
  transport_one := minimalSectionTransport_one α T
  transport_mul := minimalSectionTransport_mul α T
  transport_norm := minimalSectionTransport_norm α T
  continuous_transport := continuous_minimalSectionTransport α T

local notation "A" => diagonalC0Action (X := X) α
local notation "AT" => SectionTransport.action (diagonalTensorTransport α T)
local notation "C0N" => C₀(X,N)
local notation "C0D" => C₀(X,D)
local notation "S" => MinimalTensor C0N C0D
local notation "R" => MinimalTensor N D

theorem diagonalTensorHom_equivariant (g : G) (z : S) :
    diagonalTensorHom (minimalAction (A) T.action g z) = AT g (diagonalTensorHom z) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  have hN : (c0EvalHom N x).comp (actionHom (A) g) = (actionHom α g).comp (c0EvalHom N (g⁻¹ • x)) :=
    NonUnitalStarAlgHom.ext fun _ => rfl
  have hD : (c0EvalHom D x).comp (actionHom T.action g) = (T.transport g x).comp (c0EvalHom D (g⁻¹ • x)) :=
    NonUnitalStarAlgHom.ext fun _ => rfl
  change ((minimalMapBoth (c0EvalHom N x) (c0EvalHom D x)).comp
      (minimalMapBoth (actionHom (A) g) (actionHom T.action g))) z =
    ((minimalMapBoth (actionHom α g) (T.transport g x)).comp
      (minimalMapBoth (c0EvalHom N (g⁻¹ • x)) (c0EvalHom D (g⁻¹ • x)))) z
  rw [← minimalMapBoth_comp,← minimalMapBoth_comp,hN,hD]

variable (γ : D →⋆ₙₐ[ℂ] D) (hγ : Function.Involutive γ)
  (hComm : ∀ g x d, γ (T.transport g x d) = T.transport g x (γ d))

local notation "κD" => transportCoefficientGrading T γ hγ hComm

def diagonalFiberGrade : R →⋆ₙₐ[ℂ] R := minimalMapBoth (NonUnitalStarAlgHom.id ℂ N) γ

include hγ in
theorem diagonalFiberGrade_involutive : Function.Involutive (diagonalFiberGrade (N := N) γ) := by
  intro z
  have h : γ.comp γ = NonUnitalStarAlgHom.id ℂ D := NonUnitalStarAlgHom.ext hγ
  change ((minimalMapBoth (NonUnitalStarAlgHom.id ℂ N) γ).comp
    (minimalMapBoth (NonUnitalStarAlgHom.id ℂ N) γ)) z = z
  rw [← minimalMapBoth_comp,h,show (NonUnitalStarAlgHom.id ℂ N).comp (NonUnitalStarAlgHom.id ℂ N) =
    NonUnitalStarAlgHom.id ℂ N from rfl,minimalMapBoth_id]
  rfl

omit [ContinuousSMul G X] [α.StronglyContinuous] in
include hComm in
theorem diagonalFiberGrade_transport (g : G) (x : X) (z : R) :
    diagonalFiberGrade γ (minimalSectionTransport α T g x z) =
      minimalSectionTransport α T g x (diagonalFiberGrade γ z) := by
  have h : γ.comp (T.transport g x) = (T.transport g x).comp γ := NonUnitalStarAlgHom.ext (hComm g x)
  have hN : (NonUnitalStarAlgHom.id ℂ N).comp (actionHom α g) =
      (actionHom α g).comp (NonUnitalStarAlgHom.id ℂ N) := rfl
  change ((minimalMapBoth (NonUnitalStarAlgHom.id ℂ N) γ).comp
      (minimalMapBoth (actionHom α g) (T.transport g x))) z =
    ((minimalMapBoth (actionHom α g) (T.transport g x)).comp
      (minimalMapBoth (NonUnitalStarAlgHom.id ℂ N) γ)) z
  rw [← minimalMapBoth_comp,← minimalMapBoth_comp,h,hN]

def diagonalTensorGrading : CoefficientGrading (AT) :=
  transportCoefficientGrading (diagonalTensorTransport α T) (diagonalFiberGrade γ)
    (diagonalFiberGrade_involutive γ hγ) (diagonalFiberGrade_transport α T γ hComm)

theorem diagonalTensorHom_grade (z : S) :
    diagonalTensorHom ((minimalCoefficientGrading (κD) (A)).grade z) =
      (diagonalTensorGrading α T γ hγ hComm).grade (diagonalTensorHom z) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  have hN : (c0EvalHom N x).comp (NonUnitalStarAlgHom.id ℂ C0N) =
      (NonUnitalStarAlgHom.id ℂ N).comp (c0EvalHom N x) := rfl
  have hD : (c0EvalHom D x).comp (κD).grade = γ.comp (c0EvalHom D x) :=
    NonUnitalStarAlgHom.ext fun _ => rfl
  change ((minimalMapBoth (c0EvalHom N x) (c0EvalHom D x)).comp
      (minimalMapBoth (NonUnitalStarAlgHom.id ℂ C0N) (κD).grade)) z =
    ((minimalMapBoth (NonUnitalStarAlgHom.id ℂ N) γ).comp
      (minimalMapBoth (c0EvalHom N x) (c0EvalHom D x))) z
  rw [← minimalMapBoth_comp,← minimalMapBoth_comp,hN,hD]

end DiagonalTransport

end Bost.KK.External
