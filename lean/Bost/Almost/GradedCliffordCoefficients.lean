module

public import Bost.KK.External.SpanningMap

public import Bost.Almost.C0TensorIsomorphism
public import Bost.Almost.GradedExteriorModule
public import Bost.KK.External.DiagonalC0TensorGrading
public import Bost.KK.External.IsometricStarEquiv

@[expose] public noncomputable section

open Bost.KK.External Bost.KK.External.ConstantTensor Bost.Analytic Bost.LocallyCompact
open OAI.WeakPureInfiniteness TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.KK.External.GradedExterior

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
    {X B N : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MulAction G X] [ContinuousSMul G X] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
    (T : SectionTransport G X B)
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    (θ : B →⋆ₙₐ[ℂ] B) (hθ : Function.Involutive θ)
    (hComm : ∀ g x d, θ (T.transport g x d) = T.transport g x (θ d))

local notation "S" => MinimalTensor C₀(X,B) N
local notation "R" => C₀(X,MinimalTensor N B)
local notation "E" => constantTensorEquiv (X := X) (B := B) (D := N)
local notation "SW" => sectionHom (flipMinimal (A := B) (B := N)) (nonUnitalStarHom_continuous _)
local notation "WS" => sectionHom (flipMinimal (A := N) (B := B)) (nonUnitalStarHom_continuous _)
local notation "κCl" => transportCoefficientGrading T θ hθ hComm
local notation "κ₀" => leftCoefficientGrading ν (κ := κCl)
local notation "κ₁" => diagonalTensorGrading ν T θ hθ hComm
local instance : T.action.PreservesStar := T.preservesStar

def sectionSwap : IsometricStarAlgebraEquiv ℂ C₀(X,MinimalTensor B N) R :=
  isometricStarEquivOfInverse SW WS
    (fun z => ZeroAtInftyContinuousMap.ext fun x => DFunLike.congr_fun flipMinimal_comp (z x))
    (fun z => ZeroAtInftyContinuousMap.ext fun x => DFunLike.congr_fun flipMinimal_comp (z x))

def constantDiagonalEquiv : IsometricStarAlgebraEquiv ℂ S R where
  toLinearIsometryEquiv := (E).toLinearIsometryEquiv.trans
    (sectionSwap (X := X) (B := B) (N := N)).toLinearIsometryEquiv
  map_mul a b := by
    change SW ((E).toLinearIsometryEquiv (a*b)) = _
    exact (congrArg SW ((E).map_mul a b)).trans (map_mul SW _ _)
  map_star a := by
    change SW ((E).toLinearIsometryEquiv (star a)) = _
    exact (congrArg SW ((E).map_star a)).trans (map_star SW _)

@[simp] theorem constantDiagonalEquiv_apply (z : S) (x : X) :
    (constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv z x =
      flipMinimal (constantEval x z) := rfl

@[simp] theorem constantDiagonalEquiv_elementary (f : C₀(X,B)) (n : N) (x : X) :
    (constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv
      (minimalElementary f n) x = minimalElementary n (f x) := by
  rw [constantDiagonalEquiv_apply,constantEval_elementary,flipMinimal_elementary]

omit [T2Space X] [LocallyCompactSpace X] in
private theorem linearEquiv_on_elementaries {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F H : S →L[ℂ] V) (h : ∀ f n, F (minimalElementary f n) = H (minimalElementary f n)) :
    F = H :=
  ext_denseSpan (fun p : C₀(X,B) × N => minimalElementary p.1 p.2)
    dense_minimalElementary fun ⟨f,n⟩ => h f n

theorem constantDiagonalEquiv_equivariant (g : G) (z : S) :
    (constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv
      (minimalAction T.action ν g z) =
    (SectionTransport.action (diagonalTensorTransport ν T)) g
      ((constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv z) := by
  let e := (constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv.toContinuousLinearEquiv
  let F := e.toContinuousLinearMap.comp ((minimalAction T.action ν).toContinuousLinearMap g)
  let H := ((SectionTransport.action (diagonalTensorTransport ν T)).toContinuousLinearMap g).comp
    e.toContinuousLinearMap
  have h : F = H := linearEquiv_on_elementaries F H fun f n => by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change (constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv
      (minimalAction T.action ν g (minimalElementary f n)) x =
      minimalSectionTransport ν T g x
        ((constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv
          (minimalElementary f n) (g⁻¹ • x))
    rw [minimalAction_elementary,constantDiagonalEquiv_elementary,constantDiagonalEquiv_elementary,
      SectionTransport.action_apply,minimalSectionTransport,minimalMapBoth_elementary]
    rfl
  exact DFunLike.congr_fun h z

theorem constantDiagonalEquiv_grade (z : S) :
    (constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv ((κ₀).grade z) =
      (κ₁).grade ((constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv z) := by
  let e := (constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv.toContinuousLinearEquiv
  let F₀ : S →L[ℂ] S :=
    { toFun := (κ₀).grade
      map_add' := (κ₀).grade.toNonUnitalAlgHom.map_add'
      map_smul' := (κ₀).grade.toNonUnitalAlgHom.map_smul'
      cont := nonUnitalStarHom_continuous (κ₀).grade }
  let H₀ : R →L[ℂ] R :=
    { toFun := (κ₁).grade
      map_add' := (κ₁).grade.toNonUnitalAlgHom.map_add'
      map_smul' := (κ₁).grade.toNonUnitalAlgHom.map_smul'
      cont := nonUnitalStarHom_continuous (κ₁).grade }
  let F := e.toContinuousLinearMap.comp F₀
  let H := H₀.comp e.toContinuousLinearMap
  have h : F = H := linearEquiv_on_elementaries F H fun f n => by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change (constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv
      (leftTensorGrade (N := N) (κ := κCl) (minimalElementary f n)) x =
      diagonalFiberGrade θ ((constantDiagonalEquiv (X := X) (B := B) (N := N)).toLinearIsometryEquiv
        (minimalElementary f n) x)
    rw [leftTensorGrade_elementary,constantDiagonalEquiv_elementary,constantDiagonalEquiv_elementary,
      transportCoefficientGrading_apply,diagonalFiberGrade,minimalMapBoth_elementary]
    rfl
  exact DFunLike.congr_fun h z

end Bost.KK.External.GradedExterior
