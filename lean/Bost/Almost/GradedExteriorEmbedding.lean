module

public import Bost.Almost.GradedAction
public import Bost.KK.External.LinkingAction

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness
open ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External.GradedExterior

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
    {B N : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
    {β : IsometricAction ℂ G B} [β.PreservesStar]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] {κ : CoefficientGrading β}
    {E : EquivariantHilbertModule.{u} β} (j : GradedModuleData κ E)

local instance : TopologicalSpace GradingGroup := ⊥

local notation "link" => Linking.embedding (N := N) E.hilbert
local notation "W" => TensorModel.vectors link
local notation "H" => TensorModel.hilb link
local notation "ν₀" => (IsometricAction.trivial : IsometricAction ℂ GradingGroup N)
local instance : (ν₀).PreservesStar := ⟨fun _ _ => rfl⟩
local notation "R" => MinimalTensor (Linking.Alg (EquivariantHilbertModule.hilbert E)) N

def leftTensorGrade : MinimalTensor B N →⋆ₙₐ[ℂ] MinimalTensor B N :=
  minimalMapBoth κ.grade (NonUnitalStarAlgHom.id ℂ N)

omit [TopologicalSpace G] [β.PreservesStar] in
theorem leftTensorGrade_elementary (b : B) (n : N) :
    leftTensorGrade (N := N) (κ := κ) (minimalElementary b n) = minimalElementary (κ.grade b) n :=
  minimalMapBoth_elementary κ.grade (NonUnitalStarAlgHom.id ℂ N) b n

omit [TopologicalSpace G] [β.PreservesStar] in
theorem leftTensorGrade_square (b : MinimalTensor B N) :
    leftTensorGrade (N := N) (κ := κ) (leftTensorGrade (N := N) (κ := κ) b) = b := by
  change ((minimalMapBoth κ.grade (NonUnitalStarAlgHom.id ℂ N)).comp
      (minimalMapBoth κ.grade (NonUnitalStarAlgHom.id ℂ N))) b = b
  rw [← minimalMapBoth_comp,show κ.grade.comp κ.grade = NonUnitalStarAlgHom.id ℂ B
    from NonUnitalStarAlgHom.ext κ.involutive,show (NonUnitalStarAlgHom.id ℂ N).comp
      (NonUnitalStarAlgHom.id ℂ N) = NonUnitalStarAlgHom.id ℂ N from rfl,minimalMapBoth_id]
  rfl

omit [TopologicalSpace G] in
theorem leftTensorGrade_equivariant (g : G) (b : MinimalTensor B N) :
    leftTensorGrade (N := N) (κ := κ) (minimalAction β ν g b) =
      minimalAction β ν g (leftTensorGrade (N := N) (κ := κ) b) := by
  have h : κ.grade.comp (actionHom β g) = (actionHom β g).comp κ.grade :=
    NonUnitalStarAlgHom.ext (κ.equivariant g)
  change ((minimalMapBoth κ.grade (NonUnitalStarAlgHom.id ℂ N)).comp
      (minimalMapBoth (actionHom β g) (actionHom ν g))) b =
    ((minimalMapBoth (actionHom β g) (actionHom ν g)).comp
      (minimalMapBoth κ.grade (NonUnitalStarAlgHom.id ℂ N))) b
  rw [← minimalMapBoth_comp,← minimalMapBoth_comp,h]
  rfl

def leftCoefficientGrading : CoefficientGrading (minimalAction β ν) :=
  ⟨leftTensorGrade (N := N) (κ := κ),leftTensorGrade_square (N := N) (κ := κ),leftTensorGrade_equivariant ν⟩

omit [TopologicalSpace G] in
theorem leftCoefficientGrading_trivial (β₀ : IsometricAction ℂ G B) [β₀.PreservesStar] :
    (leftCoefficientGrading ν (κ := CoefficientGrading.trivial β₀)).grade =
      (CoefficientGrading.trivial (minimalAction β₀ ν)).grade := minimalMapBoth_id

omit [TopologicalSpace G] [β.PreservesStar] in
theorem minimalAction_gradingGenerator (b : MinimalTensor B N) :
    minimalAction κ.groupAction ν₀ gradingGenerator b = leftTensorGrade (N := N) (κ := κ) b := by
  change minimalMapBoth (actionHom κ.groupAction gradingGenerator) (actionHom (ν₀) gradingGenerator) b =
    minimalMapBoth κ.grade (NonUnitalStarAlgHom.id ℂ N) b
  rw [show actionHom κ.groupAction gradingGenerator = κ.grade from
      NonUnitalStarAlgHom.ext κ.groupAction_generator,
    show actionHom (ν₀) gradingGenerator = NonUnitalStarAlgHom.id ℂ N from
      NonUnitalStarAlgHom.ext fun _ => rfl]

section Embedding

variable {L₀ : Type u} [NonUnitalCStarAlgebra L₀]
    {e : TensorModel.ModuleEmbedding (N := N) (L₀ := L₀) E.hilbert}
    {γ : IsometricAction ℂ GradingGroup L₀} [γ.PreservesStar]
    (a : TensorModel.EquivariantEmbedding (E := j.groupModule) e γ)

def vectorGradingOn : TensorModel.vectors e →ₗᵢ[ℂ] TensorModel.vectors e :=
  (TensorModel.act (E := j.groupModule) (ν₀) a gradingGenerator).toLinearIsometry

omit [TopologicalSpace G] [β.PreservesStar] in
theorem vectorGradingOn_tmul (x : E.hilbert.V) (n : N) :
    vectorGradingOn j a (TensorModel.tmul e x n) = TensorModel.tmul e (j.grading x) n := by
  refine (TensorModel.act_tmul (E := j.groupModule) (ν₀) a gradingGenerator x n).trans ?_
  rw [j.groupModule_generator]
  rfl

omit [TopologicalSpace G] [β.PreservesStar] in
theorem vectorGradingOn_square (x : TensorModel.vectors e) :
    vectorGradingOn j a (vectorGradingOn j a x) = x := by
  apply Subtype.ext
  change minimalAction γ ν₀ gradingGenerator (minimalAction γ ν₀ gradingGenerator x.val) = x.val
  rw [← (minimalAction γ ν₀).mul_apply,gradingGenerator_sq,(minimalAction γ ν₀).one_apply]

omit [TopologicalSpace G] [β.PreservesStar] in
include a in
private theorem ambient_coeff (b : MinimalTensor B N) :
    minimalAction γ ν₀ gradingGenerator (TensorModel.tensorCoeff e b) =
      TensorModel.tensorCoeff e (leftTensorGrade (N := N) (κ := κ) b) :=
  (TensorModel.tensorCoeff_equivariant (E := j.groupModule) (ν₀) a gradingGenerator b).trans
    (congrArg (TensorModel.tensorCoeff e) (minimalAction_gradingGenerator b))

omit [TopologicalSpace G] [β.PreservesStar] in
theorem vectorGradingOn_right (x : TensorModel.vectors e) (b : MinimalTensor B N) :
    vectorGradingOn j a ((TensorModel.hilb e).right b x) =
      (TensorModel.hilb e).right (leftTensorGrade (N := N) (κ := κ) b) (vectorGradingOn j a x) := by
  apply Subtype.ext
  change minimalAction γ ν₀ gradingGenerator (x.val * TensorModel.tensorCoeff e b) =
    minimalAction γ ν₀ gradingGenerator x.val * TensorModel.tensorCoeff e (leftTensorGrade (κ := κ) b)
  exact (map_mul (minimalAction γ ν₀ gradingGenerator) x.val (TensorModel.tensorCoeff e b)).trans
    (congrArg (minimalAction γ ν₀ gradingGenerator x.val * ·) (ambient_coeff j a b))

omit [TopologicalSpace G] [β.PreservesStar] in
theorem vectorGradingOn_inner (x y : TensorModel.vectors e) :
    (TensorModel.hilb e).inner (vectorGradingOn j a x) (vectorGradingOn j a y) =
      leftTensorGrade (N := N) (κ := κ) ((TensorModel.hilb e).inner x y) := by
  change TensorModel.pair e (vectorGradingOn j a x) (vectorGradingOn j a y) =
    leftTensorGrade (κ := κ) (TensorModel.pair e x y)
  apply TensorModel.coeff_injective e
  let F := actionHom (minimalAction γ ν₀) gradingGenerator
  have hL := TensorModel.tensorCoeff_pair e (vectorGradingOn j a x) (vectorGradingOn j a y)
  have hR := (ambient_coeff j a (TensorModel.pair e x y)).symm.trans
    (congrArg (fun z => F z) (TensorModel.tensorCoeff_pair e x y))
  have hF : star (F x.val) * F y.val = F (star x.val*y.val) :=
    (congrArg (· * F y.val) (map_star F x.val)).symm.trans (map_mul F (star x.val) y.val).symm
  exact (hL.trans hF).trans hR.symm

omit [TopologicalSpace G] [β.PreservesStar] in
theorem vectorGradingOn_equivariant {δ : IsometricAction ℂ G L₀} [δ.PreservesStar]
    (b : TensorModel.EquivariantEmbedding (E := E) e δ) (g : G) (x : TensorModel.vectors e) :
    vectorGradingOn j a (TensorModel.act ν b g x) = TensorModel.act ν b g (vectorGradingOn j a x) := by
  let F := (vectorGradingOn j a).toContinuousLinearMap
  let U := (TensorModel.act ν b g).toLinearIsometry.toContinuousLinearMap
  have h : F.comp U = U.comp F := TensorModel.ext_tmul e fun v n => by
    change vectorGradingOn j a (TensorModel.act ν b g (TensorModel.tmul e v n)) =
      TensorModel.act ν b g (vectorGradingOn j a (TensorModel.tmul e v n))
    rw [TensorModel.act_tmul,vectorGradingOn_tmul,vectorGradingOn_tmul,TensorModel.act_tmul,j.grading_equivariant]
  exact DFunLike.congr_fun h x

end Embedding

end Bost.KK.External.GradedExterior
