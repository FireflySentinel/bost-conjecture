module

public import Bost.KK.External.ExteriorCycle
public import Bost.Analytic.GradedKasparovCycle

@[expose] public noncomputable section

open Bost.Analytic OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External

universe u v

variable {G : Type v} [Group G] {A N : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra N]
    {ν : IsometricAction ℂ G N} (κ : CoefficientGrading ν)

def minimalTensorGrade (A : Type u) [NonUnitalCStarAlgebra A] :
    MinimalTensor A N →⋆ₙₐ[ℂ] MinimalTensor A N :=
  minimalMapBoth (NonUnitalStarAlgHom.id ℂ A) κ.grade

theorem minimalTensorGrade_square (x : MinimalTensor A N) :
    minimalTensorGrade κ A (minimalTensorGrade κ A x) = x := by
  have hκ : κ.grade.comp κ.grade = NonUnitalStarAlgHom.id ℂ N :=
    NonUnitalStarAlgHom.ext κ.involutive
  change ((minimalMapBoth (NonUnitalStarAlgHom.id ℂ A) κ.grade).comp
    (minimalMapBoth (NonUnitalStarAlgHom.id ℂ A) κ.grade)) x = x
  rw [← minimalMapBoth_comp,hκ]
  rw [show (NonUnitalStarAlgHom.id ℂ A).comp (NonUnitalStarAlgHom.id ℂ A) =
    NonUnitalStarAlgHom.id ℂ A from rfl,minimalMapBoth_id]
  rfl

theorem minimalTensorGrade_norm (x : MinimalTensor A N) :
    ‖minimalTensorGrade κ A x‖ = ‖x‖ := by
  apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le _ _) _
  have h := NonUnitalStarAlgHom.norm_apply_le (minimalTensorGrade κ A) (minimalTensorGrade κ A x)
  rw [minimalTensorGrade_square] at h
  exact h

theorem minimalTensorGrade_elementary (a : A) (n : N) :
    minimalTensorGrade κ A (minimalElementary a n) = minimalElementary a (κ.grade n) :=
  minimalMapBoth_elementary (NonUnitalStarAlgHom.id ℂ A) κ.grade a n

theorem minimalTensorGrade_equivariant (α : IsometricAction ℂ G A) [α.PreservesStar] [ν.PreservesStar]
    (g : G) (x : MinimalTensor A N) :
    minimalTensorGrade κ A (minimalAction α ν g x) = minimalAction α ν g (minimalTensorGrade κ A x) := by
  have hκ : κ.grade.comp (actionHom ν g) = (actionHom ν g).comp κ.grade :=
    NonUnitalStarAlgHom.ext (κ.equivariant g)
  have hα : (NonUnitalStarAlgHom.id ℂ A).comp (actionHom α g) =
      (actionHom α g).comp (NonUnitalStarAlgHom.id ℂ A) := rfl
  change ((minimalMapBoth (NonUnitalStarAlgHom.id ℂ A) κ.grade).comp
    (minimalMapBoth (actionHom α g) (actionHom ν g))) x =
      ((minimalMapBoth (actionHom α g) (actionHom ν g)).comp
        (minimalMapBoth (NonUnitalStarAlgHom.id ℂ A) κ.grade)) x
  rw [← minimalMapBoth_comp,← minimalMapBoth_comp,hκ,hα]

variable [TopologicalSpace G] in
def minimalCoefficientGrading (α : IsometricAction ℂ G A) [α.PreservesStar] [ν.PreservesStar] :
    CoefficientGrading (minimalAction α ν) where
  grade := minimalTensorGrade κ A
  involutive := minimalTensorGrade_square κ
  equivariant := minimalTensorGrade_equivariant κ α

namespace TensorModel

variable {B L₀ : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra L₀]
    {M : HilbertModule.{0,u,u} ℂ B} (e : ModuleEmbedding (N := N) (L₀ := L₀) M)

local notation "W" => vectors e
local notation "R" => MinimalTensor L₀ N

theorem tensorGrade_mem (x : W) : minimalTensorGrade κ L₀ x.val ∈ W := by
  have h := closure_span_map_mem
    (minimalTensorGrade κ L₀ : R →ₗ[ℂ] R) (nonUnitalStarHom_continuous (minimalTensorGrade κ L₀))
    W isClosed_closure
    (by rintro _ ⟨⟨v,n⟩,rfl⟩; exact (minimalTensorGrade_elementary κ (e.vec v) n).symm ▸
      (tmul e v (κ.grade n)).property) x.property
  exact h

def gradeVector : W →ₗᵢ[ℂ] W where
  toFun x := ⟨minimalTensorGrade κ L₀ x.val,tensorGrade_mem κ e x⟩
  map_add' x y := Subtype.ext (map_add (minimalTensorGrade κ L₀) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (minimalTensorGrade κ L₀) r x.val)
  norm_map' x := minimalTensorGrade_norm κ x.val

theorem gradeVector_tmul (x : M.V) (n : N) :
    gradeVector κ e (tmul e x n) = tmul e x (κ.grade n) :=
  Subtype.ext (minimalTensorGrade_elementary κ (e.vec x) n)

theorem gradeVector_square (x : W) : gradeVector κ e (gradeVector κ e x) = x :=
  Subtype.ext (minimalTensorGrade_square κ x.val)

theorem tensorCoeff_grade (b : MinimalTensor B N) :
    minimalTensorGrade κ L₀ (tensorCoeff e b) =
      tensorCoeff e (minimalTensorGrade κ B b) := by
  change ((minimalMapBoth (NonUnitalStarAlgHom.id ℂ L₀) κ.grade).comp
      (minimalMapBoth e.coeff (NonUnitalStarAlgHom.id ℂ N))) b =
    ((minimalMapBoth e.coeff (NonUnitalStarAlgHom.id ℂ N)).comp
      (minimalMapBoth (NonUnitalStarAlgHom.id ℂ B) κ.grade)) b
  rw [← minimalMapBoth_comp,← minimalMapBoth_comp]
  rfl

theorem gradeVector_right (x : W) (b : MinimalTensor B N) :
    gradeVector κ e (right e b x) = right e (minimalTensorGrade κ B b) (gradeVector κ e x) := by
  apply Subtype.ext
  change minimalTensorGrade κ L₀ (x.val * tensorCoeff e b) =
    minimalTensorGrade κ L₀ x.val * tensorCoeff e (minimalTensorGrade κ B b)
  rw [map_mul,tensorCoeff_grade]

theorem gradeVector_inner (x y : W) :
    pair e (gradeVector κ e x) (gradeVector κ e y) = minimalTensorGrade κ B (pair e x y) := by
  apply coeff_injective e
  rw [tensorCoeff_pair,← tensorCoeff_grade,tensorCoeff_pair]
  change star (minimalTensorGrade κ L₀ x.val) * minimalTensorGrade κ L₀ y.val =
    minimalTensorGrade κ L₀ (star x.val * y.val)
  rw [map_mul,map_star]

theorem gradeVector_amp (o : OperatorEmbedding e) (T : M.adjointable) (x : W) :
    gradeVector κ e (ampOp o T x) = ampOp o T (gradeVector κ e x) := by
  let J : W →L[ℂ] W := (gradeVector κ e).toContinuousLinearMap
  let F : W →L[ℂ] W := ampOp o T
  have h : J.comp F = F.comp J := ext_tmul e fun v n => by
    change gradeVector κ e (ampOp o T (tmul e v n)) =
      ampOp o T (gradeVector κ e (tmul e v n))
    rw [ampOp_tmul,gradeVector_tmul,gradeVector_tmul,ampOp_tmul]
  exact DFunLike.congr_fun h x

theorem gradeVector_lmul (d : N) (x : W) :
    gradeVector κ e (lmulOp e d x) = lmulOp e (κ.grade d) (gradeVector κ e x) := by
  let J : W →L[ℂ] W := (gradeVector κ e).toContinuousLinearMap
  let F : W →L[ℂ] W := lmulOp e d
  let F' : W →L[ℂ] W := lmulOp e (κ.grade d)
  have h : J.comp F = F'.comp J := ext_tmul e fun v n => by
    change gradeVector κ e (lmulOp e d (tmul e v n)) =
      lmulOp e (κ.grade d) (gradeVector κ e (tmul e v n))
    rw [lmulOp_tmul,gradeVector_tmul,gradeVector_tmul,lmulOp_tmul,map_mul]
  exact DFunLike.congr_fun h x

end TensorModel

end Bost.KK.External
