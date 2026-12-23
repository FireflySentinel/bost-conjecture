module

public import Bost.KK.External.PreHilbert
public import Bost.KK.Uniqueness.Fiber
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Bost.Analytic.HilbertModuleSeparable

@[expose] public section

noncomputable section
open Bost.Analytic ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External.CoefficientQuotient

universe u v w

variable {B : Type u} {C : Type v} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C] (M : HilbertModule.{0,u,w} ℂ B)
  (ψ : B →⋆ₙₐ[ℂ] C) (hs : Function.Surjective ψ)


def sectionLinear : C →ₗ[ℂ] B :=
  Classical.choose ((ψ : B →ₗ[ℂ] C).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs))

omit [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem sectionLinear_apply (c : C) : ψ (sectionLinear ψ hs c) = c :=
  DFunLike.congr_fun (Classical.choose_spec ((ψ : B →ₗ[ℂ] C).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs))) c

abbrev preHilbert : PreHilbert C where
  X := M.V
  pair x := (ψ : B →ₗ[ℂ] C).comp (M.innerLinear x)
  pair_star x y := by change star (ψ (M.inner x y)) = ψ (M.inner y x); rw [← map_star,M.inner_star]
  pair_nonneg x := by
    obtain ⟨b,hb⟩ := M.inner_positive x
    change 0 ≤ ψ (M.inner x x)
    rw [hb,map_mul,map_star]
    exact star_mul_self_nonneg _
  right := (ContinuousLinearMap.coeLM ℂ : (M.V →L[ℂ] M.V) →ₗ[ℂ] M.V →ₗ[ℂ] M.V).comp
    (M.right.toLinearMap.comp (sectionLinear ψ hs))
  pair_right x y c := by
    change ψ (M.inner x (M.right (sectionLinear ψ hs c) y)) = ψ (M.inner x y) * c
    rw [M.inner_right,map_mul,sectionLinear_apply]

abbrev hilb := (preHilbert M ψ hs).toModule

local notation "P" => preHilbert M ψ hs
local notation "W" => hilb M ψ hs

def evaluation : M.V →L[ℂ] (W).V := (P).embed.mkContinuous 1 fun x => by
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [(P).norm_embed_sq,← M.inner_norm]
  exact NonUnitalStarAlgHom.norm_apply_le ψ _

theorem evaluation_inner (x y : M.V) : (W).inner (evaluation M ψ hs x) (evaluation M ψ hs y) = ψ (M.inner x y) :=
  (P).inner_embed x y

theorem dense_evaluation : DenseRange (evaluation M ψ hs) := (P).denseRange_embed

theorem evaluation_right (x : M.V) (b : B) : evaluation M ψ hs (M.right b x) = (W).right (ψ b) (evaluation M ψ hs x) := by
  have he : evaluation M ψ hs (M.right b x) = evaluation M ψ hs (M.right (sectionLinear ψ hs (ψ b)) x) := by
    rw [← sub_eq_zero,← map_sub]
    apply norm_eq_zero.mp
    have h := (P).norm_embed_sq (M.right b x - M.right (sectionLinear ψ hs (ψ b)) x)
    change ‖evaluation M ψ hs (M.right b x - M.right (sectionLinear ψ hs (ψ b)) x)‖^2 =
      ‖ψ (M.inner (M.right b x - M.right (sectionLinear ψ hs (ψ b)) x) (M.right b x - M.right (sectionLinear ψ hs (ψ b)) x))‖ at h
    rw [M.inner_sub_right,M.inner_right,M.inner_right,map_sub ψ,map_mul ψ,map_mul ψ,sectionLinear_apply,sub_self,norm_zero] at h
    nlinarith
  exact he.trans ((P).right_embed (ψ b) x).symm

def operator (T : M.adjointable) : (W).adjointable :=
  ⟨Uniqueness.fiberOp (evaluation M ψ hs) T.val,
    Uniqueness.fiberOp (evaluation M ψ hs) (star T).val,
    Uniqueness.fiberOp_isAdjoint ψ (evaluation_inner M ψ hs) (NonUnitalStarAlgHom.norm_apply_le ψ)
      (dense_evaluation M ψ hs) (M.isAdjoint_star T)⟩

@[simp] theorem operator_apply (T : M.adjointable) (x : M.V) :
    (operator M ψ hs T).val (evaluation M ψ hs x) = evaluation M ψ hs (T.val x) :=
  Uniqueness.fiberOp_apply ψ (evaluation_inner M ψ hs) (NonUnitalStarAlgHom.norm_apply_le ψ)
    (dense_evaluation M ψ hs) (M.isAdjoint_star T) x

theorem operator_ext {S T : (W).V →L[ℂ] (W).V}
    (h : ∀ x, S (evaluation M ψ hs x) = T (evaluation M ψ hs x)) : S = T :=
  Uniqueness.eq_of_comp_ev (dense_evaluation M ψ hs) h

def operatorHom : M.adjointable →⋆ₐ[ℂ] (W).adjointable where
  toFun := operator M ψ hs
  map_one' := Subtype.ext (operator_ext M ψ hs fun x => by rw [operator_apply]; rfl)
  map_zero' := Subtype.ext (operator_ext M ψ hs fun x => by rw [operator_apply]; simp)
  map_add' T S := Subtype.ext (operator_ext M ψ hs fun x => by
    change (operator M ψ hs (T+S)).val (evaluation M ψ hs x) = (operator M ψ hs T).val (evaluation M ψ hs x) + (operator M ψ hs S).val (evaluation M ψ hs x)
    rw [operator_apply,operator_apply,operator_apply]
    exact map_add (evaluation M ψ hs) _ _)
  map_mul' T S := Subtype.ext (operator_ext M ψ hs fun x => by
    change (operator M ψ hs (T*S)).val (evaluation M ψ hs x) = (operator M ψ hs T).val ((operator M ψ hs S).val (evaluation M ψ hs x))
    rw [operator_apply,operator_apply,operator_apply]; rfl)
  commutes' r := Subtype.ext (operator_ext M ψ hs fun x => by
    change (operator M ψ hs (r • 1)).val (evaluation M ψ hs x) = r • evaluation M ψ hs x
    rw [operator_apply]; exact map_smul (evaluation M ψ hs) r x)
  map_star' T := Subtype.ext (((W).isAdjoint_star (operator M ψ hs T)).unique
    (Uniqueness.fiberOp_isAdjoint ψ (evaluation_inner M ψ hs) (NonUnitalStarAlgHom.norm_apply_le ψ)
      (dense_evaluation M ψ hs) (M.isAdjoint_star T))).symm

theorem operator_norm (T : M.adjointable) : ‖operator M ψ hs T‖ ≤ ‖T‖ :=
  Uniqueness.norm_fiberOp_le ψ (evaluation_inner M ψ hs) (NonUnitalStarAlgHom.norm_apply_le ψ) (dense_evaluation M ψ hs) T

def operatorCLM : M.adjointable →L[ℂ] ((W).V →L[ℂ] (W).V) :=
  ({ toFun T := (operator M ψ hs T).val
     map_add' T S := congrArg Subtype.val (map_add (operatorHom M ψ hs) T S)
     map_smul' r T := congrArg Subtype.val (map_smul (operatorHom M ψ hs) r T) } : M.adjointable →ₗ[ℂ] _).mkContinuous 1
    (fun T => by rw [one_mul]; exact operator_norm M ψ hs T)

theorem operator_rankOne (v w : M.V) : (operator M ψ hs (M.adjointableRankOne v w)).val =
    (W).rankOne (evaluation M ψ hs v) (evaluation M ψ hs w) := by
  apply operator_ext M ψ hs
  intro z
  rw [operator_apply,(W).rankOne_apply,evaluation_inner,← evaluation_right]
  rfl

theorem operator_compact (T : M.adjointable) (hT : T.val ∈ M.compactOperators) :
    (operator M ψ hs T).val ∈ (W).compactOperators :=
  M.mapsTo_compact_of_adjointable (W) (operatorCLM M ψ hs)
    (fun v w => by change (operator M ψ hs (M.adjointableRankOne v w)).val ∈ _; rw [operator_rankOne]; exact (W).rankOne_mem_compact _ _) hT

end Bost.KK.External.CoefficientQuotient
