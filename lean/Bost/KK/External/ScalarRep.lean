module

public import Bost.KK.External.Scalar
public import Bost.KK.External.TensorAlgebra
public import OAI.Analysis.WeakInfiniteness.FaithfulRepresentation

@[expose] public section

noncomputable section
open TensorProduct ContinuousLinearMap UniformSpace TopologicalSpace
open scoped ComplexOrder TensorProduct InnerProductSpace


namespace Bost.KK.External.Scalar

open Analytic OAI.WeakPureInfiniteness

universe u

variable (M : HilbertModule.{0, 0, u} ℂ ℂ)

abbrev innerSpace : InnerProductSpace ℂ M.V where
  inner := M.inner
  norm_sq_eq_re_inner x := by
    rw [← M.inner_norm]
    obtain ⟨a,ha⟩ := M.inner_positive x
    rw [ha]
    exact congrArg Complex.re (Complex.norm_of_nonneg' (star_mul_self_nonneg a))
  conj_inner_symm x y := M.inner_star y x
  add_left := M.inner_add_left
  smul_left x y r := by rw [M.inner_smul_left, smul_eq_mul]; rfl

local instance : InnerProductSpace ℂ M.V := innerSpace M

variable {A : Type u} [NonUnitalCStarAlgebra A] (φ : A →⋆ₙₐ[ℂ] M.adjointable)

def hilbertRepresentation : A →⋆ₙₐ[ℂ] (M.V →L[ℂ] M.V) where
  toFun a := (φ a).val
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl
  map_mul' a b := by rw [map_mul]; rfl
  map_smul' r a := by rw [map_smul]; rfl
  map_star' a := by
    rw [map_star]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    change M.inner x ((star (φ a)).val y) = M.inner x ((φ a).val.adjoint y)
    rw [← M.isAdjoint_star (φ a) x y]
    exact (ContinuousLinearMap.adjoint_inner_right _ x y).symm

end Bost.KK.External.Scalar
