module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public section

noncomputable section
open WithLp ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

namespace Bost.LocallyCompact

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "K" => PiLp 2 (fun _ : I => H)
local notation "D" => H →L[ℂ] H

def hilbertMatrixCLM (M : CStarMatrix I I D) : K →L[ℂ] K where
  toFun x := toLp 2 (fun i => ∑ j, M i j (x j))
  map_add' x y := by
    ext i
    change (∑ j, M i j (x j + y j)) = (∑ j, M i j (x j)) + ∑ j, M i j (y j)
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    change (∑ j, M i j (c • x j)) = c • ∑ j, M i j (x j)
    simp only [map_smul, Finset.smul_sum]
  cont := by
    have h (i : I) : Continuous fun x : K => ∑ j, M i j (x j) :=
      continuous_finsetSum Finset.univ fun j _ =>
        (M i j).continuous.comp (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => H) j).continuous
    have ht : Continuous fun v : I → H => (toLp 2 v : K) := PiLp.continuous_toLp 2 (fun _ : I => H)
    exact ht.comp (continuous_pi h)

omit [CompleteSpace H] in
theorem hilbertMatrixCLM_apply (M : CStarMatrix I I D) (x : K) (i : I) :
    hilbertMatrixCLM M x i = ∑ j, M i j (x j) := rfl

variable [DecidableEq I]

def hilbertMatrixRepresentation : CStarMatrix I I D →⋆ₙₐ[ℂ] (K →L[ℂ] K) where
  toFun := hilbertMatrixCLM
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    ext i
    simp [hilbertMatrixCLM_apply]
  map_add' M N := by
    apply ContinuousLinearMap.ext
    intro x
    ext i
    simp [hilbertMatrixCLM_apply, Finset.sum_add_distrib]
  map_smul' c M := by
    apply ContinuousLinearMap.ext
    intro x
    ext i
    simp [hilbertMatrixCLM_apply, Finset.smul_sum]
  map_mul' M N := by
    apply ContinuousLinearMap.ext
    intro x
    ext i
    change (∑ j, (M*N) i j (x j)) = ∑ k, M i k (∑ j, N k j (x j))
    simp only [CStarMatrix.mul_apply, sum_apply, map_sum]
    rw [Finset.sum_comm]
    rfl
  map_star' M := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [star_eq_adjoint, adjoint_inner_left]
    simp only [PiLp.inner_apply, hilbertMatrixCLM_apply, CStarMatrix.star_eq_conjTranspose,
      CStarMatrix.conjTranspose_apply, sum_inner, inner_sum, star_eq_adjoint, adjoint_inner_left]
    rw [Finset.sum_comm]

omit [DecidableEq I] in
theorem hilbertMatrixRepresentation_apply (M : CStarMatrix I I D) (x : K) (i : I) :
    hilbertMatrixRepresentation (I := I) (H := H) M x i = ∑ j, M i j (x j) := rfl

theorem hilbertMatrixRepresentation_injective :
    Function.Injective (hilbertMatrixRepresentation (I := I) (H := H)) := by
  intro M N he
  apply CStarMatrix.ext
  intro i j
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun T : K →L[ℂ] K => T (PiLp.single 2 j v) i) he
  simpa only [hilbertMatrixRepresentation_apply, PiLp.single_apply, apply_ite, map_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

theorem norm_hilbertMatrixRepresentation (M : CStarMatrix I I D) :
    ‖hilbertMatrixRepresentation (I := I) (H := H) M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map _ hilbertMatrixRepresentation_injective M

end Bost.LocallyCompact
