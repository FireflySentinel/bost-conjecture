module

public import Bost.Analytic.CornerHilbertModule
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace
open scoped CStarAlgebra

namespace Bost.KK.External

universe u v

structure ClosedTensorSubmodule (C : Type u) (R : Type v) [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra R] where
  vectors : Submodule ℂ R
  closed : IsClosed (vectors : Set R)
  coeff : C →⋆ₙₐ[ℂ] R
  norm_coeff (c : C) : ‖coeff c‖ = ‖c‖
  right_mem (x : vectors) (c : C) : x.val * coeff c ∈ vectors
  pair_mem (x y : vectors) : star x.val * y.val ∈ Set.range coeff

namespace ClosedTensorSubmodule

variable {C : Type u} {R : Type v} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra R]
  (D : ClosedTensorSubmodule C R)

local notation "W" => D.vectors

instance : CompleteSpace W := D.closed.completeSpace_coe

def coeffLin : C →ₗ[ℂ] R := D.coeff

abbrev coeffRange := LinearMap.range (D.coeffLin)

def coeffIso : C ≃ₗᵢ[ℂ] D.coeffRange :=
  (⟨D.coeffLin,D.norm_coeff⟩ : C →ₗᵢ[ℂ] R).equivRange

theorem coeff_injective : Function.Injective D.coeff := (⟨D.coeffLin,D.norm_coeff⟩ : C →ₗᵢ[ℂ] R).injective

def pair (x y : W) : C := D.coeffIso.symm ⟨star x.val * y.val,D.pair_mem x y⟩

@[simp] theorem coeff_pair (x y : W) : D.coeff (pair D x y) = star x.val * y.val :=
  congrArg Subtype.val (D.coeffIso.apply_symm_apply ⟨_,D.pair_mem x y⟩)

def rightLinear : C →ₗ[ℂ] W →ₗ[ℂ] W :=
  LinearMap.mk₂ ℂ (fun (c : C) (x : W) => ⟨x.val * D.coeff c,D.right_mem x c⟩)
    (fun c d x => Subtype.ext (show x.val * D.coeff (c+d) = x.val * D.coeff c + x.val * D.coeff d from by rw [map_add,mul_add]))
    (fun r c x => Subtype.ext (show x.val * D.coeff (r • c) = r • (x.val * D.coeff c) from by rw [map_smul,mul_smul_comm]))
    (fun c x y => Subtype.ext (add_mul _ _ _))
    (fun r c x => Subtype.ext (smul_mul_assoc _ _ _))

def right : C →L[ℂ] W →L[ℂ] W := (rightLinear D).mkContinuous₂ 1 fun c x => by
  change ‖x.val * D.coeff c‖ ≤ 1 * ‖c‖ * ‖x.val‖
  rw [one_mul]
  exact (norm_mul_le _ _).trans_eq (by rw [D.norm_coeff,mul_comm])

@[simp] theorem right_val (x : W) (c : C) : (right D c x).val = x.val * D.coeff c := rfl

local instance : PartialOrder R := CStarAlgebra.spectralOrder R
local instance : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R

def hilb : HilbertModule ℂ C where
  V := W
  right := right D
  right_mul c d x := Subtype.ext (by simp only [right_val,map_mul,mul_assoc])
  right_bound c x := by
    change ‖x.val * D.coeff c‖ ≤ ‖c‖ * ‖x.val‖
    exact (norm_mul_le _ _).trans_eq (by rw [D.norm_coeff,mul_comm])
  inner := pair D
  inner_add x y z := D.coeff_injective (by
    rw [coeff_pair,map_add,coeff_pair,coeff_pair]
    change star x.val * (y.val+z.val) = _
    rw [mul_add])
  inner_smul r x y := D.coeff_injective (by
    rw [coeff_pair,map_smul,coeff_pair]
    change star x.val * (r • y.val) = _
    rw [mul_smul_comm])
  inner_right x y c := D.coeff_injective (by simp only [coeff_pair,map_mul,right_val,mul_assoc])
  inner_star x y := D.coeff_injective (by simp only [coeff_pair,map_star,star_mul,star_star])
  inner_positive x := by
    let S := (D.coeff).range
    have hclosed : IsClosed (S : Set R) := nonUnitalStarHom_isClosed_range D.coeff
    have : IsClosed (S : Set R) := hclosed
    let a := star x.val * x.val
    have ha : 0 ≤ a := star_mul_self_nonneg _
    have hs : CFC.sqrt a ∈ S := by
      rw [CFC.sqrt_eq_real_sqrt a ha]
      exact cfcₙ_mem Real.sqrt (D.pair_mem x x)
    obtain ⟨b,hb⟩ := hs
    change D.coeff b = CFC.sqrt a at hb
    refine ⟨b,D.coeff_injective ?_⟩
    rw [coeff_pair,map_mul,map_star,hb,(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self a ha]
  inner_norm x := by
    change ‖pair D x x‖ = ‖x.val‖ ^ 2
    rw [← D.norm_coeff (pair D x x),coeff_pair,CStarRing.norm_star_mul_self,pow_two]
  inner_bound x y := by
    change ‖pair D x y‖ ≤ ‖x.val‖ * ‖y.val‖
    rw [← D.norm_coeff (pair D x y),coeff_pair,← norm_star x.val]
    exact norm_mul_le _ _

end ClosedTensorSubmodule

end Bost.KK.External
