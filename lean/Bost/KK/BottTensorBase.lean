module

public import Bost.KK.BottTensorMap
public import Bost.Criterion.Universal.HilbertTensorAction
public import Bost.KK.Homomorphism

@[expose] public section

noncomputable section

set_option Elab.async false

open TensorProduct ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.KK.BottTensor

open Analytic Statement RealCStar Fiber.PreHilbert Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜]

theorem scalar_isCStar : IsCStar 𝕜 𝕜 := by
  apply RealCStar.isCStar_iff_quasi.mpr
  intro a
  have hn : 1 + star a * a ≠ 0 := by
    rw [RCLike.star_def,RCLike.conj_mul,← RCLike.ofReal_pow,← RCLike.ofReal_one (K := 𝕜),
      ← RCLike.ofReal_add]
    exact RCLike.ofReal_ne_zero.mpr (by positivity)
  refine ⟨-(star a * a) / (1 + star a * a), ?_, ?_⟩ <;> field_simp <;> ring

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

abbrev scalarModule : HilbertModule 𝕜 𝕜 where
  V := H
  right := ContinuousLinearMap.lsmul 𝕜 𝕜
  right_mul b c x := by simp only [ContinuousLinearMap.lsmul_apply,smul_smul,mul_comm]
  right_bound b x := by simp only [ContinuousLinearMap.lsmul_apply,norm_smul,le_refl]
  inner x y := inner 𝕜 x y
  inner_add x y z := inner_add_right x y z
  inner_smul r x y := by simp only [inner_smul_right,smul_eq_mul]
  inner_right x y b := by simp only [ContinuousLinearMap.lsmul_apply,inner_smul_right,mul_comm]
  inner_star x y := by simp only [RCLike.star_def,inner_conj_symm]
  inner_positive x := ⟨(‖x‖ : 𝕜), by rw [inner_self_eq_norm_sq_to_K]; simp [sq]⟩
  inner_norm x := by
    change ‖inner 𝕜 x x‖ = _
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    simp
  inner_bound x y := norm_inner_le_norm x y

def scalarAdj (T : H →L[𝕜] H) : (scalarModule (𝕜 := 𝕜) H).adjointable :=
  ⟨T,T.adjoint,fun x y => (ContinuousLinearMap.adjoint_inner_right T x y).symm⟩

local instance : StarRing (scalarModule (𝕜 := 𝕜) H).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (scalarModule H)

def scalarAdjHom : (H →L[𝕜] H) →⋆ₐ[𝕜] (scalarModule (𝕜 := 𝕜) H).adjointable where
  toFun := scalarAdj H
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' T := Subtype.ext (((scalarModule (𝕜 := 𝕜) H).isAdjoint_star (scalarAdj H T)).unique
    (fun x y => (ContinuousLinearMap.adjoint_inner_right T x y).symm)).symm

section Adjointable

variable {B : Type v} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (M : HilbertModule 𝕜 B)

abbrev adjointableCStarRing : CStarRing M.adjointable := inferInstance
abbrev adjointableCompleteSpace : CompleteSpace M.adjointable := inferInstance

theorem adjointable_factor (T : M.adjointable) :
    ∃ R : M.adjointable, squareComplement (𝕜 := 𝕜) T = star R * R := by
  by_cases h : Nontrivial M.adjointable
  · let _ := h
    exact squareComplement_factor (𝕜 := 𝕜) (adjointable_specReal M) T
  · let _ := not_nontrivial_iff_subsingleton.mp h
    exact ⟨0,Subsingleton.elim _ _⟩

def endHom : M.adjointable →ₐ[𝕜] Module.End 𝕜 M.V where
  toFun T := T.val.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext x
    change (algebraMap 𝕜 (M.V →L[𝕜] M.V) r) x = r • x
    rw [Algebra.algebraMap_eq_smul_one,smul_apply,one_apply_eq_self]

section Lift

variable {N : Type*} [NonUnitalNormedRing N] [StarRing N] [CStarRing N]
  [NormedSpace 𝕜 N] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)] (P : Fiber.PreHilbert 𝕜 N)
  (Φ : M.adjointable →ₐ[𝕜] Module.End 𝕜 P.X)
  (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y))

def mapAdjointable : M.adjointable →⋆ₐ[𝕜] P.toModule.adjointable :=
  P.mapHomReal Φ hΦ (adjointable_factor M)

theorem mapAdjointable_embed (T : M.adjointable) (x : P.X) :
    (mapAdjointable M P Φ hΦ T).val (P.embed x) = P.embed (Φ T x) :=
by
  rw [mapAdjointable, P.mapHomReal_val, P.mapCLMReal_embed]

theorem mapAdjointable_norm_le (T : M.adjointable) :
    ‖mapAdjointable M P Φ hΦ T‖ ≤ ‖T‖ :=
by
  change ‖(mapAdjointable M P Φ hΦ T).val‖ ≤ ‖T‖
  rw [mapAdjointable,P.mapHomReal_val]
  apply P.norm_mapCLMReal_le

end Lift

end Adjointable

end Bost.KK.BottTensor
