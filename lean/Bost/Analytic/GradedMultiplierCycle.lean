module

public import Bost.Analytic.GradedKasparovCycle
public import Bost.KK.Homomorphism
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace

namespace Bost.Analytic

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ G B} (κ : CoefficientGrading β)

def CoefficientGrading.linearIsometry : B →ₗᵢ[ℂ] B where
  toLinearMap := κ.grade
  norm_map' b := by
    apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le κ.grade b)
    have h := NonUnitalStarAlgHom.norm_apply_le κ.grade (κ.grade b)
    rw [κ.involutive] at h
    exact h

abbrev scalarSelfRep (B : Type*) [NonUnitalCStarAlgebra B] : ℂ →ₙₐ[ℂ] (B →L[ℂ] B) :=
  (Algebra.ofId ℂ (B →L[ℂ] B)).toNonUnitalAlgHom

theorem scalarSelfRep_apply (z : ℂ) (b : B) : scalarSelfRep B z b = z • b := rfl

theorem cstar_isCStar_generic (B : Type*) [NonUnitalCStarAlgebra B] : Bost.Statement.IsCStar ℂ B := by
  intro a
  let : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
  exact CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right (star_mul_self_nonneg _))

theorem cstarSelfLeft_compact (b : B) :
    selfLeft (𝕜 := ℂ) b ∈ (selfHilbertModule (𝕜 := ℂ) (B := B)).compactOperators :=
  selfLeft_mem_compact (Bost.KK.RealCStar.mem_closure_span_mul_star_rclike (cstar_isCStar_generic B) b)

variable [SeparableSpace B] [β.PreservesStar] [β.StronglyContinuous]

local notation "M" => selfHilbertModule (𝕜 := ℂ) (B := B)
local instance gradedMultiplierOperatorStar : StarRing (M).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable M
local notation "E₀" => selfEquivariantModule β

def gradedMultiplierCycle (F : (M).adjointable)
  (hOdd : ∀ b, κ.grade (F.val b) = -F.val (κ.grade b))
  (hSA : star F = F)
  (hSq : (F.val*F.val-1) ∈ (M).compactOperators)
  (hEquiv : ∀ g, (E₀).translateMap g F.val-F.val ∈ (M).compactOperators)
  (hCont : Continuous fun g : G => (E₀).translateMap g F.val-F.val) : GradedKasparovCycle
    (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ G ℂ)) κ where
  E := E₀
  countablyGenerated := self_countablyGenerated
    (Bost.KK.RealCStar.mem_closure_span_mul_star_rclike (cstar_isCStar_generic B))
  grading := κ.linearIsometry
  grading_square := κ.involutive
  grading_right f b := map_mul κ.grade f b
  grading_inner f h := by
    change star (κ.grade f)*κ.grade h = κ.grade (star f*h)
    rw [map_mul,map_star]
  grading_equivariant := κ.equivariant
  representation := scalarSelfRep B
  representation_star z := by
    intro f h
    change star (z • f) * h = star f * (star z • h)
    rw [star_smul,smul_mul_assoc,mul_smul_comm]
  representation_bound z := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z)
    intro f
    exact (norm_smul z f).le
  representation_grade z f := map_smul κ.linearIsometry z f
  representation_equivariant g z := by
    apply ContinuousLinearMap.ext
    intro f
    change β g (z • β g⁻¹ f) = z • f
    rw [β.map_smul,← β.mul_apply,mul_inv_cancel,β.one_apply]
  operator := F
  operator_odd := hOdd
  compact_commutator z := by
    change (F.val * scalarSelfRep B z - scalarSelfRep B z * F.val) ∈ (M).compactOperators
    have h : F.val * scalarSelfRep B z = scalarSelfRep B z * F.val :=
      ContinuousLinearMap.ext (fun f => map_smul F.val z f)
    rw [h,sub_self]
    exact Submodule.zero_mem _
  compact_square z := by
    let T : B →L[ℂ] B := F.val*F.val-1
    have h : T * scalarSelfRep B z = z • T :=
      ContinuousLinearMap.ext fun f => map_smul T z f
    change T * scalarSelfRep B z ∈ (M).compactOperators
    rw [h]
    exact Submodule.smul_mem _ z hSq
  compact_adjoint z := by
    rw [hSA,sub_self,zero_mul]
    exact Submodule.zero_mem _
  compact_equivariance g z := by
    have h : ((E₀).translateMap g F.val-F.val) * scalarSelfRep B z =
        z • ((E₀).translateMap g F.val-F.val) :=
      ContinuousLinearMap.ext fun f => map_smul ((E₀).translateMap g F.val-F.val) z f
    rw [h]
    exact Submodule.smul_mem _ z (hEquiv g)
  continuous_domain := ⟨fun _ => continuous_const⟩
  continuous_codomain := inferInstance
  continuous_module := ⟨fun f => IsometricAction.StronglyContinuous.continuous_orbit (α := β) f⟩
  continuous_equivariance_defect _ := hCont.mul continuous_const

end Bost.Analytic
