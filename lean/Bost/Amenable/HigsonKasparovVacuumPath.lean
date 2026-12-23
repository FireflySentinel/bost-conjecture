module

public import Bost.Amenable.HigsonKasparovFieldDirac
public import Bost.Amenable.HigsonKasparovDualDiracUnit
public import Bost.Amenable.HigsonKasparovCubeCalculus
public import Bost.Amenable.HigsonKasparovVacuumSplit
public import Bost.Amenable.HigsonKasparovDeformationTensorL2

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction InnerProductSpace
open scoped ZeroAtInfty InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v

section Reindex

variable {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NonUnitalCStarAlgebra B]

def c0Reindex (e : X ≃ₜ Y) : C₀(Y, B) →⋆ₙₐ[ℂ] C₀(X, B) where
  toFun f := ⟨⟨fun x => f (e x), f.continuous.comp e.continuous⟩,
    (zero_at_infty f).comp e.isClosedEmbedding.tendsto_cocompact⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

end Reindex

def openTimeCube : OpenTime ≃ₜ openCube 1 :=
  (isOpenEmbedding_cubeCoordinate.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_cubeCoordinate)).symm

section Vacuum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def vacuumProjection : compactOps (Fock H) :=
  ⟨rankOne ℂ (FockSpace.vacuum (H := H)) FockSpace.vacuum, TensorHilbert.isCompactOperator_rankOne _ _⟩

theorem isStarProjection_vacuumProjection :
    IsStarProjection (vacuumProjection (H := H)) := by
  have h : IsStarProjection (rankOne ℂ (FockSpace.vacuum (H := H)) FockSpace.vacuum) :=
    isStarProjection_rankOne_self FockSpace.norm_vacuum
  exact ⟨Subtype.ext h.isIdempotentElem, Subtype.ext h.isSelfAdjoint⟩

theorem norm_vacuumProjection : ‖vacuumProjection (H := H)‖ = 1 := by
  change ‖rankOne ℂ (FockSpace.vacuum (H := H)) FockSpace.vacuum‖ = 1
  rw [norm_rankOne, FockSpace.norm_vacuum, mul_one]

def vacuumHom : ℂ →⋆ₙₐ[ℂ] compactOps (Fock H) where
  toFun c := c • vacuumProjection
  map_smul' c d := mul_smul c d _
  map_zero' := zero_smul ℂ _
  map_add' c d := add_smul c d _
  map_mul' c d := by
    rw [smul_mul_smul_comm, isStarProjection_vacuumProjection.isIdempotentElem.eq]
  map_star' c := by
    rw [star_smul, isStarProjection_vacuumProjection.isSelfAdjoint.star_eq]

theorem isometry_vacuumHom : Isometry (vacuumHom (H := H)) :=
  AddMonoidHomClass.isometry_of_norm _ fun c => by
    change ‖c • vacuumProjection (H := H)‖ = ‖c‖
    rw [norm_smul, norm_vacuumProjection, mul_one]

theorem affineAction_vacuum (U : H ≃ₗᵢ[ℝ] H) : affineAction U 0 FockSpace.vacuum = FockSpace.vacuum := by
  change translation 0 (secondQuantizationEquiv U FockSpace.vacuum) = FockSpace.vacuum
  have h : secondQuantizationEquiv U (FockSpace.vacuum (H := H)) = FockSpace.vacuum := by
    rw [FockSpace.vacuum, secondQuantizationEquiv_monomial]
    congr 1 <;> funext i <;> exact i.elim0
  rw [h]
  exact translationIsometry_zero _

theorem compactConj_vacuumProjection (e : Fock H ≃ₗᵢ[ℂ] Fock H) (he : e FockSpace.vacuum = FockSpace.vacuum) :
    compactConj e vacuumProjection = vacuumProjection := by
  refine Subtype.ext (ContinuousLinearMap.ext fun ξ => ?_)
  change e (⟪FockSpace.vacuum, e.symm ξ⟫_ℂ • FockSpace.vacuum) = ⟪FockSpace.vacuum, ξ⟫_ℂ • FockSpace.vacuum
  have h : ⟪FockSpace.vacuum, e.symm ξ⟫_ℂ = ⟪FockSpace.vacuum, ξ⟫_ℂ := by
    rw [← e.inner_map_map, e.apply_symm_apply, he]
  rw [map_smul, he, h]

end Vacuum

section Symbols

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_bottBoundedScalar {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    ∃ y, (1 - bottBoundedScalar y) / 2 = t := by
  have hu : 0 < 1 - (1 - 2 * t) ^ 2 := by nlinarith
  refine ⟨(1 - 2 * t) / Real.sqrt (1 - (1 - 2 * t) ^ 2), ?_⟩
  have h : Real.sqrt (1 + ((1 - 2 * t) / Real.sqrt (1 - (1 - 2 * t) ^ 2)) ^ 2) =
      (Real.sqrt (1 - (1 - 2 * t) ^ 2))⁻¹ := by
    rw [← Real.sqrt_inv, div_pow, Real.sq_sqrt hu.le]
    congr 1
    rw [inv_eq_one_div, eq_div_iff hu.ne', add_mul, one_mul, div_mul_cancel₀ _ hu.ne']
    ring
  rw [bottBoundedScalar, h, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hu)]
  ring

theorem injective_pullHom : Function.Injective pullHom := by
  intro f g h
  refine ZeroAtInftyContinuousMap.ext fun x => ?_
  have hx := (mem_openCube_one x.val).mp x.property
  obtain ⟨y, hy⟩ := exists_bottBoundedScalar hx.1 hx.2
  have h' := DFunLike.congr_fun h y
  change extendZero cubeCoordinate f ((((1 - bottBoundedScalar y) / 2 : ℝ)) : ℂ) =
    extendZero cubeCoordinate g ((((1 - bottBoundedScalar y) / 2 : ℝ)) : ℂ) at h'
  rw [hy] at h'
  change extendZero cubeCoordinate f (cubeCoordinate x) =
    extendZero cubeCoordinate g (cubeCoordinate x) at h'
  rwa [extendZero_apply _ isOpenEmbedding_cubeCoordinate,
    extendZero_apply _ isOpenEmbedding_cubeCoordinate] at h'

theorem injective_downSections : Function.Injective downSections.{u} := fun _ _ h =>
  ZeroAtInftyContinuousMap.ext fun x => ULift.down_injective (DFunLike.congr_fun h x)

def vacuumSymbol : C₀(openCube 1, ULift.{u} ℂ) →⋆ₙₐ[ℂ] C₀(ℝ, compactOps (Fock H)) :=
  (c0Isometry vacuumHom isometry_vacuumHom).comp (pullHom.comp downSections)

theorem isometry_vacuumSymbol : Isometry (vacuumSymbol.{u} (H := H)) := by
  have h₁ : Isometry (pullHom.comp downSections.{u}) :=
    NonUnitalStarAlgHom.isometry _ (injective_pullHom.comp injective_downSections)
  have h₂ : Isometry (c0Isometry (X := ℝ) (vacuumHom (H := H)) isometry_vacuumHom) :=
    isometry_c0Isometry _ _
  exact h₂.comp h₁

def vacuumPath : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)) →⋆ₙₐ[ℂ]
    C₀(OpenTime, CompactFiber H) :=
  (c0Reindex openTimeCube).comp (c0Isometry vacuumSymbol isometry_vacuumSymbol)

theorem vacuumPath_apply (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) (s : OpenTime) (x : ℝ) :
    vacuumPath (H := H) f s x =
      pullHom (downSections (f (openTimeCube s))) x • vacuumProjection := rfl

end Symbols

end Bost.Amenable.HigsonKasparov
