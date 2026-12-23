module

public import Bost.KK.External.UnitTensorCollapse
public import Bost.KK.External.HomotopyTransport
public import Bost.KK.External.SpanningMap

@[expose] public noncomputable section

open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace

namespace Bost.KK.External

variable (N : Type) [NonUnitalCStarAlgebra N] [SeparableSpace N]

def scalarLift : ℂ →⋆ₙₐ[ℂ] CUnit.{0} :=
  (uliftStarAlgEquiv (A := ℂ)).symm.toNonUnitalStarAlgHom

def scalarDown : CUnit.{0} →⋆ₙₐ[ℂ] ℂ :=
  (uliftStarAlgEquiv (A := ℂ)).toNonUnitalStarAlgHom

def rawScalarUnit : N →⋆ₙₐ[ℂ] MinimalTensor ℂ N :=
  (minimalMapBoth scalarDown (NonUnitalStarAlgHom.id ℂ N)).comp (unitElementary N)

omit [SeparableSpace N] in
@[simp] theorem rawScalarUnit_apply (n : N) :
    rawScalarUnit N n = minimalElementary (1 : ℂ) n := by
  change minimalMapBoth scalarDown (NonUnitalStarAlgHom.id ℂ N) (minimalElementary (1 : CUnit.{0}) n) = _
  rw [minimalMapBoth_elementary]
  rfl

def rawScalarCollapse : MinimalTensor ℂ N →⋆ₙₐ[ℂ] N :=
  (unitTensorInverse N).comp (shrinkUp.comp (minimalMapBoth scalarLift (NonUnitalStarAlgHom.id ℂ N)))

@[simp] theorem rawScalarCollapse_elementary (r : ℂ) (n : N) :
    rawScalarCollapse N (minimalElementary r n) = r • n := by
  change unitTensorInverse N (shrinkUp (minimalMapBoth scalarLift (NonUnitalStarAlgHom.id ℂ N)
    (minimalElementary r n))) = _
  rw [minimalMapBoth_elementary,unitTensorInverse_elem]
  rfl

theorem rawScalarCollapse_left : Function.LeftInverse (rawScalarUnit N) (rawScalarCollapse N) := by
  let F := (rawScalarUnit N).comp (rawScalarCollapse N)
  let L : MinimalTensor ℂ N →ₗ[ℂ] MinimalTensor ℂ N :=
    { toFun := F
      map_add' := F.toNonUnitalAlgHom.map_add'
      map_smul' := F.toNonUnitalAlgHom.map_smul' }
  have h : L.mkContinuous 1 (fun a =>
      (NonUnitalStarAlgHom.norm_apply_le F a).trans_eq (one_mul _).symm) =
      ContinuousLinearMap.id ℂ (MinimalTensor ℂ N) :=
    ext_denseSpan (fun p : ℂ × N => minimalElementary p.1 p.2)
      dense_minimalElementary fun ⟨r,n⟩ => by
        change rawScalarUnit N (rawScalarCollapse N (minimalElementary r n)) = minimalElementary r n
        rw [rawScalarCollapse_elementary,rawScalarUnit_apply]
        apply Subtype.ext
        change spatialElementary (1 : ℂ) (r • n) = spatialElementary r n
        rw [spatialElementary_smul_right,← spatialElementary_smul_left,smul_eq_mul,mul_one]
  exact fun z => DFunLike.congr_fun h z

theorem rawScalarCollapse_right : Function.RightInverse (rawScalarUnit N) (rawScalarCollapse N) :=
  fun n => by rw [rawScalarUnit_apply,rawScalarCollapse_elementary,one_smul]

def rawScalarCoefficientEquiv : IsometricStarAlgebraEquiv ℂ (MinimalTensor ℂ N) N :=
  isometricStarEquivOfInverse (rawScalarCollapse N) (rawScalarUnit N)
    (rawScalarCollapse_left N) (rawScalarCollapse_right N)

variable {G : Type*} [Group G]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar]

local notation "α" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance : (α).PreservesStar := ⟨fun _ _ => rfl⟩

omit [SeparableSpace N] in
@[simp] theorem rawScalarUnit_equivariant (g : G) (n : N) :
    rawScalarUnit N (ν g n) = minimalAction (α) ν g (rawScalarUnit N n) := by
  rw [rawScalarUnit_apply,rawScalarUnit_apply,minimalAction_elementary]
  rfl

theorem rawScalarCoefficientEquiv_equivariant (g : G) (z : MinimalTensor ℂ N) :
    (rawScalarCoefficientEquiv N).toLinearIsometryEquiv (minimalAction (α) ν g z) =
      ν g ((rawScalarCoefficientEquiv N).toLinearIsometryEquiv z) := by
  apply (rawScalarCoefficientEquiv N).toLinearIsometryEquiv.symm.injective
  change rawScalarUnit N (rawScalarCollapse N (minimalAction (α) ν g z)) =
    rawScalarUnit N (ν g (rawScalarCollapse N z))
  rw [rawScalarCollapse_left,rawScalarUnit_equivariant,rawScalarCollapse_left]

end Bost.KK.External
