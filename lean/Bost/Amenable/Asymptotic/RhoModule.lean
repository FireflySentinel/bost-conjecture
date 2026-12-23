module

public import Bost.Amenable.Asymptotic.ModuleAction
public import Bost.Amenable.Asymptotic.Class
public import Bost.KK.Suspension
public import Bost.KK.SuspensionCycle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

section Field

variable {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => E.module.hilbert

def HilbertObj.suspension : HilbertObj B.susp where
  module := c0Equivariant B.admissible.2.1 E.module (openCube 1) B.susp.alg.action fun _ _ _ => rfl
  continuous := by
    exact c0Equivariant_stronglyContinuous B.admissible.2.1 E.module (openCube 1) B.susp.alg.action
      fun _ _ _ => rfl
  separable := by
    have : SecondCountableTopology E.module.hilbert.V :=
      UniformSpace.secondCountable_of_separable E.module.hilbert.V
    exact inferInstanceAs (SeparableSpace C₀(openCube 1, E.module.hilbert.V))

def valFamily (w : openCube 1 →ᵇ (M).adjointable) : openCube 1 →ᵇ ((M).V →L[ℂ] (M).V) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (w x).val)
    (continuous_subtype_val.comp w.continuous) ‖w‖ fun x => w.norm_coe_le_norm x

def fieldMap (w : openCube 1 →ᵇ (M).adjointable) :
    E.suspension.module.hilbert.V →L[ℂ] E.suspension.module.hilbert.V :=
  (field (valFamily E w) : C₀(openCube 1, (M).V) →L[ℂ] C₀(openCube 1, (M).V))

theorem isAdjoint_fieldMap (w : openCube 1 →ᵇ (M).adjointable) :
    E.suspension.module.hilbert.IsAdjoint (fieldMap E w) (fieldMap E (star w)) :=
  isAdjoint_field B.admissible.2.1 (show ∀ x, (M).IsAdjoint (valFamily E w x)
    (valFamily E (star w) x) from fun x => (M).isAdjoint_star (w x))

def fieldOperator (w : openCube 1 →ᵇ (M).adjointable) : E.suspension.module.hilbert.adjointable :=
  ⟨fieldMap E w, fieldMap E (star w), isAdjoint_fieldMap E w⟩

def fieldHom : (openCube 1 →ᵇ (M).adjointable) →⋆ₐ[ℂ] E.suspension.module.hilbert.adjointable where
  toFun := fieldOperator E
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)
  commutes' _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_star' w := Subtype.ext
    ((E.suspension.module.hilbert.isAdjoint_star (fieldOperator E w)).unique
      (isAdjoint_fieldMap E w)).symm

theorem fieldHom_mem (w : openCube 1 →ᵇ (M).adjointable) (hc : ∀ x, (w x).val ∈ (M).compactOperators)
    (h0 : Tendsto w (cocompact (openCube 1)) (𝓝 0)) :
    (fieldHom E w).val ∈ E.suspension.module.hilbert.compactOperators := by
  let T : C₀(openCube 1, (M).V →L[ℂ] (M).V) :=
    ⟨⟨fun x => (w x).val, continuous_subtype_val.comp w.continuous⟩,
      (continuous_subtype_val.tendsto (0 : (M).adjointable)).comp h0⟩
  have h : (fieldHom E w).val = field (toBCFCLM (𝕜 := ℂ) T) :=
    ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  rw [h]
  exact field_mem_compact B.admissible.2.1 T hc

def translateFamily (g : G) (w : openCube 1 →ᵇ (M).adjointable) : openCube 1 →ᵇ (M).adjointable :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => multiplierAction E.module g (w x))
    ((AddMonoidHomClass.isometry_of_norm (multiplierAction E.module g)
      ((multiplierAction E.module).norm_toMonoidHom g)).continuous.comp w.continuous) ‖w‖ fun x =>
    ((multiplierAction E.module).norm_toMonoidHom g (w x)).trans_le (w.norm_coe_le_norm x)

theorem translate_fieldHom (g : G) (w : openCube 1 →ᵇ (M).adjointable) :
    E.suspension.module.translate g (fieldHom E w) = fieldHom E (translateFamily E g w) :=
  Subtype.ext (ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)

theorem continuous_fieldHom : Continuous (fieldHom E) :=
  AddMonoidHomClass.continuous_of_bound (fieldHom E) 1 fun w => by
    rw [one_mul]
    exact (norm_field_le (valFamily E w)).trans
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg w) _)

end Field

end Bost.Asymptotic
