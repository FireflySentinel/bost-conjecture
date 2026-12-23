module

public import Bost.Amenable.HigsonKasparovCalculusAsymptotics
public import Bost.Amenable.Asymptotic.Extension
public import Bost.KK.External.TensorObject

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Asymptotic Bost.Statement
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

universe u v

theorem continuous_cfc_family {X : Type*} [TopologicalSpace X] {B : Type*} [CStarAlgebra B]
    {a : X → B} (ha : Continuous a) (hs : ∀ x, IsSelfAdjoint (a x)) {R : ℝ} (hR : 0 ≤ R)
    (hn : ∀ x, ‖a x‖ ≤ R) {g : ℂ → ℂ} (hg : Continuous g) : Continuous fun x => cfc g (a x) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hm⟩ := exists_cfc_modulus hg hR (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (ha.tendsto x₀) δ hδ] with x hx
  rw [dist_eq_norm] at hx ⊢
  exact (hm B _ _ (hs x) (hs x₀) (hn x) (hn x₀) hx.le).trans_lt (half_lt_self hε)

def cubeCalculus {B : Type*} [CStarAlgebra B] (a : B) (ha : IsSelfAdjoint a) :
    C₀(openCube 1,ℂ) →⋆ₙₐ[ℂ] B :=
  have : IsStarNormal a := ha.isStarNormal
  have he := isOpenEmbedding_cubeCoordinate
  { toFun := fun f => cfc (extendZero cubeCoordinate f) a
    map_smul' := fun c f => by
      change cfc (extendZero cubeCoordinate (c • f)) a = c • cfc (extendZero cubeCoordinate f) a
      rw [extendZero_smul cubeCoordinate he]
      exact cfc_smul c (extendZero cubeCoordinate f) a
        (continuous_extendZero cubeCoordinate he f).continuousOn
    map_zero' := by
      change cfc (extendZero cubeCoordinate 0) a = 0
      rw [extendZero_zero cubeCoordinate he]
      exact cfc_const_zero ℂ a
    map_add' := fun f f' => by
      change cfc (extendZero cubeCoordinate (f+f')) a =
        cfc (extendZero cubeCoordinate f) a+cfc (extendZero cubeCoordinate f') a
      rw [extendZero_add cubeCoordinate he]
      exact cfc_add a (extendZero cubeCoordinate f) (extendZero cubeCoordinate f')
        (continuous_extendZero cubeCoordinate he f).continuousOn
        (continuous_extendZero cubeCoordinate he f').continuousOn
    map_mul' := fun f f' => by
      change cfc (extendZero cubeCoordinate (f*f')) a =
        cfc (extendZero cubeCoordinate f) a*cfc (extendZero cubeCoordinate f') a
      rw [extendZero_mul cubeCoordinate he]
      exact cfc_mul (extendZero cubeCoordinate f) (extendZero cubeCoordinate f') a
        (continuous_extendZero cubeCoordinate he f).continuousOn
        (continuous_extendZero cubeCoordinate he f').continuousOn
    map_star' := fun f => by
      rw [extendZero_star cubeCoordinate he]
      exact cfc_star (extendZero cubeCoordinate f) a }

theorem cubeCalculus_apply {B : Type*} [CStarAlgebra B] (a : B) (ha : IsSelfAdjoint a)
    (f : C₀(openCube 1,ℂ)) : cubeCalculus a ha f = cfc (extendZero cubeCoordinate f) a := rfl

def downSections : C₀(openCube 1,ULift.{u} ℂ) →⋆ₙₐ[ℂ] C₀(openCube 1,ℂ) where
  toFun f := ⟨⟨fun y => (f y).down,continuous_uliftDown.comp (map_continuous f)⟩,
    (continuous_uliftDown.tendsto 0).comp (ZeroAtInftyContinuousMapClass.zero_at_infty f)⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem norm_downSections_le (f : C₀(openCube 1,ULift.{u} ℂ)) : ‖downSections f‖ ≤ ‖f‖ := by
  change ‖(downSections f).toBCF‖ ≤ ‖f‖
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun y =>
    f.toBCF.norm_coe_le_norm y

end Bost.Amenable.HigsonKasparov
