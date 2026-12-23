module

public import Bost.KK.Orbit.InductionData
public import Bost.Analytic.C0DiscreteProduct
public import Mathlib.Topology.Maps.Proper.Basic
public import Bost.LocallyCompact.CompactInducedCoefficients
public import Bost.Analytic.KasparovCoefficientEquiv

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Filter Topology

namespace Bost.KK.Orbit

open Analytic

universe v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] (U : OpenSubgroup G)

def normalizedCosetIndex (g : G) : Cosets U := g • origin U

theorem normalizedCosetRep_mk (t : Cosets U) :
    normalizedCosetIndex U (representatives U t) = t := representatives_smul U t

def normalizedCosetCoordinate (g : G) : U :=
  ⟨(representatives U (normalizedCosetIndex U g))⁻¹ * g, by
    apply (stabilizer_origin_iff U _).mp
    change ((representatives U (normalizedCosetIndex U g))⁻¹ * g) • origin U = origin U
    rw [mul_smul]
    have h : representatives U (normalizedCosetIndex U g) • origin U = g • origin U :=
      representatives_smul U (normalizedCosetIndex U g)
    rw [← h,inv_smul_smul]⟩

theorem normalizedCosetIndex_mul (t : Cosets U) (h : U) :
    normalizedCosetIndex U (representatives U t * h.val) = t := by
  unfold normalizedCosetIndex
  rw [mul_smul,fixes_origin U h.val h.property,representatives_smul]

theorem normalizedCosetCoordinate_mul (t : Cosets U) (h : U) :
    normalizedCosetCoordinate U (representatives U t * h.val) = h := by
  apply Subtype.ext
  change (representatives U (normalizedCosetIndex U (representatives U t * h.val)))⁻¹ *
    (representatives U t * h.val) = _
  rw [normalizedCosetIndex_mul,inv_mul_cancel_left]

theorem normalizedCosetRep_coordinate (g : G) :
    representatives U (normalizedCosetIndex U g) * (normalizedCosetCoordinate U g).val = g :=
  mul_inv_cancel_left _ _

theorem continuous_normalizedCosetIndex : Continuous (normalizedCosetIndex U) :=
  continuous_id.smul continuous_const

theorem continuous_normalizedCosetCoordinate : Continuous (normalizedCosetCoordinate U) :=
  (((continuous_of_discreteTopology : Continuous (representatives U)).comp
    (continuous_normalizedCosetIndex U)).inv.mul continuous_id).subtype_mk _

def normalizedCosetHomeomorph : Cosets U × U ≃ₜ G where
  toFun p := representatives U p.1 * p.2.val
  invFun g := (normalizedCosetIndex U g,normalizedCosetCoordinate U g)
  left_inv p := Prod.ext (normalizedCosetIndex_mul U p.1 p.2)
    (normalizedCosetCoordinate_mul U p.1 p.2)
  right_inv g := normalizedCosetRep_coordinate U g
  continuous_toFun := ((continuous_of_discreteTopology : Continuous (representatives U)).comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := (continuous_normalizedCosetIndex U).prodMk (continuous_normalizedCosetCoordinate U)

section InductionInStages

variable {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [StarRing A] [CStarRing A]
  (K : Subgroup G) (hKU : K ≤ U.toSubgroup) (β : IsometricAction 𝕜 K A) [β.PreservesStar]

abbrev innerSubgroup := K.comap U.toSubgroup.subtype

def innerSubgroupMap : innerSubgroup U K →* K where
  toFun k := ⟨k.val.val,k.property⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

def innerSubgroupElement (k : K) : innerSubgroup U K :=
  ⟨⟨k.val,hKU k.property⟩,k.property⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem innerSubgroupMap_element (k : K) :
    innerSubgroupMap U K (innerSubgroupElement U K hKU k) = k := rfl

def innerInducedAction : IsometricAction 𝕜 (innerSubgroup U K) A :=
  β.pullbackGroup (innerSubgroupMap U K)

instance : (innerInducedAction U K β).PreservesStar :=
  ⟨fun k a => IsometricAction.PreservesStar.map_star (α := β) (innerSubgroupMap U K k) a⟩

local notation "B₀" => CompactInducedCoefficients (innerInducedAction U K β)
local notation "C₀G" => CompactInducedCoefficients β

def normalizedC0Curry (a : C₀(G,A)) : C₀(Cosets U,C₀(U,A)) :=
  curryC0Discrete (a.comp (normalizedCosetHomeomorph U).toCocompactMap)

def normalizedC0Uncurry (a : C₀(Cosets U,C₀(U,A))) : C₀(G,A) :=
  (uncurryC0Discrete a).comp ((normalizedCosetHomeomorph U).symm.toCocompactMap)

omit [StarRing A] [CStarRing A] in
theorem normalizedC0Curry_apply (a : C₀(G,A)) (i : Cosets U) (h : U) :
    normalizedC0Curry U a i h = a (representatives U i * h.val) := rfl

omit [StarRing A] [CStarRing A] in
theorem normalizedC0Uncurry_apply (a : C₀(Cosets U,C₀(U,A))) (g : G) :
    normalizedC0Uncurry U a g = a (normalizedCosetIndex U g) (normalizedCosetCoordinate U g) := rfl

def inducedCurry (a : C₀G) : C₀(Cosets U,B₀) where
  toFun i := ⟨normalizedC0Curry U a.val i,by
    intro h k
    change a.val (representatives U i * (h.val * k.val.val)) =
      β ((innerSubgroupMap U K k)⁻¹) (a.val (representatives U i * h.val))
    rw [← mul_assoc]
    exact a.property (representatives U i * h.val) (innerSubgroupMap U K k)⟩
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty (normalizedC0Curry U a.val)) ε hε] with i hi
    rw [dist_zero_right] at hi ⊢
    exact hi

theorem normalizedCosetIndex_mul_subgroup (g : G) (h : U) :
    normalizedCosetIndex U (g*h.val) = normalizedCosetIndex U g := by
  simp only [normalizedCosetIndex,mul_smul,fixes_origin U h.val h.property]

theorem normalizedCosetCoordinate_mul_subgroup (g : G) (h : U) :
    normalizedCosetCoordinate U (g*h.val) = normalizedCosetCoordinate U g * h := by
  apply Subtype.ext
  change (representatives U (normalizedCosetIndex U (g*h.val)))⁻¹ * (g*h.val) = _
  rw [normalizedCosetIndex_mul_subgroup]
  change _ = ((representatives U (normalizedCosetIndex U g))⁻¹ * g) * h.val
  rw [mul_assoc]

def inducedForget (a : C₀(Cosets U,B₀)) : C₀(Cosets U,C₀(U,A)) where
  toFun i := (a i).val
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty a) ε hε] with i hi
    rw [dist_zero_right] at hi ⊢
    exact hi

def inducedUncurry (a : C₀(Cosets U,B₀)) : C₀G where
  val := normalizedC0Uncurry U (inducedForget U K β a)
  property := by
    intro g k
    let h := innerSubgroupElement U K hKU k
    change (a (normalizedCosetIndex U (g*k.val))).val (normalizedCosetCoordinate U (g*k.val)) = _
    rw [show normalizedCosetIndex U (g*k.val) = normalizedCosetIndex U g from
      normalizedCosetIndex_mul_subgroup U g h.val,
      show normalizedCosetCoordinate U (g*k.val) = normalizedCosetCoordinate U g * h.val from
      normalizedCosetCoordinate_mul_subgroup U g h.val]
    exact (a (normalizedCosetIndex U g)).property (normalizedCosetCoordinate U g) h

theorem inducedCurry_apply (a : C₀G) (i : Cosets U) (h : U) :
    (inducedCurry U K β a i).val h = a.val (representatives U i * h.val) := rfl

theorem inducedUncurry_apply (a : C₀(Cosets U,B₀)) (g : G) :
    (inducedUncurry U K hKU β a).val g =
      (a (normalizedCosetIndex U g)).val (normalizedCosetCoordinate U g) := rfl

theorem inducedCurry_left_inverse :
    Function.LeftInverse (inducedUncurry U K hKU β) (inducedCurry U K β) := by
  intro a
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro g
  rw [inducedUncurry_apply,inducedCurry_apply,normalizedCosetRep_coordinate]

theorem inducedCurry_right_inverse :
    Function.RightInverse (inducedUncurry U K hKU β) (inducedCurry U K β) := by
  intro a
  apply ZeroAtInftyContinuousMap.ext
  intro i
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro h
  rw [inducedCurry_apply,inducedUncurry_apply,normalizedCosetIndex_mul,normalizedCosetCoordinate_mul]

theorem inducedCurry_norm (a : C₀G) : ‖inducedCurry U K β a‖ = ‖a‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg a)).mpr
    intro i
    change ‖(inducedCurry U K β a i).val.toBCF‖ ≤ ‖a.val‖
    apply (BoundedContinuousFunction.norm_le (norm_nonneg a.val)).mpr
    intro h
    change ‖(inducedCurry U K β a i).val h‖ ≤ ‖a.val‖
    rw [inducedCurry_apply]
    exact a.val.toBCF.norm_coe_le_norm _
  · change ‖a.val.toBCF‖ ≤ _
    apply (BoundedContinuousFunction.norm_le (norm_nonneg (inducedCurry U K β a))).mpr
    intro g
    change ‖a.val g‖ ≤ _
    rw [← normalizedCosetRep_coordinate U g, ← inducedCurry_apply U K β a]
    exact (((inducedCurry U K β a (normalizedCosetIndex U g)).val.toBCF.norm_coe_le_norm
      (normalizedCosetCoordinate U g))).trans
      ((inducedCurry U K β a).toBCF.norm_coe_le_norm (normalizedCosetIndex U g))

def compactInducedStagesEquiv : IsometricStarAlgebraEquiv 𝕜 C₀G C₀(Cosets U,B₀) where
  toLinearIsometryEquiv := {
    toFun := inducedCurry U K β
    invFun := inducedUncurry U K hKU β
    left_inv := inducedCurry_left_inverse U K hKU β
    right_inv := inducedCurry_right_inverse U K hKU β
    map_add' a b := by
      apply ZeroAtInftyContinuousMap.ext
      intro i
      apply Subtype.ext
      apply ZeroAtInftyContinuousMap.ext
      intro h
      change (a+b).val (representatives U i * h.val) =
        a.val (representatives U i * h.val) + b.val (representatives U i * h.val)
      rfl
    map_smul' t a := by
      apply ZeroAtInftyContinuousMap.ext
      intro i
      apply Subtype.ext
      apply ZeroAtInftyContinuousMap.ext
      intro h
      change (t • a).val (representatives U i * h.val) = t • a.val (representatives U i * h.val)
      rfl
    norm_map' := inducedCurry_norm U K β }
  map_mul a b := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro h
    change (a*b).val (representatives U i * h.val) =
      a.val (representatives U i * h.val) * b.val (representatives U i * h.val)
    rfl
  map_star a := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro h
    change (star a).val (representatives U i * h.val) = star (a.val (representatives U i * h.val))
    rfl

def inducedStageOuterAction : IsometricAction 𝕜 G C₀(Cosets U,B₀) :=
  inducedAction (origin U) (representatives U) (representatives_smul U)
    ((compactInducedCoefficientAction (innerInducedAction U K β)).pullbackGroup
      (stabilizerOriginEquiv U).toMonoidHom)

theorem compactInducedStages_equivariant (g : G) (a : C₀G) :
    inducedCurry U K β (compactInducedCoefficientAction β g a) =
      inducedStageOuterAction U K β g (inducedCurry U K β a) := by
  apply ZeroAtInftyContinuousMap.ext
  intro i
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro h
  rw [inducedCurry_apply]
  let k := stabilizerOriginEquiv U (inducedCocycle (origin U) (representatives U)
    (representatives_smul U) g i)
  change a.val (g⁻¹ * (representatives U i * h.val)) =
    (inducedCurry U K β a (g⁻¹ • i)).val (k⁻¹*h)
  rw [inducedCurry_apply]
  congr 1
  change g⁻¹ * (representatives U i * h.val) =
    representatives U (g⁻¹ • i) * ((k.val)⁻¹ * h.val)
  change g⁻¹ * (representatives U i * h.val) =
    representatives U (g⁻¹ • i) *
      (((representatives U i)⁻¹ * g * representatives U (g⁻¹ • i))⁻¹ * h.val)
  group

end InductionInStages

end Bost.KK.Orbit
