module

public import Bost.Analytic.KasparovPathPointwiseOrder
public import Bost.Analytic.HilbertModuleRestriction
public import Bost.Analytic.HilbertModuleCountableGeneration
public import Bost.Analytic.HilbertModuleSeparable
public import Bost.LocallyCompact.KasparovCycle
public import Bost.Analytic.SeparablePathCoefficients

@[expose] public section

noncomputable section
open scoped unitInterval
open Set TopologicalSpace

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : HilbertModule ℂ B)

local instance pathStarOrder : StarOrderedRing C(I,B) :=
  pathCoefficientsPointwiseStarOrdered

local notation "W" => M.sectionHilbertModule (J := I)

def sectionEvaluationLinear (t : I) : C(I,M.V) →L[ℂ] M.V :=
  let L : C(I,M.V) →ₗ[ℂ] M.V := {toFun := fun x => x t,map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}
  L.mkContinuous 1 (fun x => (x.norm_coe_le_norm t).trans_eq (one_mul _).symm)

def vanishingPathVectors : Submodule ℂ C(I,M.V) :=
  (M.sectionEvaluationLinear 1).toLinearMap.ker

omit [PartialOrder B] [StarOrderedRing B] in
theorem mem_vanishingPathVectors (x : C(I,M.V)) : x ∈ M.vanishingPathVectors ↔ x 1=0 :=
  LinearMap.mem_ker

omit [PartialOrder B] [StarOrderedRing B] in
theorem vanishingPathVectors_closed : IsClosed (M.vanishingPathVectors : Set C(I,M.V)) :=
  (M.sectionEvaluationLinear 1).isClosed_ker

local notation "𝒱" => M.vanishingPathVectors

def vanishingPathRight : C(I,B) →ₗ[ℂ] (𝒱) →ₗ[ℂ] (𝒱) :=
  LinearMap.mk₂ ℂ (fun b x => ⟨(W).right b x.val,(M.mem_vanishingPathVectors _).2 (by
    change M.right (b 1) (x.val 1)=0
    rw [(M.mem_vanishingPathVectors _).1 x.property,map_zero])⟩)
    (fun b c x => Subtype.ext (((W).right.flip x.val).map_add b c))
    (fun r b x => Subtype.ext (((W).right.flip x.val).map_smul r b))
    (fun b x y => Subtype.ext (((W).right b).map_add x.val y.val))
    (fun r b x => Subtype.ext (((W).right b).map_smul r x.val))

theorem vanishingPathRight_val (b : C(I,B)) (x : 𝒱) : (M.vanishingPathRight b x).val = (W).right b x.val := rfl

def vanishingPathHilbertModule : HilbertModule ℂ C(I,B) where
  V := ↥(𝒱)
  complete := M.vanishingPathVectors_closed.completeSpace_coe
  right := M.vanishingPathRight.mkContinuous₂ 1 (fun b x => by
    rw [one_mul]
    exact (W).right_bound b x.val)
  right_mul b c x := Subtype.ext (by
    rw [LinearMap.mkContinuous₂_apply,LinearMap.mkContinuous₂_apply,LinearMap.mkContinuous₂_apply,
      M.vanishingPathRight_val,M.vanishingPathRight_val,M.vanishingPathRight_val]
    exact (W).right_mul b c x.val)
  right_bound b x := by
    rw [LinearMap.mkContinuous₂_apply]
    exact (W).right_bound b x.val
  inner x y := (W).inner x.val y.val
  inner_add x y z := (W).inner_add x.val y.val z.val
  inner_smul r x y := (W).inner_smul r x.val y.val
  inner_right x y b := by
    rw [LinearMap.mkContinuous₂_apply]
    exact (W).inner_right x.val y.val b
  inner_star x y := (W).inner_star x.val y.val
  inner_positive x := (W).inner_positive x.val
  inner_norm x := (W).inner_norm x.val
  inner_bound x y := (W).inner_bound x.val y.val

theorem vanishingPath_countablyGenerated [SeparableSpace B] (hM : M.CountablyGenerated) :
    M.vanishingPathHilbertModule.CountablyGenerated := by
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
  let : NormedSpace ℝ M.V := NormedSpace.restrictScalars ℝ ℂ M.V
  let : SeparableSpace M.V := M.separableSpace_of_countablyGenerated hM
  let : SeparableSpace C(I,B) := separableSpace_pathCoefficients
  let : SeparableSpace C(I,M.V) := separableSpace_pathCoefficients
  let : SeparableSpace M.vanishingPathHilbertModule.V := (inferInstance : SeparableSpace ↥(𝒱))
  exact M.vanishingPathHilbertModule.countablyGenerated_of_separableSpace

def vanishingPathEvaluation : M.vanishingPathHilbertModule.V →L[ℂ] M.V :=
  (M.sectionEvaluationLinear 0).comp (𝒱).subtypeL

theorem vanishingPathEvaluation_surjective : Function.Surjective M.vanishingPathEvaluation := by
  intro x
  let f : C(I,M.V) := ⟨fun t => ((1-t.val : ℝ) : ℂ) • x,
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul continuous_const⟩
  have hf : f ∈ (𝒱) := (M.mem_vanishingPathVectors f).2 (by
    change ((1-(1 : I).val : ℝ) : ℂ) • x=0
    simp)
  refine ⟨⟨f,hf⟩,?_⟩
  change ((1-(0 : I).val : ℝ) : ℂ) • x=x
  simp

omit [PartialOrder B] [StarOrderedRing B] in
theorem mapsTo_vanishingPathVectors (T : M.V →L[ℂ] M.V) :
    MapsTo (M.sectionOperator (ContinuousMap.const I T)) (𝒱 : Set C(I,M.V)) (𝒱 : Set C(I,M.V)) := by
  intro x hx
  apply (M.mem_vanishingPathVectors _).2
  change T (x 1)=0
  rw [(M.mem_vanishingPathVectors x).1 hx,map_zero]

def vanishingPathOperator (T : M.V →L[ℂ] M.V) :
    M.vanishingPathHilbertModule.V →L[ℂ] M.vanishingPathHilbertModule.V :=
  (W).restrictOperator (𝒱) (M.sectionOperator (ContinuousMap.const I T)) (M.mapsTo_vanishingPathVectors T)

theorem vanishingPathOperator_apply (T : M.V →L[ℂ] M.V)
    (x : M.vanishingPathHilbertModule.V) (t : I) :
    (M.vanishingPathOperator T x).val t=T (x.val t) := rfl

def vanishingPathAdjointable (T : M.adjointable) : M.vanishingPathHilbertModule.adjointable :=
  ⟨M.vanishingPathOperator T.val,M.vanishingPathOperator (star T).val,
    fun x y => ContinuousMap.ext fun t => M.isAdjoint_star T (x.val t) (y.val t)⟩

def vanishingPathAdjointableHom : M.adjointable →⋆ₐ[ℂ] M.vanishingPathHilbertModule.adjointable where
  toFun := M.vanishingPathAdjointable
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_star' T := Subtype.ext (((M.vanishingPathHilbertModule.isAdjoint_star (M.vanishingPathAdjointable T)).unique
    (show M.vanishingPathHilbertModule.IsAdjoint (M.vanishingPathOperator T.val)
      (M.vanishingPathOperator (star T).val) from
      fun x y => ContinuousMap.ext fun t => M.isAdjoint_star T (x.val t) (y.val t))).symm)
  commutes' _ := Subtype.ext (ContinuousLinearMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl))

end Bost.Analytic.HilbertModule

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)

local instance pathStarOrder : StarOrderedRing C(I,B) :=
  pathCoefficientsPointwiseStarOrdered

local notation "M" => E.hilbert
local notation "W" => E.sectionEquivariantModule (J := I)
local notation "𝒱" => HilbertModule.vanishingPathVectors (M)

def vanishingPathAction (g : G) (x : (𝒱)) : (𝒱) :=
  ⟨(W).act g x.val,((M).mem_vanishingPathVectors _).2 (by
    change E.act g (x.val 1)=0
    rw [((M).mem_vanishingPathVectors _).1 x.property,map_zero])⟩

abbrev vanishingPathEquivariantModule : EquivariantHilbertModule (sectionAction (J := I) β) where
  hilbert := (M).vanishingPathHilbertModule
  act g :=
    { toLinearEquiv :=
        { toFun := E.vanishingPathAction g
          invFun := E.vanishingPathAction g⁻¹
          left_inv x := Subtype.ext (by
            change (W).act g⁻¹ ((W).act g x.val)=x.val
            rw [← (W).act_mul,inv_mul_cancel,(W).act_one])
          right_inv x := Subtype.ext ((W).act_inv g x.val)
          map_add' x y := Subtype.ext (((W).act g).map_add x.val y.val)
          map_smul' r x := Subtype.ext (((W).act g).map_smul r x.val) }
      norm_map' x := ((W).act g).norm_map x.val }
  act_one x := Subtype.ext ((W).act_one x.val)
  act_mul g h x := Subtype.ext ((W).act_mul g h x.val)
  act_right g x b := Subtype.ext ((W).act_right g x.val b)
  act_inner g x y := (W).act_inner g x.val y.val

instance [E.StronglyContinuous] : E.vanishingPathEquivariantModule.StronglyContinuous where
  continuous_orbit x := by
    let f : C(G × I,(M).V) := ⟨fun p => E.act p.1 (x.val p.2),
      E.continuous_act.comp (continuous_fst.prodMk (x.val.continuous.comp continuous_snd))⟩
    have h : Continuous (fun g : G => (W).act g x.val) := f.curry.continuous
    exact h.subtype_mk _

end Bost.Analytic.EquivariantHilbertModule
