module

public import Bost.Amenable.HigsonKasparovStinespringOperators
public import Bost.Amenable.HigsonKasparovAverage

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "V" => E.hilbert.V
local notation "L" => E.hilbert.adjointable
local notation "M" => stinespring F hD

local instance projectionOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance projectionStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def sandwichValue : (V →L[ℂ] V) →L[ℂ] ((stinespring F hD).V →L[ℂ] (stinespring F hD).V) :=
  ((ContinuousLinearMap.compL ℂ (stinespring F hD).V V (stinespring F hD).V).flip
    (baseProjection F hD)).comp
      ((ContinuousLinearMap.compL ℂ V V (stinespring F hD).V) (baseIsometry F hD))

omit [IsTopologicalGroup G] in
theorem sandwichValue_apply (T : V →L[ℂ] V) (m : (stinespring F hD).V) :
    sandwichValue F hD T m = baseIsometry F hD (T (baseProjection F hD m)) := rfl

omit [IsTopologicalGroup G] in
theorem sandwich_isAdjoint (k : L) :
    (M).IsAdjoint (sandwichValue F hD k.val) (sandwichValue F hD (star k).val) := by
  intro m n
  rw [sandwichValue_apply, sandwichValue_apply, base_adjoint, base_adjoint']
  exact E.hilbert.isAdjoint_star k _ _

def sandwich (k : L) : (stinespring F hD).adjointable :=
  ⟨sandwichValue F hD k.val, sandwichValue F hD (star k).val, sandwich_isAdjoint F hD k⟩

omit [IsTopologicalGroup G] in
theorem sandwich_star (k : L) : star (sandwich F hD k) = sandwich F hD (star k) :=
  Subtype.ext (((M).isAdjoint_star (sandwich F hD k)).unique (sandwich_isAdjoint F hD k))

omit [IsTopologicalGroup G] in
theorem sandwich_mul (k l : L) : sandwich F hD k * sandwich F hD l = sandwich F hD (k * l) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun m => ?_)
  change baseIsometry F hD (k.val (baseProjection F hD
      (baseIsometry F hD (l.val (baseProjection F hD m))))) =
    baseIsometry F hD (k.val (l.val (baseProjection F hD m)))
  rw [baseProjection_base]

omit [IsTopologicalGroup G] in
theorem sandwich_sub (k l : L) :
    sandwich F hD (k - l) = sandwich F hD k - sandwich F hD l := by
  refine Subtype.ext ?_
  change sandwichValue F hD (k.val - l.val) =
    sandwichValue F hD k.val - sandwichValue F hD l.val
  exact map_sub _ _ _

omit [IsTopologicalGroup G] in
theorem sandwich_compact {k : L} (hk : k.val ∈ E.hilbert.compactOperators) :
    (sandwich F hD k).val ∈ (M).compactOperators :=
  E.hilbert.mapsTo_compact (M) (sandwichValue F hD) (fun x y => by
    have h : sandwichValue F hD (E.hilbert.rankOne x y) =
        (M).rankOne (baseIsometry F hD x) (baseIsometry F hD y) := by
      refine ContinuousLinearMap.ext fun m => ?_
      change baseIsometry F hD (E.hilbert.right (E.hilbert.inner y (baseProjection F hD m)) x) =
        (M).right ((M).inner (baseIsometry F hD y) m) (baseIsometry F hD x)
      rw [base_adjoint, baseIsometry_right]
    rw [h]
    exact (M).rankOne_mem_compact _ _) hk

def baseProjector : (stinespring F hD).adjointable := sandwich F hD 1

omit [IsTopologicalGroup G] in
theorem baseProjector_apply (m : (stinespring F hD).V) :
    (baseProjector F hD).val m = baseIsometry F hD (baseProjection F hD m) := rfl

omit [IsTopologicalGroup G] in
theorem baseProjector_star : star (baseProjector F hD) = baseProjector F hD := by
  rw [baseProjector, sandwich_star, star_one]

omit [IsTopologicalGroup G] in
theorem baseProjector_mul : baseProjector F hD * baseProjector F hD = baseProjector F hD := by
  rw [baseProjector, sandwich_mul, mul_one]

omit [IsTopologicalGroup G] in
theorem baseProjection_left (h : CrossedElement P) (z : V) :
    baseProjection F hD (leftValue F hD h (baseIsometry F hD z)) =
      (crossedValue F hD h).val z := by
  rw [baseIsometry_apply, leftValue_state, baseProjection_state]
  change (0 : V) + evaluation F hD
    (Finsupp.single h z + Finsupp.mapDomain h.mul 0) = _
  rw [Finsupp.mapDomain_zero, add_zero, zero_add, evaluation_single]

omit [IsTopologicalGroup G] in
theorem projector_left_projector (h : CrossedElement P) :
    baseProjector F hD * leftAdjointable F hD h * baseProjector F hD =
      sandwich F hD (crossedValue F hD h) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun m => ?_)
  change baseIsometry F hD (baseProjection F hD (leftValue F hD h
      (baseIsometry F hD (baseProjection F hD m)))) =
    baseIsometry F hD ((crossedValue F hD h).val (baseProjection F hD m))
  rw [baseProjection_left]

omit [IsTopologicalGroup G] in
theorem projector_left_sandwich (h : CrossedElement P) (k : L) :
    baseProjector F hD * leftAdjointable F hD h * sandwich F hD k =
      sandwich F hD (crossedValue F hD h * k) := by
  have h1 : baseProjector F hD * sandwich F hD k = sandwich F hD k := by
    rw [baseProjector, sandwich_mul, one_mul]
  rw [← h1, ← mul_assoc, projector_left_projector, sandwich_mul]

omit [IsTopologicalGroup G] in
theorem sandwich_left_projector (h : CrossedElement P) (k : L) :
    sandwich F hD k * leftAdjointable F hD h * baseProjector F hD =
      sandwich F hD (k * crossedValue F hD h) := by
  have h1 : sandwich F hD k * baseProjector F hD = sandwich F hD k := by
    rw [baseProjector, sandwich_mul, mul_one]
  calc sandwich F hD k * leftAdjointable F hD h * baseProjector F hD
      = sandwich F hD k * baseProjector F hD * leftAdjointable F hD h * baseProjector F hD := by
        rw [h1]
    _ = sandwich F hD k *
        (baseProjector F hD * leftAdjointable F hD h * baseProjector F hD) := by
        simp only [mul_assoc]
    _ = sandwich F hD k * sandwich F hD (crossedValue F hD h) := by
        rw [projector_left_projector]
    _ = _ := sandwich_mul F hD _ _

omit [IsTopologicalGroup G] in
theorem crossedValue_star (h : CrossedElement P) :
    star (crossedValue F hD h) = crossedValue F hD h.star := by
  have h1 : E.hilbert.IsAdjoint (crossedValue F hD h).val (crossedValue F hD h.star).val :=
    crossedValue_adjoint F hD h
  exact Subtype.ext ((E.hilbert.isAdjoint_star (crossedValue F hD h)).unique h1)

variable (τ : ExtensionLift P E)
  (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart E)

omit [IsTopologicalGroup G] in
theorem actionOperator_star (g : G) :
    star (actionOperator (E := E) hD g) = actionOperator hD g⁻¹ := by
  have h : E.hilbert.IsAdjoint (actionOperator (E := E) hD g).val
      (actionOperator (E := E) hD g⁻¹).val := by
    intro x y
    change E.hilbert.inner (E.act g x) y = E.hilbert.inner x (E.act g⁻¹ y)
    have h := E.act_inner g x (E.act g⁻¹ y)
    rwa [← E.act_mul, mul_inv_cancel, E.act_one, hD] at h
  exact Subtype.ext ((E.hilbert.isAdjoint_star (actionOperator hD g)).unique h)

omit [IsTopologicalGroup G] in
theorem crossedValue_unit (b : A) :
    crossedValue F hD ⟨1, b⟩ = E.normContinuousEndomorphism (F.map 1 b) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  change (E.normContinuousEndomorphism (F.map 1 b)).val (E.act 1 x) = _
  rw [E.act_one]

theorem operator_translate_inv (g : G) (T : E.NormContinuousEndomorphismAlgebra) :
    E.normContinuousEndomorphism (E.normContinuousEndomorphismAction g⁻¹ T) =
      actionOperator hD g⁻¹ * E.normContinuousEndomorphism T * actionOperator hD g := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  change E.act g⁻¹ ((E.normContinuousEndomorphism T).val (E.act g⁻¹⁻¹ x)) =
    E.act g⁻¹ ((E.normContinuousEndomorphism T).val (E.act g x))
  rw [inv_inv]

theorem defect_identity {Z Q : Type*} [Ring Z] [StarRing Z] [Ring Q] [StarRing Q]
    (q : Z →+* Q) (hq : ∀ z, q (star z) = star (q z)) {X U T F W Y : Z}
    (hX : q X = q (W * Y * U)) (hW : W = star U) (hY : q Y = q (star T * T)) (hF : q F = q T) :
    q X - q (star (F * U) * (F * U)) = 0 := by
  rw [sub_eq_zero, hX, hW]
  simp only [star_mul, map_mul, hq, hY, hF, mul_assoc]

include τ hL in
theorem crossed_defect_compact (h : CrossedElement P) :
    crossedValue F hD (h.star.mul h) - star (crossedValue F hD h) * crossedValue F hD h ∈
      E.hilbert.compactClosedStarIdeal.ideal := by
  let : PartialOrder E.hilbert.adjointable := CStarAlgebra.spectralOrder _
  let : StarOrderedRing E.hilbert.adjointable := CStarAlgebra.spectralOrderedRing _
  let J := E.hilbert.compactClosedStarIdeal
  have hq {x y : L} (hxy : x - y ∈ J.ideal) : J.quotientStarHom x = J.quotientStarHom y := by
    rw [← sub_eq_zero, ← map_sub]
    exact J.quotientStarHom_eq_zero.mpr hxy
  have hm (g : G) (a : A) : J.quotientStarHom (E.normContinuousEndomorphism (F.map g a)) =
      J.quotientStarHom (E.normContinuousEndomorphism (τ.lift a)) :=
    hq ((E.hilbert.mem_compactIdeal _).mpr (hL g a))
  obtain ⟨g, a⟩ := h
  have h2 : (⟨g, a⟩ : CrossedElement P).star.mul ⟨g, a⟩ =
      ⟨1, P.obj.alg.action g⁻¹ (star a * a)⟩ := by
    rw [star_mul_self, map_mul, action_star_apply]
  have h4 : J.quotientStarHom
        (E.normContinuousEndomorphism (τ.lift (P.obj.alg.action g⁻¹ (star a * a)))) =
      J.quotientStarHom (actionOperator hD g⁻¹ *
        E.normContinuousEndomorphism (τ.lift (star a * a)) * actionOperator hD g) := by
    rw [← operator_translate_inv]
    refine (hq ((E.hilbert.mem_compactIdeal _).mpr ?_)).symm
    exact τ.equivariant_compact g⁻¹ (star a * a)
  have h6 : J.quotientStarHom (E.normContinuousEndomorphism (τ.lift (star a * a))) =
      J.quotientStarHom (star (E.normContinuousEndomorphism (τ.lift a)) *
        E.normContinuousEndomorphism (τ.lift a)) := by
    have h7 : E.normContinuousEndomorphism (τ.lift (star a) * τ.lift a) =
        star (E.normContinuousEndomorphism (τ.lift a)) *
          E.normContinuousEndomorphism (τ.lift a) := by
      rw [τ.map_star]
      rfl
    rw [← h7]
    refine (hq ((E.hilbert.mem_compactIdeal _).mpr ?_)).symm
    exact τ.mul_compact (star a) a
  refine J.quotientStarHom_eq_zero.mp ?_
  rw [map_sub, h2, crossedValue_unit]
  exact defect_identity J.quotientStarHom.toRingHom
    (fun z => map_star J.quotientStarHom z) (U := actionOperator hD g)
    ((hm 1 _).trans h4) (actionOperator_star hD g).symm h6 (hm g a)

include τ hL in
theorem commutator_left_compact (h : CrossedElement P) :
    baseProjector F hD * leftAdjointable F hD h -
      leftAdjointable F hD h * baseProjector F hD ∈ (M).compactClosedStarIdeal.ideal := by
  let : PartialOrder (stinespring F hD).adjointable := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (stinespring F hD).adjointable := CStarAlgebra.spectralOrderedRing _
  let J := (M).compactClosedStarIdeal
  have hY (k : CrossedElement P) : leftAdjointable F hD k * baseProjector F hD -
      sandwich F hD (crossedValue F hD k) ∈ J.ideal := by
    set Y := leftAdjointable F hD k * baseProjector F hD -
      sandwich F hD (crossedValue F hD k) with hYdef
    have hYY : star Y * Y = sandwich F hD (crossedValue F hD (k.star.mul k) -
        star (crossedValue F hD k) * crossedValue F hD k) := by
      set v := crossedValue F hD k with hv
      set Λ := leftAdjointable F hD k with hΛ
      set Q := baseProjector F hD with hQ
      have h1 : star Y = Q * leftAdjointable F hD k.star - sandwich F hD (star v) := by
        rw [hYdef, star_sub, star_mul, sandwich_star, hQ, baseProjector_star, hΛ,
          leftAdjointable_star]
      have h2 : Q * leftAdjointable F hD k.star * (Λ * Q) =
          sandwich F hD (crossedValue F hD (k.star.mul k)) := by
        rw [← mul_assoc, mul_assoc Q, hΛ, leftAdjointable_mul, hQ, projector_left_projector]
      have h3 : Q * leftAdjointable F hD k.star * sandwich F hD v =
          sandwich F hD (star v * v) := by
        rw [hQ, projector_left_sandwich, ← crossedValue_star, ← hv]
      have h4 : sandwich F hD (star v) * (Λ * Q) = sandwich F hD (star v * v) := by
        rw [← mul_assoc, hΛ, hQ, sandwich_left_projector]
      have h5 : sandwich F hD (star v) * sandwich F hD v = sandwich F hD (star v * v) :=
        sandwich_mul F hD _ _
      rw [h1, hYdef, sub_mul, mul_sub, mul_sub, h2, h3, h4, h5, sandwich_sub]
      abel
    refine J.quotientStarHom_eq_zero.mp (star_mul_self_eq_zero.mp ?_)
    rw [← map_star, ← map_mul, hYY]
    refine J.quotientStarHom_eq_zero.mpr ((M).mem_compactIdeal _ |>.mpr
      (sandwich_compact F hD ?_))
    exact (E.hilbert.mem_compactIdeal _).mp (crossed_defect_compact F hD τ hL k)
  have h1 := J.star_mem (hY h.star)
  have h2 := hY h
  have h3 : star (leftAdjointable F hD h.star * baseProjector F hD -
        sandwich F hD (crossedValue F hD h.star)) =
      baseProjector F hD * leftAdjointable F hD h -
        sandwich F hD (crossedValue F hD h) := by
    rw [star_sub, star_mul, baseProjector_star, leftAdjointable_star, sandwich_star,
      crossedValue_star, CrossedElement.star_star]
  rw [h3] at h1
  have h4 := J.ideal.sub_mem h1 h2
  rwa [sub_sub_sub_cancel_right] at h4

end Bost.Amenable.HigsonKasparov.ProperExtension
