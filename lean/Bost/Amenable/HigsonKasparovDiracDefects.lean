module

public import Bost.Amenable.HigsonKasparovDiracMixed
public import Bost.Amenable.HigsonKasparovDiracAdjoint

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (H1 : HilbertModule.{0, u, u} ℂ D.alg.carrier)
  (e : H1.V ≃ₗᵢ[ℂ] essential F hD)
  (d : Frame P)
  (her : ∀ (b : D.alg.carrier) (x : H1.V),
    modelInclusion F hD H1 e (H1.right b x) =
      (stinespring F hD).right b (modelInclusion F hD H1 e x))
  (hei : ∀ x y : H1.V, H1.inner x y =
    (stinespring F hD).inner (modelInclusion F hD H1 e x) (modelInclusion F hD H1 e y))
  (τ : ExtensionLift P H.module)
  (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart H.module)

local notation "A" => P.obj.alg.carrier

local instance defectsOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance defectsStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def liftOperator (a : A) : H.module.hilbert.adjointable :=
  H.module.normContinuousEndomorphism (τ.lift a)

theorem liftOperator_star (a : A) :
    star (liftOperator τ a) = liftOperator τ (star a) := by
  change star (H.module.normContinuousEndomorphism (τ.lift a)) =
    H.module.normContinuousEndomorphism (τ.lift (star a))
  rw [τ.map_star]
  exact (map_star H.module.normContinuousEndomorphismsInclusion _).symm

theorem liftOperator_inner (a : A) (x y : H.module.hilbert.V) :
    H.module.hilbert.inner ((liftOperator τ (star a)).val x) y =
      H.module.hilbert.inner x ((liftOperator τ a).val y) := by
  have h := H.module.hilbert.isAdjoint_star (liftOperator τ (star a)) x y
  rwa [liftOperator_star, star_star] at h

include hei in
omit [IsTopologicalGroup G] in
theorem sourceTarget_adjoint (a : A) (x : H.module.hilbert.V) (y : H1.V) :
    H1.inner (sourceMap F hD H1 e a x) y =
      H.module.hilbert.inner x (targetMap F hD H1 e (star a) y) :=
  inner_of_model F hD H1 (modelInclusion F hD H1 e) hei a x _ y
    (modelInclusion_sourceMap F hD H1 e a x) _ (targetMap_apply F hD H1 e (star a) y)

include hei in
omit [IsTopologicalGroup G] in
theorem targetSource_adjoint (a : A) (y : H1.V) (x : H.module.hilbert.V) :
    H.module.hilbert.inner (targetMap F hD H1 e a y) x =
      H1.inner y (sourceMap F hD H1 e (star a) x) := by
  refine inner_flip H1 _ y x _ ?_
  rw [sourceTarget_adjoint F hD H1 e hei, star_star]

omit [IsTopologicalGroup G] in
theorem targetMap_sourceMap (a b : A) (x : H.module.hilbert.V) :
    targetMap F hD H1 e a (sourceMap F hD H1 e b x) =
      (H.module.normContinuousEndomorphism (F.map 1 (a * b))).val x := by
  have h : modelInclusion F hD H1 e (sourceMap F hD H1 e b x) =
      (rep F hD b).val (baseIsometry F hD x) := modelInclusion_sourceMap F hD H1 e b x
  rw [targetMap_apply, h]
  have h1 : (rep F hD a).val ((rep F hD b).val (baseIsometry F hD x)) =
      leftValue F hD ⟨1, a * b⟩ (baseIsometry F hD x) := by
    change (rep F hD a * rep F hD b).val (baseIsometry F hD x) = (rep F hD (a * b)).val _
    rw [map_mul]
  rw [h1, baseProjection_left, crossedValue_unit]

include hL in
theorem targetSource_compact (a b : A) :
    (targetMap F hD H1 e a).comp (sourceMap F hD H1 e b) - (liftOperator τ (a * b)).val ∈
      H.module.hilbert.compactOperators := by
  have h1 : (H.module.normContinuousEndomorphism (F.map 1 (a * b) - τ.lift (a * b))).val ∈
      H.module.hilbert.compactOperators := hL 1 (a * b)
  refine (congrArg (· ∈ H.module.hilbert.compactOperators)
    (ContinuousLinearMap.ext fun x => ?_)).mp h1
  have h2 : H.module.normContinuousEndomorphism (F.map 1 (a * b) - τ.lift (a * b)) =
      H.module.normContinuousEndomorphism (F.map 1 (a * b)) - liftOperator τ (a * b) :=
    map_sub H.module.normContinuousEndomorphismsInclusion _ _
  rw [h2, _root_.sub_apply, ContinuousLinearMap.comp_apply, targetMap_sourceMap]
  rfl

include τ hL in
theorem projectorCommutator_compact (b : A) :
    baseProjector F hD * rep F hD b - rep F hD b * baseProjector F hD ∈
      (stinespring F hD).compactClosedStarIdeal.ideal :=
  commutator_left_compact F hD τ hL ⟨1, b⟩

include d her hL in
theorem sourceLift_mixed (a b : A) :
    (sourceMap F hD H1 e a).comp (liftOperator τ b).val - sourceMap F hD H1 e (a * b) ∈
      H.module.hilbert.mixedCompactOperators H1 := by
  let k : H.module.hilbert.adjointable :=
    liftOperator τ b - H.module.normContinuousEndomorphism (F.map 1 b)
  have hk : k.val ∈ H.module.hilbert.compactOperators := by
    have h1 : (H.module.normContinuousEndomorphism (F.map 1 b - τ.lift b)).val ∈
        H.module.hilbert.compactOperators := hL 1 b
    have h2 : k = -H.module.normContinuousEndomorphism (F.map 1 b - τ.lift b) := by
      have h3 : H.module.normContinuousEndomorphism (F.map 1 b - τ.lift b) =
          H.module.normContinuousEndomorphism (F.map 1 b) - liftOperator τ b :=
        map_sub H.module.normContinuousEndomorphismsInclusion _ _
      rw [h3, neg_sub]
    rw [h2]
    exact neg_mem h1
  let J := (stinespring F hD).compactClosedStarIdeal
  have hsand : sandwich F hD k ∈ J.ideal :=
    ((stinespring F hD).mem_compactIdeal _).mpr (sandwich_compact F hD hk)
  let Y := rep F hD a * (sandwich F hD k + (baseProjector F hD * rep F hD b -
    rep F hD b * baseProjector F hD) * baseProjector F hD)
  have hY : Approximable F hD d Y := approximable_rep_mul F hD d a
    (J.ideal.add_mem hsand (J.ideal.mul_mem_right _ _
      (projectorCommutator_compact F hD τ hL b)))
  refine mem_mixed_of_approximable F hD H1 e d her Y hY _ fun x => ?_
  have hb (z : H.module.hilbert.V) : baseProjection F hD (baseIsometry F hD z) = z :=
    baseProjection_base F hD z
  have hq (z : H.module.hilbert.V) : (baseProjector F hD).val (baseIsometry F hD z) =
      baseIsometry F hD z := by
    rw [baseProjector_apply, hb]
  have hc : (baseProjector F hD).val ((rep F hD b).val (baseIsometry F hD x)) =
      baseIsometry F hD ((H.module.normContinuousEndomorphism (F.map 1 b)).val x) := by
    rw [baseProjector_apply]
    refine congrArg (baseIsometry F hD) ?_
    exact (baseProjection_left F hD ⟨1, b⟩ x).trans
      (congrArg (fun T : H.module.hilbert.adjointable => T.val x) (crossedValue_unit F hD b))
  have hs : (sandwich F hD k).val (baseIsometry F hD x) =
      baseIsometry F hD ((liftOperator τ b).val x) -
        baseIsometry F hD ((H.module.normContinuousEndomorphism (F.map 1 b)).val x) := by
    change baseIsometry F hD (k.val (baseProjection F hD (baseIsometry F hD x))) = _
    rw [hb, ← map_sub]
    rfl
  have hY1 : Y.val (baseIsometry F hD x) =
      (rep F hD a).val (baseIsometry F hD ((liftOperator τ b).val x)) -
        (rep F hD a).val ((rep F hD b).val (baseIsometry F hD x)) := by
    change (rep F hD a).val ((sandwich F hD k).val (baseIsometry F hD x) +
      ((baseProjector F hD).val ((rep F hD b).val
          ((baseProjector F hD).val (baseIsometry F hD x))) -
        (rep F hD b).val ((baseProjector F hD).val
          ((baseProjector F hD).val (baseIsometry F hD x))))) = _
    rw [hq, hq, hc, hs, ← map_sub (rep F hD a).val]
    refine congrArg (rep F hD a).val ?_
    exact sub_add_sub_cancel _ _ _
  have hab : (rep F hD (a * b)).val (baseIsometry F hD x) =
      (rep F hD a).val ((rep F hD b).val (baseIsometry F hD x)) := by
    rw [map_mul]
    rfl
  rw [_root_.sub_apply, map_sub, ContinuousLinearMap.comp_apply,
    modelInclusion_sourceMap, modelInclusion_sourceMap, hab, hY1]

include d her hei hL in
theorem liftTarget_mixed (a b : A) :
    (liftOperator τ a).val.comp (targetMap F hD H1 e b) - targetMap F hD H1 e (a * b) ∈
      H1.mixedCompactOperators H.module.hilbert := by
  refine Join.mem_mixed_adjoint H.module.hilbert H1 _ _ (fun x y => ?_)
    (sourceLift_mixed F hD H1 e d her τ hL (star b) (star a))
  have h1 (u v w : H1.V) : H1.inner (u - v) w = H1.inner u w - H1.inner v w := by
    rw [← H1.inner_star, H1.inner_sub_right, star_sub, H1.inner_star, H1.inner_star]
  change H1.inner (sourceMap F hD H1 e (star b) ((liftOperator τ (star a)).val x) -
      sourceMap F hD H1 e (star b * star a) x) y =
    H.module.hilbert.inner x ((liftOperator τ a).val (targetMap F hD H1 e b y) -
      targetMap F hD H1 e (a * b) y)
  rw [h1, H.module.hilbert.inner_sub_right, sourceTarget_adjoint F hD H1 e hei,
    sourceTarget_adjoint F hD H1 e hei, star_star, liftOperator_inner, star_mul,
    star_star, star_star]

end Bost.Amenable.HigsonKasparov.ProperExtension
