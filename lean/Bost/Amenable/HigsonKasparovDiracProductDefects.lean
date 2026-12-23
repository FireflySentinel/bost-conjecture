module

public import Bost.Amenable.HigsonKasparovDiracDefects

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
  (p : P.obj.alg.carrier → H1.adjointable)
  (hp : ∀ a y, modelInclusion F hD H1 e ((p a).val y) =
    (rep F hD a * baseProjector F hD + leftSeries F hD d 1 a).val (modelInclusion F hD H1 e y))
  (hps : ∀ a y, modelInclusion F hD H1 e ((star (p a)).val y) =
    (rep F hD (star a) * baseProjector F hD + rightSeries F hD d 1 (star a)).val
      (modelInclusion F hD H1 e y))

local notation "A" => P.obj.alg.carrier

local instance productOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance productStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] in
theorem modelInclusion_target (a b : A) (y : H1.V) :
    modelInclusion F hD H1 e (sourceMap F hD H1 e a (targetMap F hD H1 e b y)) =
      (rep F hD a * baseProjector F hD * rep F hD b).val (modelInclusion F hD H1 e y) := by
  have h : modelInclusion F hD H1 e (sourceMap F hD H1 e a (targetMap F hD H1 e b y)) =
      (rep F hD a).val (baseIsometry F hD (targetMap F hD H1 e b y)) :=
    modelInclusion_sourceMap F hD H1 e a _
  rw [h, targetMap_apply]
  rfl

include d her hp hL in
theorem productSource_mixed (a b : A) :
    (p a).val.comp (sourceMap F hD H1 e b) - sourceMap F hD H1 e (a * b) ∈
      H.module.hilbert.mixedCompactOperators H1 := by
  let Y := rep F hD a * (baseProjector F hD * rep F hD b - rep F hD b * baseProjector F hD) +
    leftSeries F hD d 1 a * rep F hD b
  have hY : Approximable F hD d Y :=
    Approximable.add F hD d
      (approximable_rep_mul F hD d a (projectorCommutator_compact F hD τ hL b))
      (Approximable.mul_right F hD d (approximable_leftSeries F hD d τ hL 1 a) _)
  refine mem_mixed_of_approximable F hD H1 e d her Y hY _ fun x => ?_
  have hq : (baseProjector F hD).val (baseIsometry F hD x) = baseIsometry F hD x := by
    rw [baseProjector_apply, baseProjection_base]
  have h1 : modelInclusion F hD H1 e (sourceMap F hD H1 e b x) =
      (rep F hD b).val (baseIsometry F hD x) := modelInclusion_sourceMap F hD H1 e b x
  have h2 : modelInclusion F hD H1 e (sourceMap F hD H1 e (a * b) x) =
      (rep F hD a).val ((rep F hD b).val (baseIsometry F hD x)) := by
    refine (modelInclusion_sourceMap F hD H1 e (a * b) x).trans ?_
    rw [map_mul]
    rfl
  have hY1 : Y.val (baseIsometry F hD x) =
      ((rep F hD a).val ((baseProjector F hD).val ((rep F hD b).val (baseIsometry F hD x))) -
          (rep F hD a).val ((rep F hD b).val ((baseProjector F hD).val (baseIsometry F hD x)))) +
        (leftSeries F hD d 1 a).val ((rep F hD b).val (baseIsometry F hD x)) := by
    change (rep F hD a).val ((baseProjector F hD).val ((rep F hD b).val (baseIsometry F hD x)) -
      (rep F hD b).val ((baseProjector F hD).val (baseIsometry F hD x))) + _ = _
    rw [map_sub]
    rfl
  have h3 : modelInclusion F hD H1 e ((p a).val (sourceMap F hD H1 e b x)) =
      (rep F hD a).val ((baseProjector F hD).val ((rep F hD b).val (baseIsometry F hD x))) +
        (leftSeries F hD d 1 a).val ((rep F hD b).val (baseIsometry F hD x)) := by
    rw [hp, h1]
    rfl
  rw [_root_.sub_apply, map_sub, ContinuousLinearMap.comp_apply, h2, h3, hY1, hq]
  abel

include d her hei hp hps hL in
theorem sourceTarget_product_compact (a b : A) :
    (sourceMap F hD H1 e a).comp (targetMap F hD H1 e b) - (p (a * b)).val ∈
      H1.compactOperators := by
  let J := (stinespring F hD).compactClosedStarIdeal
  let Y := rep F hD a * (baseProjector F hD * rep F hD b - rep F hD b * baseProjector F hD) -
    leftSeries F hD d 1 (a * b)
  let Y' := rep F hD (star b) *
      (baseProjector F hD * rep F hD (star a) - rep F hD (star a) * baseProjector F hD) -
    rightSeries F hD d 1 (star (a * b))
  have hY : Approximable F hD d Y :=
    Approximable.sub F hD d
      (approximable_rep_mul F hD d a (projectorCommutator_compact F hD τ hL b))
      (approximable_leftSeries F hD d τ hL 1 (a * b))
  have hY' : Approximable F hD d Y' :=
    Approximable.sub F hD d
      (approximable_rep_mul F hD d (star b) (projectorCommutator_compact F hD τ hL (star a)))
      (approximable_rightSeries F hD d τ hL 1 (star (a * b)))
  refine compact_of_approximable F hD H1 e d her hei Y Y' hY hY' _
    ((sourceMap F hD H1 e (star b)).comp (targetMap F hD H1 e (star a)) -
      (star (p (a * b))).val) (fun x y => ?_) (fun y => ?_) (fun y => ?_)
  · have h1 (u v w : H1.V) : H1.inner (u - v) w = H1.inner u w - H1.inner v w := by
      rw [← H1.inner_star, H1.inner_sub_right, star_sub, H1.inner_star, H1.inner_star]
    change H1.inner (sourceMap F hD H1 e a (targetMap F hD H1 e b x) - (p (a * b)).val x) y =
      H1.inner x (sourceMap F hD H1 e (star b) (targetMap F hD H1 e (star a) y) -
        (star (p (a * b))).val y)
    rw [h1, H1.inner_sub_right]
    congr 1
    · rw [sourceTarget_adjoint F hD H1 e hei, targetSource_adjoint F hD H1 e hei]
    · exact H1.isAdjoint_star (p (a * b)) x y
  · rw [_root_.sub_apply, map_sub, ContinuousLinearMap.comp_apply, modelInclusion_target, hp]
    have h2 : (rep F hD a * baseProjector F hD * rep F hD b) -
        (rep F hD (a * b) * baseProjector F hD + leftSeries F hD d 1 (a * b)) = Y := by
      simp only [Y, map_mul, mul_sub, mul_assoc]
      abel
    exact congrArg (fun T : (stinespring F hD).adjointable =>
      T.val (modelInclusion F hD H1 e y)) h2
  · rw [_root_.sub_apply, map_sub, ContinuousLinearMap.comp_apply, modelInclusion_target, hps]
    have h2 : (rep F hD (star b) * baseProjector F hD * rep F hD (star a)) -
        (rep F hD (star (a * b)) * baseProjector F hD +
          rightSeries F hD d 1 (star (a * b))) = Y' := by
      simp only [Y', star_mul, map_mul, mul_sub, mul_assoc]
      abel
    exact congrArg (fun T : (stinespring F hD).adjointable =>
      T.val (modelInclusion F hD H1 e y)) h2

include d her hei hp hL in
theorem targetProduct_mixed
    (hpstar : ∀ a, (p (star a)).val - (star (p a)).val ∈ H1.compactOperators) (a b : A) :
    (targetMap F hD H1 e a).comp (p b).val - targetMap F hD H1 e (a * b) ∈
      H1.mixedCompactOperators H.module.hilbert := by
  have hsource (u v w : H1.V) : H1.inner (u - v) w = H1.inner u w - H1.inner v w := by
    rw [← H1.inner_star, H1.inner_sub_right, star_sub, H1.inner_star, H1.inner_star]
  have hmem : (star (p b)).val.comp (sourceMap F hD H1 e (star a)) -
      sourceMap F hD H1 e (star b * star a) ∈ H.module.hilbert.mixedCompactOperators H1 := by
    have h1 := productSource_mixed F hD H1 e d her τ hL p hp (star b) (star a)
    have h2 : (star (p b)).val - (p (star b)).val ∈ H1.compactOperators := by
      have h := neg_mem (hpstar b)
      rwa [neg_sub] at h
    have h3 := H.module.hilbert.compact_comp_mem_mixedCompact H1
      (sourceMap F hD H1 e (star a)) (targetMap F hD H1 e a)
      (fun x y => by rw [sourceTarget_adjoint F hD H1 e hei, star_star]) h2
    have h4 := add_mem h1 h3
    rw [ContinuousLinearMap.sub_comp] at h4
    rwa [add_comm, sub_add_sub_cancel] at h4
  refine Join.mem_mixed_adjoint H.module.hilbert H1 _ _ (fun x y => ?_) hmem
  change H1.inner ((star (p b)).val (sourceMap F hD H1 e (star a) x) -
      sourceMap F hD H1 e (star b * star a) x) y =
    H.module.hilbert.inner x (targetMap F hD H1 e a ((p b).val y) -
      targetMap F hD H1 e (a * b) y)
  rw [hsource, H.module.hilbert.inner_sub_right, sourceTarget_adjoint F hD H1 e hei,
    star_mul, star_star, star_star]
  congr 1
  rw [← H1.inner_star, ← H1.isAdjoint_star (p b) y, H1.inner_star,
    sourceTarget_adjoint F hD H1 e hei, star_star]

end Bost.Amenable.HigsonKasparov.ProperExtension
