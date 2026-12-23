module

public import Bost.Amenable.HigsonKasparovDiracRotationProduct
public import Bost.Amenable.HigsonKasparovDiracEquivariance

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder unitInterval

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK Join

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (c : OddCycle P.obj D)
  (e : c.target.module.hilbert.V ≃ₗᵢ[ℂ] essential F hD)
  (τ : ExtensionLift P H.module)

local notation "A" => P.obj.alg.carrier

local instance rotationActionOrderD : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance rotationActionStarOrderD : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance rotationActionPathOrder : PartialOrder D.path.alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance rotationActionPathStarOrder : StarOrderedRing D.path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

theorem translate_rotationValue (g : G) (K11 K12 K21 K22) :
    (joinModule H c.target).translateMap g (rotationValue c K11 K12 K21 K22) =
      rotationValue c (conjugate H H g K11) (conjugate c.target H g K12)
        (conjugate H c.target g K21) (conjugate c.target c.target g K22) := by
  unfold rotationValue
  rw [map_add, map_add, map_add, translate_block11, translate_block12, translate_block21,
    translate_block22]

theorem rotationValue_sub (K11 K12 K21 K22 L11 L12 L21 L22) :
    rotationValue c K11 K12 K21 K22 - rotationValue c L11 L12 L21 L22 =
      rotationValue (H := H) c (K11 - L11) (K12 - L12) (K21 - L21) (K22 - L22) := by
  have h11 : block11 H c.target (cosProfile * cosProfile) (K11 - L11) =
      block11 H c.target (cosProfile * cosProfile) K11 -
        block11 H c.target (cosProfile * cosProfile) L11 :=
    map_sub (block11Map H c.target (cosProfile * cosProfile)) K11 L11
  have h12 : block12 H c.target (cosProfile * sinProfile) cosSin_one (K12 - L12) =
      block12 H c.target (cosProfile * sinProfile) cosSin_one K12 -
        block12 H c.target (cosProfile * sinProfile) cosSin_one L12 :=
    map_sub (block12Map H c.target (cosProfile * sinProfile) cosSin_one) K12 L12
  have h21 : block21 H c.target (sinProfile * cosProfile) sinCos_zero (K21 - L21) =
      block21 H c.target (sinProfile * cosProfile) sinCos_zero K21 -
        block21 H c.target (sinProfile * cosProfile) sinCos_zero L21 :=
    map_sub (block21Map H c.target (sinProfile * cosProfile) sinCos_zero) K21 L21
  have h22 : block22 H c.target (sinProfile * sinProfile) (K22 - L22) =
      block22 H c.target (sinProfile * sinProfile) K22 -
        block22 H c.target (sinProfile * sinProfile) L22 :=
    map_sub (block22Map H c.target (sinProfile * sinProfile)) K22 L22
  unfold rotationValue
  rw [h11, h12, h21, h22]
  abel

theorem continuous_rotationValue_comp {Y : Type*} [TopologicalSpace Y]
    {K11 : Y → H.module.hilbert.V →L[ℂ] H.module.hilbert.V}
    {K12 : Y → c.target.module.hilbert.V →L[ℂ] H.module.hilbert.V}
    {K21 : Y → H.module.hilbert.V →L[ℂ] c.target.module.hilbert.V}
    {K22 : Y → c.target.module.hilbert.V →L[ℂ] c.target.module.hilbert.V}
    (h11 : Continuous K11) (h12 : Continuous K12) (h21 : Continuous K21) (h22 : Continuous K22) :
    Continuous fun y => rotationValue (H := H) c (K11 y) (K12 y) (K21 y) (K22 y) := by
  have a11 : Continuous fun y => block11 H c.target (cosProfile * cosProfile) (K11 y) :=
    (block11Map H c.target (cosProfile * cosProfile)).continuous.comp h11
  have a12 : Continuous fun y => block12 H c.target (cosProfile * sinProfile) cosSin_one (K12 y) :=
    (block12Map H c.target (cosProfile * sinProfile) cosSin_one).continuous.comp h12
  have a21 : Continuous fun y =>
      block21 H c.target (sinProfile * cosProfile) sinCos_zero (K21 y) :=
    (block21Map H c.target (sinProfile * cosProfile) sinCos_zero).continuous.comp h21
  have a22 : Continuous fun y => block22 H c.target (sinProfile * sinProfile) (K22 y) :=
    (block22Map H c.target (sinProfile * sinProfile)).continuous.comp h22
  exact ((a11.add a12).add a21).add a22

variable (d : Frame P)
  (her : ∀ (b : D.alg.carrier) (x : c.target.module.hilbert.V),
    modelInclusion F hD c.target.module.hilbert e (c.target.module.hilbert.right b x) =
      (stinespring F hD).right b (modelInclusion F hD c.target.module.hilbert e x))
  (hei : ∀ x y : c.target.module.hilbert.V, c.target.module.hilbert.inner x y =
    (stinespring F hD).inner (modelInclusion F hD c.target.module.hilbert e x)
      (modelInclusion F hD c.target.module.hilbert e y))
  (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart H.module)
  (hact : ∀ (g : G) (a : P.obj.alg.carrier) (y : c.target.module.hilbert.V)
    (m : (stinespring F hD).V),
    modelInclusion F hD c.target.module.hilbert e y = (rep F hD a).val m →
      modelInclusion F hD c.target.module.hilbert e (c.target.module.act g y) =
        (leftAdjointable F hD (move g ⟨1, a⟩)).val m)

include hD hei in
omit [IsTopologicalGroup G] in
theorem conjugate_target_adjoint (g : G) (a : A) (x : H.module.hilbert.V)
    (y : c.target.module.hilbert.V) :
    c.target.module.hilbert.inner
        (conjugate H c.target g (sourceMap F hD c.target.module.hilbert e (star a)) x) y =
      H.module.hilbert.inner x
        (conjugate c.target H g (targetMap F hD c.target.module.hilbert e a) y) := by
  change c.target.module.hilbert.inner (c.target.module.act g
      (sourceMap F hD c.target.module.hilbert e (star a) (H.module.act g⁻¹ x))) y =
    H.module.hilbert.inner x (H.module.act g
      (targetMap F hD c.target.module.hilbert e a (c.target.module.act g⁻¹ y)))
  have h1 (u v : c.target.module.hilbert.V) : c.target.module.hilbert.inner
      (c.target.module.act g u) v =
        c.target.module.hilbert.inner u (c.target.module.act g⁻¹ v) := by
    have h := c.target.module.act_inner g u (c.target.module.act g⁻¹ v)
    rwa [← c.target.module.act_mul, mul_inv_cancel, c.target.module.act_one, hD] at h
  have h2 (u v : H.module.hilbert.V) : H.module.hilbert.inner u (H.module.act g v) =
      H.module.hilbert.inner (H.module.act g⁻¹ u) v := by
    have h := H.module.act_inner g (H.module.act g⁻¹ u) v
    rwa [← H.module.act_mul, mul_inv_cancel, H.module.act_one, hD] at h
  rw [h1, h2, sourceTarget_adjoint F hD c.target.module.hilbert e hei, star_star]

include d her hei hL hact in
theorem target_equivariance (g : G) (a : A) :
    conjugate c.target H g (targetMap F hD c.target.module.hilbert e a) -
        targetMap F hD c.target.module.hilbert e (P.obj.alg.action g a) ∈
      c.target.module.hilbert.mixedCompactOperators H.module.hilbert := by
  have h : conjugate H c.target g (sourceMap F hD c.target.module.hilbert e (star a)) -
        sourceMap F hD c.target.module.hilbert e (P.obj.alg.action g (star a)) ∈
      H.module.hilbert.mixedCompactOperators c.target.module.hilbert :=
    source_equivariance F hD c.target.module.hilbert e d her τ hL
      (fun g => c.target.module.act g) hact g (star a)
  have : P.obj.alg.action.PreservesStar := P.obj.admissible.1
  refine Join.mem_mixed_adjoint H.module.hilbert c.target.module.hilbert _ _ (fun x y => ?_) h
  have h1 (u v w : c.target.module.hilbert.V) : c.target.module.hilbert.inner (u - v) w =
      c.target.module.hilbert.inner u w - c.target.module.hilbert.inner v w := by
    rw [← c.target.module.hilbert.inner_star, c.target.module.hilbert.inner_sub_right,
      star_sub, c.target.module.hilbert.inner_star, c.target.module.hilbert.inner_star]
  rw [_root_.sub_apply, _root_.sub_apply, h1, H.module.hilbert.inner_sub_right,
    conjugate_target_adjoint F hD c e hei, IsometricAction.PreservesStar.map_star,
    sourceTarget_adjoint F hD c.target.module.hilbert e hei, star_star]

include τ d her hei hL hact in
theorem continuous_conjugate_blocks [LocallyCompactSpace G] [SecondCountableTopology G] (a : A) :
    (Continuous fun g : G => conjugate H c.target g
      (sourceMap F hD c.target.module.hilbert e a)) ∧
    Continuous fun g : G => conjugate c.target H g
      (targetMap F hD c.target.module.hilbert e a) := by
  have := c.target.continuous
  have := c.target.separable
  have hs (b : A) : Continuous fun g : G => conjugate H c.target g
      (sourceMap F hD c.target.module.hilbert e b) :=
    continuous_conjugate_source F hD c.target.module.hilbert e d her τ hL
      (fun g => c.target.module.act g) hact
      (fun g h y => c.target.module.act_mul g h y) (fun y => c.target.module.act_one y)
      (fun y => EquivariantHilbertModule.StronglyContinuous.continuous_orbit
        (E := c.target.module) y) b
  refine ⟨hs a, continuous_iff_continuousAt.mpr fun g₀ =>
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp ((hs (star a)).tendsto g₀))
  refine Join.norm_adjoint_le H.module.hilbert c.target.module.hilbert _ _ fun x y => ?_
  have h1 (u v w : c.target.module.hilbert.V) : c.target.module.hilbert.inner (u - v) w =
      c.target.module.hilbert.inner u w - c.target.module.hilbert.inner v w := by
    rw [← c.target.module.hilbert.inner_star, c.target.module.hilbert.inner_sub_right,
      star_sub, c.target.module.hilbert.inner_star, c.target.module.hilbert.inner_star]
  rw [_root_.sub_apply, _root_.sub_apply, h1, H.module.hilbert.inner_sub_right,
    conjugate_target_adjoint F hD c e hei, conjugate_target_adjoint F hD c e hei]

include d her hei hL hact in
theorem rotation_translate_compact (g : G) (a : A) :
    (joinModule H c.target).translateMap g (rotationEntry F hD c e τ a) -
        rotationEntry F hD c e τ (P.obj.alg.action g a) ∈
      (joinModule H c.target).hilbert.compactOperators := by
  unfold rotationEntry
  rw [translate_rotationValue, rotationValue_sub]
  have hcos2 : (cosProfile * cosProfile) 1 = 0 := cos4_zero
  have hsin2 : (sinProfile * sinProfile) 0 = 0 := sin4_zero
  have h11 : conjugate H H g (liftOperator τ a).val -
      (liftOperator τ (P.obj.alg.action g a)).val ∈ H.module.hilbert.compactOperators := by
    have h := τ.equivariant_compact g a
    have h1 : H.module.normContinuousEndomorphism
          (H.module.normContinuousEndomorphismAction g (τ.lift a) -
            τ.lift (P.obj.alg.action g a)) =
        H.module.normContinuousEndomorphism
            (H.module.normContinuousEndomorphismAction g (τ.lift a)) -
          liftOperator τ (P.obj.alg.action g a) :=
      map_sub H.module.normContinuousEndomorphismsInclusion _ _
    rw [h1] at h
    exact h
  have h22 : conjugate c.target c.target g (c.product a).val -
      (c.product (P.obj.alg.action g a)).val ∈ c.target.module.hilbert.compactOperators :=
    (c.target.mem_range_compactsInclusion _).mp (c.translate_product_sub_mem g a)
  have h21 : conjugate H c.target g (sourceMap F hD c.target.module.hilbert e a) -
        sourceMap F hD c.target.module.hilbert e (P.obj.alg.action g a) ∈
      H.module.hilbert.mixedCompactOperators c.target.module.hilbert :=
    source_equivariance F hD c.target.module.hilbert e d her τ hL
      (fun g => c.target.module.act g) hact g a
  have h12 := target_equivariance F hD c e τ d her hei hL hact g a
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact block11_compact H c.target _ _ cosProfile_one cosProfile_one h11
  · exact block12_compact H c.target _ _ cosProfile_one sinProfile_zero cosSin_one h12
  · exact block21_compact H c.target _ _ sinProfile_zero cosProfile_one sinCos_zero h21
  · exact block22_compact H c.target _ _ sinProfile_zero sinProfile_zero h22

end Bost.Amenable.HigsonKasparov.ProperExtension
