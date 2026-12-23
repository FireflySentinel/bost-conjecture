module

public import Bost.Amenable.HigsonKasparovDiracEta
public import Bost.Amenable.HigsonKasparovDiracRotationCompact
public import Bost.Amenable.Asymptotic.EtaClass
public import Bost.Amenable.Asymptotic.EtaUnit

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder unitInterval ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK Join Bost.Statement OAI.Pureness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (c : OddCycle P.obj D)
  (e : c.target.module.hilbert.V ≃ₗᵢ[ℂ] essential F hD)
  (τ : ExtensionLift P H.module)
  (d : Frame P)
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
  (hp : ∀ a y, modelInclusion F hD c.target.module.hilbert e ((c.product a).val y) =
    (rep F hD a * baseProjector F hD + leftSeries F hD d 1 a).val
      (modelInclusion F hD c.target.module.hilbert e y))
  (hps : ∀ a y, modelInclusion F hD c.target.module.hilbert e ((star (c.product a)).val y) =
    (rep F hD (star a) * baseProjector F hD + rightSeries F hD d 1 (star a)).val
      (modelInclusion F hD c.target.module.hilbert e y))

local notation "A" => P.obj.alg.carrier

local instance classesOrderD : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance classesStarOrderD : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance classesPathOrder : PartialOrder D.path.alg.carrier := CStarAlgebra.spectralOrder _
local instance classesPathStarOrder : StarOrderedRing D.path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem continuous_translate_lift (a : A) :
    Continuous fun g : G => multiplierAction H.module g (liftOperator τ a) :=
  H.module.normContinuousEndomorphism_continuous (τ.lift a)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem lift_mul_mem (a b : A) :
    liftOperator τ (a * b) - liftOperator τ a * liftOperator τ b ∈
      range H.compactsInclusion := by
  refine (H.mem_range_compactsInclusion _).mpr ?_
  have h : (H.module.normContinuousEndomorphism (τ.lift a * τ.lift b - τ.lift (a * b))).val ∈
      H.module.hilbert.compactOperators := τ.mul_compact a b
  have h1 : H.module.normContinuousEndomorphism (τ.lift a * τ.lift b - τ.lift (a * b)) =
      liftOperator τ a * liftOperator τ b - liftOperator τ (a * b) :=
    (map_sub H.module.normContinuousEndomorphismsInclusion _ _).trans
      (congrArg (fun z => z - liftOperator τ (a * b))
        (map_mul H.module.normContinuousEndomorphismsInclusion _ _))
  rw [h1] at h
  rw [← neg_sub]
  exact neg_mem h

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem lift_translate_mem (g : G) (a : A) :
    multiplierAction H.module g (liftOperator τ a) -
      liftOperator τ (P.obj.alg.action g a) ∈ range H.compactsInclusion := by
  refine (H.mem_range_compactsInclusion _).mpr ?_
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

include d her hei hL hp hps in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem rotation_mul_mem (a b : A) :
    rotationOperator F hD c e τ hei (a * b) -
        rotationOperator F hD c e τ hei a * rotationOperator F hD c e τ hei b ∈
      range (joinObj H c.target).compactsInclusion := by
  refine ((joinObj H c.target).mem_range_compactsInclusion _).mpr ?_
  have hpstar (a : A) : (c.product (star a)).val - (star (c.product a)).val ∈
      c.target.module.hilbert.compactOperators :=
    (c.target.mem_range_compactsInclusion _).mp (c.product_star_sub_mem a)
  have h22 : (c.product a).val.comp (c.product b).val - (c.product (a * b)).val ∈
      c.target.module.hilbert.compactOperators := by
    have h := neg_mem ((c.target.mem_range_compactsInclusion _).mp (c.product_mul_sub_mem a b))
    change -((c.product (a * b)).val - (c.product a).val.comp (c.product b).val) ∈
      c.target.module.hilbert.compactOperators at h
    rwa [neg_sub] at h
  have h11 : (liftOperator τ a).val.comp (liftOperator τ b).val -
      (liftOperator τ (a * b)).val ∈ H.module.hilbert.compactOperators := by
    have h := neg_mem ((H.mem_range_compactsInclusion _).mp (lift_mul_mem τ a b))
    change -((liftOperator τ (a * b)).val -
      (liftOperator τ a).val.comp (liftOperator τ b).val) ∈ H.module.hilbert.compactOperators at h
    rwa [neg_sub] at h
  have h := rotationDefect_compact F hD c e τ a b h11
    (targetSource_compact F hD c.target.module.hilbert e τ hL a b)
    (liftTarget_mixed F hD c.target.module.hilbert e d her hei τ hL a b)
    (targetProduct_mixed F hD c.target.module.hilbert e d her hei τ hL c.product hp hpstar a b)
    (sourceLift_mixed F hD c.target.module.hilbert e d her τ hL a b)
    (productSource_mixed F hD c.target.module.hilbert e d her τ hL c.product hp a b)
    (sourceTarget_product_compact F hD c.target.module.hilbert e d her hei τ hL c.product hp hps
      a b)
    h22
  rw [← rotationDefect_eq F hD c e τ a b] at h
  change rotationEntry F hD c e τ (a * b) -
    (rotationEntry F hD c e τ a).comp (rotationEntry F hD c e τ b) ∈
      (joinModule H c.target).hilbert.compactOperators
  rw [← neg_sub]
  exact neg_mem h

include hei in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem rotation_star_mem (a : A) :
    rotationOperator F hD c e τ hei (star a) - star (rotationOperator F hD c e τ hei a) ∈
      range (joinObj H c.target).compactsInclusion := by
  refine ((joinObj H c.target).mem_range_compactsInclusion _).mpr ?_
  have h22 : (c.product (star a)).val - (star (c.product a)).val ∈
      c.target.module.hilbert.compactOperators :=
    (c.target.mem_range_compactsInclusion _).mp (c.product_star_sub_mem a)
  have hsin2 : (sinProfile * sinProfile) 0 = 0 := sin4_zero
  have h := block22_compact H c.target _ _ sinProfile_zero sinProfile_zero h22
  have h2 : block22 H c.target (sinProfile * sinProfile)
        ((c.product (star a)).val - (star (c.product a)).val) =
      rotationEntry F hD c e τ (star a) - rotationCoentry F hD c e τ a := by
    unfold rotationEntry rotationCoentry
    rw [rotationValue_sub, sub_self, sub_self, sub_self]
    unfold rotationValue
    have h11 : block11 H c.target (cosProfile * cosProfile) 0 = 0 :=
      map_zero (block11Map H c.target (cosProfile * cosProfile))
    have h12 : block12 H c.target (cosProfile * sinProfile) cosSin_one 0 = 0 :=
      map_zero (block12Map H c.target (cosProfile * sinProfile) cosSin_one)
    have h21 : block21 H c.target (sinProfile * cosProfile) sinCos_zero 0 = 0 :=
      map_zero (block21Map H c.target (sinProfile * cosProfile) sinCos_zero)
    rw [h11, h12, h21, zero_add, zero_add, zero_add]
  have h5 : (rotationOperator F hD c e τ hei (star a) -
        star (rotationOperator F hD c e τ hei a)).val =
      block22 H c.target (sinProfile * sinProfile)
        ((c.product (star a)).val - (star (c.product a)).val) := by
    have h6 := rotationOperator_star F hD c e τ hei a
    refine Eq.trans ?_ h2.symm
    exact congrArg₂ (· - ·) rfl h6
  rw [h5]
  exact h

include d her hei hL hact in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem rotation_translate_mem (g : G) (a : A) :
    multiplierAction (joinObj H c.target).module g (rotationOperator F hD c e τ hei a) -
        rotationOperator F hD c e τ hei (P.obj.alg.action g a) ∈
      range (joinObj H c.target).compactsInclusion :=
  ((joinObj H c.target).mem_range_compactsInclusion _).mpr
    (rotation_translate_compact F hD c e τ d her hei hL hact g a)

include d her hei hL hact in
omit [T2Space G] in
theorem continuous_translate_rotation (a : A) :
    Continuous fun g : G => multiplierAction (joinObj H c.target).module g
      (rotationOperator F hD c e τ hei a) := by
  have h := continuous_conjugate_blocks F hD c e τ d her hei hL hact a
  have h11 : Continuous fun g : G => conjugate H H g (liftOperator τ a).val :=
    continuous_subtype_val.comp (continuous_translate_lift τ a)
  have h22 : Continuous fun g : G => conjugate c.target c.target g (c.product a).val :=
    continuous_subtype_val.comp (c.continuous_orbit_product a)
  refine continuous_induced_rng.mpr ?_
  refine (continuous_rotationValue_comp c h11 h.2 h.1 h22).congr fun g => ?_
  exact (translate_rotationValue c g _ _ _ _).symm

include d her hei hL hp hps hact in
theorem classes_lift_eq_product
    (α : AsymptoticMorphism (suspensionAction P.obj.alg.action 1) H.compacts.alg.action)
    (u : QuasicentralUnit H.compacts.alg.action H.compactsInclusion (range (liftOperator τ)))
    (hα : ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
      H.compactsInclusion (α.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f) (H.compactsInclusion (u.unit t)) * liftOperator τ a)
      atTop (𝓝 0))
    (ψ : AsymptoticMorphism (suspensionAction P.obj.alg.action 1) c.target.compacts.alg.action)
    (hψ : c.IsEta ψ) :
    Quotient.mk (moduleHomotopySetoid P.obj.susp D) ⟨H, α⟩ =
      Quotient.mk (moduleHomotopySetoid P.obj.susp D) ⟨c.target, ψ⟩ := by
  have : P.obj.alg.action.PreservesStar := P.obj.admissible.1
  have : SeparableSpace A := P.obj.admissible.2.2
  have : c.target.compacts.alg.action.StronglyContinuous := c.target.compacts.continuous
  have : H.compacts.alg.action.StronglyContinuous := H.compacts.continuous
  set s := rotationOperator F hD c e τ hei with hs
  have hsc := continuous_translate_rotation F hD c e τ d her hei hL hact
  have hcont : Continuous s := by
    refine continuous_induced_rng.mpr ?_
    exact continuous_rotationEntry F hD c e τ
  have hadd (a b : A) : s (a + b) - (s a + s b) ∈
      range (joinObj H c.target).compactsInclusion := by
    have h : s (a + b) - (s a + s b) = 0 := by
      refine sub_eq_zero.mpr (Subtype.ext ?_)
      exact rotationEntry_add F hD c e τ a b
    rw [h]
    exact ⟨0, map_zero _⟩
  have hsmul (z : ℂ) (a : A) : s (z • a) - z • s a ∈
      range (joinObj H c.target).compactsInclusion := by
    have h : s (z • a) - z • s a = 0 := by
      refine sub_eq_zero.mpr (Subtype.ext ?_)
      exact rotationEntry_smul F hD c e τ z a
    rw [h]
    exact ⟨0, map_zero _⟩
  have hsrange : IsSeparable (range s) := isSeparable_range hcont
  obtain ⟨w⟩ := (joinObj H c.target).exists_quasicentralUnit (range s) hsrange (by
    rintro _ ⟨a, rfl⟩
    exact hsc a)
  obtain ⟨Φ, hΦ⟩ := (joinObj H c.target).exists_centralAsymptoticMorphism s hsc
    (rotation_mul_mem F hD c e τ d her hei hL hp hps) hadd hsmul
    (rotation_star_mem F hD c e τ hei) P.obj.alg.action
    (rotation_translate_mem F hD c e τ d her hei hL hact) w
  have hsa (t : Set.Ici (1 : ℝ)) : IsSelfAdjoint (w.unit t) := by
    obtain ⟨b, hb⟩ := w.positive t
    rw [hb]
    exact IsSelfAdjoint.star_mul_self b
  have hsplit (t : I) (E : HilbertObj D) (Fb : ModuleFiber (joinObj H c.target) t E)
      (q : A → E.module.hilbert.adjointable) (hq : ∀ a, Fb.operatorHom (s a) = q a) :
      ∃ w0 : QuasicentralUnit E.compacts.alg.action E.compactsInclusion (range q),
        ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
          E.compactsInclusion ((compGAlgebra (joinObj H c.target).compacts.alg E.compacts.alg Φ
              Fb.compactsHom Fb.compactsHom_equivariant).map t
              (scalarCoefficientSection f a)) -
            cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w0.unit t)) * q a)
          atTop (𝓝 0) := by
    have : E.compacts.alg.action.StronglyContinuous := E.compacts.continuous
    have hcomm (k : (joinObj H c.target).compacts.alg.carrier) :
        E.compactsInclusion (Fb.compactsHom k) =
          Fb.operatorHom ((joinObj H c.target).compactsInclusion k) := rfl
    obtain ⟨w0, hw0⟩ := exists_restrictedUnit (joinObj H c.target).compacts.alg E.compacts.alg
      (joinObj H c.target).compactsInclusion E.compactsInclusion Fb.compactsHom Fb.operatorHom
      hcomm Fb.continuous_operatorHom Fb.norm_compactsHom_le Fb.compactsHom_equivariant
      (S₁ := range s) (S₂ := range q) (by
        rintro _ ⟨a, rfl⟩
        exact ⟨s a, mem_range_self a, hq a⟩) w
      (fun k => Fb.tendsto_compactsHom_mul (fun t => w.unit t) w.norm_le_one w.approximate k)
    refine ⟨w0, fun f a => ?_⟩
    have h := tendsto_restrictedCentral (joinObj H c.target).compacts.alg E.compacts.alg
      (joinObj H c.target).compactsInclusion E.compactsInclusion Fb.compactsHom Fb.operatorHom
      hcomm Fb.continuous_operatorHom (x := fun t => Φ.map t (scalarCoefficientSection f a))
      (w := fun t => w.unit t) hsa f (hΦ f a)
    rw [hq] at h
    simp only [hw0]
    exact h
  have h0 (a : A) : (joinStart H c.target).operatorHom (s a) = liftOperator τ a := by
    refine (joinStart H c.target).operatorHom_eq fun y => ?_
    let x : (joinModule H c.target).hilbert.V := y
    change (liftOperator τ a).val (joinFirst H c.target x 0) =
      joinFirst H c.target (rotationValue c (liftOperator τ a).val
        (targetMap F hD c.target.module.hilbert e a)
        (sourceMap F hD c.target.module.hilbert e a) (c.product a).val x) 0
    rw [rotationValue_first, ContinuousMap.mul_apply, ContinuousMap.mul_apply, cosProfile_zero,
      sinProfile_zero]
    simp
  have h1 (a : A) : (joinFinish H c.target).operatorHom (s a) = c.product a := by
    refine (joinFinish H c.target).operatorHom_eq fun y => ?_
    let x : (joinModule H c.target).hilbert.V := y
    change (c.product a).val (joinSecond H c.target x 1) =
      joinSecond H c.target (rotationValue c (liftOperator τ a).val
        (targetMap F hD c.target.module.hilbert e a)
        (sourceMap F hD c.target.module.hilbert e a) (c.product a).val x) 1
    rw [rotationValue_second, ContinuousMap.mul_apply, ContinuousMap.mul_apply, cosProfile_one,
      sinProfile_one]
    simp
  obtain ⟨w0, hw0⟩ := hsplit 0 H (joinStart H c.target) (liftOperator τ) h0
  obtain ⟨w1, hw1⟩ := hsplit 1 c.target (joinFinish H c.target) c.product h1
  have hstart : Quotient.mk (moduleHomotopySetoid P.obj.susp D) ⟨H, α⟩ =
      Quotient.mk (moduleHomotopySetoid P.obj.susp D)
        ⟨H, compGAlgebra (joinObj H c.target).compacts.alg H.compacts.alg Φ
          (joinStart H c.target).compactsHom (joinStart H c.target).compactsHom_equivariant⟩ := by
    refine H.classes_eq_of_eqvGen ?_
    refine eqvGen_homotopy_adjointable H.module.hilbert H.compacts.alg
      (multiplierAction H.module) H.compactsInclusion H.compactsInclusion_injective
      H.exists_compactsInclusion_mul H.compactsInclusion_equivariant (liftOperator τ)
      (continuous_translate_lift τ) (lift_mul_mem τ) (fun a b => ?_) (fun z a => ?_)
      (fun a => ?_) P.obj.alg.action (lift_translate_mem τ) (S := range (liftOperator τ))
      (subset_refl _) u w0 α _ hα hw0
    · have h : liftOperator τ (a + b) - (liftOperator τ a + liftOperator τ b) = 0 := by
        rw [liftOperator_add, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩
    · have h : liftOperator τ (z • a) - z • liftOperator τ a = 0 := by
        rw [liftOperator_smul, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩
    · have h : liftOperator τ (star a) - star (liftOperator τ a) = 0 := by
        rw [liftOperator_star, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩
  have hmiddle : Quotient.mk (moduleHomotopySetoid P.obj.susp D)
        ⟨H, compGAlgebra (joinObj H c.target).compacts.alg H.compacts.alg Φ
          (joinStart H c.target).compactsHom (joinStart H c.target).compactsHom_equivariant⟩ =
      Quotient.mk (moduleHomotopySetoid P.obj.susp D)
        ⟨c.target, compGAlgebra (joinObj H c.target).compacts.alg c.target.compacts.alg Φ
          (joinFinish H c.target).compactsHom
          (joinFinish H c.target).compactsHom_equivariant⟩ := by
    refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨?_⟩)
    exact
      { path := ⟨joinObj H c.target, Φ⟩
        start := joinStart H c.target
        finish := joinFinish H c.target
        start_map := fun t a x => (joinStart H c.target).operatorHom_apply
          ((joinObj H c.target).compactsInclusion (Φ.map t a)) x
        finish_map := fun t a x => (joinFinish H c.target).operatorHom_apply
          ((joinObj H c.target).compactsInclusion (Φ.map t a)) x }
  refine hstart.trans (hmiddle.trans ?_)
  obtain ⟨w', hw'⟩ := hψ
  refine c.target.classes_eq_of_eqvGen ?_
  refine eqvGen_homotopy_adjointable c.target.module.hilbert c.target.compacts.alg
    (multiplierAction c.target.module) c.target.compactsInclusion
    c.target.compactsInclusion_injective c.target.exists_compactsInclusion_mul
    c.target.compactsInclusion_equivariant c.product c.continuous_orbit_product
    c.product_mul_sub_mem (fun a b => ?_) (fun z a => ?_) c.product_star_sub_mem
    P.obj.alg.action c.translate_product_sub_mem (S := range c.product) (subset_refl _) w1
    (w'.restrict subset_union_right) _ ψ hw1 hw'
  · have h : c.product (a + b) - (c.product a + c.product b) = 0 := by
      simp only [OddCycle.product, map_add, add_mul, sub_self]
    rw [h]
    exact ⟨0, map_zero _⟩
  · have h : c.product (z • a) - z • c.product a = 0 := by
      simp only [OddCycle.product, map_smul, smul_mul_assoc, sub_self]
    rw [h]
    exact ⟨0, map_zero _⟩

end Bost.Amenable.HigsonKasparov.ProperExtension
