module

public import Bost.Amenable.HigsonKasparovDiracRotationAction
public import Bost.Amenable.Asymptotic.EtaClass
public import Bost.Amenable.Asymptotic.EtaUnit

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder unitInterval ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK Join Bost.Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (c : OddCycle P.obj D)
  (e : c.target.module.hilbert.V ≃ₗᵢ[ℂ] essential F hD)
  (τ : ExtensionLift P H.module)

local notation "A" => P.obj.alg.carrier

local instance etaOrderD : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance etaStarOrderD : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance etaPathOrder : PartialOrder D.path.alg.carrier := CStarAlgebra.spectralOrder _
local instance etaPathStarOrder : StarOrderedRing D.path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

theorem rotationValue_add (K11 K12 K21 K22 L11 L12 L21 L22) :
    rotationValue (H := H) c (K11 + L11) (K12 + L12) (K21 + L21) (K22 + L22) =
      rotationValue c K11 K12 K21 K22 + rotationValue c L11 L12 L21 L22 := by
  have h := rotationValue_sub (H := H) c (K11 + L11) (K12 + L12) (K21 + L21) (K22 + L22)
    L11 L12 L21 L22
  simp only [add_sub_cancel_right] at h
  rw [← h, sub_add_cancel]

theorem rotationValue_smul (z : ℂ) (K11 K12 K21 K22) :
    rotationValue (H := H) c (z • K11) (z • K12) (z • K21) (z • K22) =
      z • rotationValue c K11 K12 K21 K22 := by
  have h11 : block11 H c.target (cosProfile * cosProfile) (z • K11) =
      z • block11 H c.target (cosProfile * cosProfile) K11 :=
    (block11Map H c.target (cosProfile * cosProfile)).map_smul z K11
  have h12 : block12 H c.target (cosProfile * sinProfile) cosSin_one (z • K12) =
      z • block12 H c.target (cosProfile * sinProfile) cosSin_one K12 :=
    (block12Map H c.target (cosProfile * sinProfile) cosSin_one).map_smul z K12
  have h21 : block21 H c.target (sinProfile * cosProfile) sinCos_zero (z • K21) =
      z • block21 H c.target (sinProfile * cosProfile) sinCos_zero K21 :=
    (block21Map H c.target (sinProfile * cosProfile) sinCos_zero).map_smul z K21
  have h22 : block22 H c.target (sinProfile * sinProfile) (z • K22) =
      z • block22 H c.target (sinProfile * sinProfile) K22 :=
    (block22Map H c.target (sinProfile * sinProfile)).map_smul z K22
  unfold rotationValue
  rw [h11, h12, h21, h22]
  simp only [smul_add]

theorem liftOperator_add (a b : A) :
    liftOperator τ (a + b) = liftOperator τ a + liftOperator τ b := by
  unfold liftOperator
  rw [map_add]
  exact map_add H.module.normContinuousEndomorphismsInclusion _ _

theorem liftOperator_smul (z : ℂ) (a : A) : liftOperator τ (z • a) = z • liftOperator τ a := by
  unfold liftOperator
  rw [map_smul]
  exact map_smul H.module.normContinuousEndomorphismsInclusion _ _

theorem continuous_liftOperator : Continuous fun a : A => (liftOperator τ a).val :=
  continuous_subtype_val.comp
    ((AddMonoidHomClass.continuous_of_bound H.module.normContinuousEndomorphismsInclusion 1
      fun x => by
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le
          H.module.normContinuousEndomorphismsInclusion.toNonUnitalStarAlgHom x).comp
      τ.lift.continuous)

omit [IsTopologicalGroup G] in
theorem targetMap_add (a b : A) :
    targetMap F hD c.target.module.hilbert e (a + b) =
      targetMap F hD c.target.module.hilbert e a +
        targetMap F hD c.target.module.hilbert e b := by
  unfold targetMap
  rw [map_add]
  exact (congrArg _ (ContinuousLinearMap.add_comp _ _ _)).trans
    (ContinuousLinearMap.comp_add _ _ _)

omit [IsTopologicalGroup G] in
theorem targetMap_smul (z : ℂ) (a : A) :
    targetMap F hD c.target.module.hilbert e (z • a) =
      z • targetMap F hD c.target.module.hilbert e a := by
  unfold targetMap
  rw [map_smul]
  exact (congrArg _ (ContinuousLinearMap.smul_comp _ _ _)).trans
    (ContinuousLinearMap.comp_smul _ _ _)

omit [IsTopologicalGroup G] in
theorem continuous_targetMap :
    Continuous fun a : A => targetMap F hD c.target.module.hilbert e a := by
  have h : Continuous fun a : A => (rep F hD a).val :=
    continuous_subtype_val.comp (continuous_rep F hD)
  exact continuous_const.clm_comp (h.clm_comp continuous_const)

theorem continuous_rotationEntry : Continuous fun a : A => rotationEntry F hD c e τ a := by
  have hp : Continuous fun a : A => (c.product a).val :=
    continuous_subtype_val.comp (c.continuous_representation.mul continuous_const)
  exact continuous_rotationValue_comp c (continuous_liftOperator τ)
    (continuous_targetMap F hD c e) (sourceMap F hD c.target.module.hilbert e).continuous hp

theorem rotationEntry_add (a b : A) :
    rotationEntry F hD c e τ (a + b) =
      rotationEntry F hD c e τ a + rotationEntry F hD c e τ b := by
  have h1 : (liftOperator τ (a + b)).val = (liftOperator τ a).val + (liftOperator τ b).val := by
    rw [liftOperator_add]
    rfl
  have h2 : (c.product (a + b)).val = (c.product a).val + (c.product b).val := by
    have h : c.product (a + b) = c.product a + c.product b := by
      simp only [OddCycle.product, map_add, add_mul]
    rw [h]
    rfl
  unfold rotationEntry
  rw [h1, h2, targetMap_add, map_add, rotationValue_add]

theorem rotationEntry_smul (z : ℂ) (a : A) :
    rotationEntry F hD c e τ (z • a) = z • rotationEntry F hD c e τ a := by
  have h1 : (liftOperator τ (z • a)).val = z • (liftOperator τ a).val := by
    rw [liftOperator_smul]
    rfl
  have h2 : (c.product (z • a)).val = z • (c.product a).val := by
    have h : c.product (z • a) = z • c.product a := by
      simp only [OddCycle.product, map_smul, smul_mul_assoc]
    rw [h]
    rfl
  unfold rotationEntry
  rw [h1, h2, targetMap_smul, map_smul, rotationValue_smul]

end Bost.Amenable.HigsonKasparov.ProperExtension
