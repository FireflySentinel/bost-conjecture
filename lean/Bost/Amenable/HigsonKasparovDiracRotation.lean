module

public import Bost.Amenable.HigsonKasparovDiracProductDefects
public import Bost.Amenable.HigsonKasparovJoinCompact
public import Bost.Amenable.Asymptotic.EtaCycle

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

local instance rotationOrderD : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance rotationStarOrderD : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance rotationPathOrder : PartialOrder D.path.alg.carrier := CStarAlgebra.spectralOrder _
local instance rotationPathStarOrder : StarOrderedRing D.path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def cosProfile : C(I, ℝ) := ⟨fun r => Real.cos (Real.pi / 2 * r),
  Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)⟩

def sinProfile : C(I, ℝ) := ⟨fun r => Real.sin (Real.pi / 2 * r),
  Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)⟩

theorem cosProfile_one : cosProfile 1 = 0 := by
  change Real.cos (Real.pi / 2 * 1) = 0
  rw [mul_one, Real.cos_pi_div_two]

theorem cosProfile_zero : cosProfile 0 = 1 := by
  change Real.cos (Real.pi / 2 * 0) = 1
  rw [mul_zero, Real.cos_zero]

theorem sinProfile_zero : sinProfile 0 = 0 := by
  change Real.sin (Real.pi / 2 * 0) = 0
  rw [mul_zero, Real.sin_zero]

theorem sinProfile_one : sinProfile 1 = 1 := by
  change Real.sin (Real.pi / 2 * 1) = 1
  rw [mul_one, Real.sin_pi_div_two]

theorem cosSin_one : (cosProfile * sinProfile) 1 = 0 := by
  rw [ContinuousMap.mul_apply, cosProfile_one, zero_mul]

theorem cosSin_zero : (cosProfile * sinProfile) 0 = 0 := by
  rw [ContinuousMap.mul_apply, sinProfile_zero, mul_zero]

theorem sinCos_zero : (sinProfile * cosProfile) 0 = 0 := by
  rw [ContinuousMap.mul_apply, sinProfile_zero, zero_mul]

theorem sinCos_one : (sinProfile * cosProfile) 1 = 0 := by
  rw [ContinuousMap.mul_apply, cosProfile_one, mul_zero]

def rotationValue (K11 : H.module.hilbert.V →L[ℂ] H.module.hilbert.V)
    (K12 : c.target.module.hilbert.V →L[ℂ] H.module.hilbert.V)
    (K21 : H.module.hilbert.V →L[ℂ] c.target.module.hilbert.V)
    (K22 : c.target.module.hilbert.V →L[ℂ] c.target.module.hilbert.V) :
    (joinModule H c.target).hilbert.V →L[ℂ] (joinModule H c.target).hilbert.V :=
  block11 H c.target (cosProfile * cosProfile) K11 +
    block12 H c.target (cosProfile * sinProfile) cosSin_one K12 +
    block21 H c.target (sinProfile * cosProfile) sinCos_zero K21 +
    block22 H c.target (sinProfile * sinProfile) K22

theorem rotationValue_first (K11 K12 K21 K22) (f : (joinModule H c.target).hilbert.V) (r : I) :
    joinFirst H c.target (rotationValue c K11 K12 K21 K22 f) r =
      (((cosProfile * cosProfile) r : ℝ) : ℂ) • K11 (joinFirst H c.target f r) +
        (((cosProfile * sinProfile) r : ℝ) : ℂ) • K12 (joinSecond H c.target f r) := by
  change (((cosProfile * cosProfile) r : ℝ) : ℂ) • K11 (joinFirst H c.target f r) +
    (((cosProfile * sinProfile) r : ℝ) : ℂ) • K12 (joinSecond H c.target f r) + 0 + 0 = _
  rw [add_zero, add_zero]

theorem rotationValue_second (K11 K12 K21 K22) (f : (joinModule H c.target).hilbert.V) (r : I) :
    joinSecond H c.target (rotationValue c K11 K12 K21 K22 f) r =
      (((sinProfile * cosProfile) r : ℝ) : ℂ) • K21 (joinFirst H c.target f r) +
        (((sinProfile * sinProfile) r : ℝ) : ℂ) • K22 (joinSecond H c.target f r) := by
  change 0 + 0 + (((sinProfile * cosProfile) r : ℝ) : ℂ) • K21 (joinFirst H c.target f r) +
    (((sinProfile * sinProfile) r : ℝ) : ℂ) • K22 (joinSecond H c.target f r) = _
  rw [add_zero, zero_add]

def rotationEntry (a : A) :
    (joinModule H c.target).hilbert.V →L[ℂ] (joinModule H c.target).hilbert.V :=
  rotationValue c (liftOperator τ a).val (targetMap F hD c.target.module.hilbert e a)
    (sourceMap F hD c.target.module.hilbert e a) (c.product a).val

def rotationCoentry (a : A) :
    (joinModule H c.target).hilbert.V →L[ℂ] (joinModule H c.target).hilbert.V :=
  rotationValue c (liftOperator τ (star a)).val
    (targetMap F hD c.target.module.hilbert e (star a))
    (sourceMap F hD c.target.module.hilbert e (star a)) (star (c.product a)).val

variable (hei : ∀ x y : c.target.module.hilbert.V, c.target.module.hilbert.inner x y =
  (stinespring F hD).inner (modelInclusion F hD c.target.module.hilbert e x)
    (modelInclusion F hD c.target.module.hilbert e y))

include hei in
theorem rotation_isAdjoint (a : A) :
    (joinModule H c.target).hilbert.IsAdjoint (rotationEntry F hD c e τ a)
      (rotationCoentry F hD c e τ a) := by
  intro f g
  have h11 := block11_inner H c.target (cosProfile * cosProfile) (liftOperator τ a).val
    (liftOperator τ (star a)).val (fun x y => by
      have h := liftOperator_inner τ (star a) x y
      rwa [star_star] at h) f g
  have h22 := block22_inner H c.target (sinProfile * sinProfile) (c.product a).val
    (star (c.product a)).val (c.target.module.hilbert.isAdjoint_star (c.product a)) f g
  have h12 := block12_inner H c.target (cosProfile * sinProfile) cosSin_one cosSin_zero
    (targetMap F hD c.target.module.hilbert e a)
    (sourceMap F hD c.target.module.hilbert e (star a))
    (targetSource_adjoint F hD c.target.module.hilbert e hei a) f g
  have h21 := block_inner_flip H c.target
    (block12 H c.target (sinProfile * cosProfile) sinCos_one
      (targetMap F hD c.target.module.hilbert e (star a)))
    (block21 H c.target (sinProfile * cosProfile) sinCos_zero
      (sourceMap F hD c.target.module.hilbert e a))
    (block12_inner H c.target (sinProfile * cosProfile) sinCos_one sinCos_zero
      (targetMap F hD c.target.module.hilbert e (star a))
      (sourceMap F hD c.target.module.hilbert e a) (fun x y => by
        have h := targetSource_adjoint F hD c.target.module.hilbert e hei (star a) x y
        rwa [star_star] at h)) f g
  have hcs : block12 H c.target (sinProfile * cosProfile) sinCos_one
        (targetMap F hD c.target.module.hilbert e (star a)) =
      block12 H c.target (cosProfile * sinProfile) cosSin_one
        (targetMap F hD c.target.module.hilbert e (star a)) := by
    simp only [mul_comm sinProfile cosProfile]
  have hsc : block21 H c.target (cosProfile * sinProfile) cosSin_zero
        (sourceMap F hD c.target.module.hilbert e (star a)) =
      block21 H c.target (sinProfile * cosProfile) sinCos_zero
        (sourceMap F hD c.target.module.hilbert e (star a)) := by
    simp only [mul_comm sinProfile cosProfile]
  rw [hcs] at h21
  rw [hsc] at h12
  have hl (x y z w q : (joinModule H c.target).hilbert.V) :
      (joinModule H c.target).hilbert.inner (x + y + z + w) q =
        (joinModule H c.target).hilbert.inner x q + (joinModule H c.target).hilbert.inner y q +
          (joinModule H c.target).hilbert.inner z q +
            (joinModule H c.target).hilbert.inner w q := by
    simp only [(joinModule H c.target).hilbert.inner_add_left]
  have hr (x y z w q : (joinModule H c.target).hilbert.V) :
      (joinModule H c.target).hilbert.inner q (x + y + z + w) =
        (joinModule H c.target).hilbert.inner q x + (joinModule H c.target).hilbert.inner q y +
          (joinModule H c.target).hilbert.inner q z +
            (joinModule H c.target).hilbert.inner q w := by
    simp only [(joinModule H c.target).hilbert.inner_add]
  simp only [rotationEntry, rotationCoentry, rotationValue, _root_.add_apply]
  rw [hl, hr, h11, h22, h12, h21]
  abel

def rotationOperator (a : A) : (joinObj H c.target).module.hilbert.adjointable :=
  ⟨rotationEntry F hD c e τ a, rotationCoentry F hD c e τ a, rotation_isAdjoint F hD c e τ hei a⟩

theorem rotationOperator_star (a : A) :
    (star (rotationOperator F hD c e τ hei a)).val = rotationCoentry F hD c e τ a :=
  ((joinModule H c.target).hilbert.isAdjoint_star
    (rotationOperator F hD c e τ hei a)).unique (rotation_isAdjoint F hD c e τ hei a)

end Bost.Amenable.HigsonKasparov.ProperExtension
