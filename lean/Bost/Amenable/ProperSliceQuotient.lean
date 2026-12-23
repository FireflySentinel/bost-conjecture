module

public import Bost.Analytic.ClosedStarIdealQuotientMap
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped NNReal CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {A : Type*} [NonUnitalCStarAlgebra A]

local notation "U" => Unitization ℂ A
local notation "ClosedStarIdeal" => OAI.Pureness.ClosedStarIdeal

structure SliceIdeal (A : Type*) [NonUnitalCStarAlgebra A] where
  ideal : ClosedStarIdeal (Unitization ℂ A)
  fst_zero : ∀ x ∈ ideal.ideal, x.fst = 0

namespace SliceIdeal

variable (J : SliceIdeal A)

abbrev Q := J.ideal.Quotient

def augmentation : J.Q →⋆ₐ[ℂ] ℂ where
  toAlgHom := J.ideal.ideal.ringCon.liftₐ (Unitization.fstHom ℂ A) (by
    intro a b hab
    rw [TwoSidedIdeal.rel_iff] at hab
    change a.fst = b.fst
    have h := J.fst_zero (a-b) hab
    exact sub_eq_zero.mp h)
  map_star' x := by
    obtain ⟨a,rfl⟩ := J.ideal.quotientMap_surjective x
    rfl

theorem augmentation_mk (x : U) : J.augmentation (J.ideal.quotientStarHom x) = x.fst := rfl

def fiberSubalgebra : NonUnitalStarSubalgebra ℂ J.Q where
  carrier := {x | J.augmentation x = 0}
  zero_mem' := map_zero _
  add_mem' {a b} h₁ h₂ := by
    change J.augmentation a = 0 at h₁
    change J.augmentation b = 0 at h₂
    change J.augmentation (a+b)=0
    rw [map_add,h₁,h₂,add_zero]
  mul_mem' {a b} h₁ h₂ := by
    change J.augmentation a = 0 at h₁
    change J.augmentation b = 0 at h₂
    change J.augmentation (a*b)=0
    rw [map_mul,h₁,h₂,mul_zero]
  smul_mem' r a h := by
    change J.augmentation a=0 at h
    change J.augmentation (r • a)=0
    rw [map_smul,h,smul_zero]
  star_mem' {a} h := by
    change J.augmentation a=0 at h
    change J.augmentation (star a)=0
    rw [map_star,h,star_zero]

abbrev Fiber := ↥J.fiberSubalgebra

instance fiberCompleteSpace : CompleteSpace J.Fiber := by
  have hc : Continuous J.augmentation := ((J.augmentation : J.Q →ₗ[ℂ] ℂ).mkContinuous 1
    (fun x => (NonUnitalStarAlgHom.norm_apply_le J.augmentation.toNonUnitalStarAlgHom x).trans_eq (one_mul _).symm)).continuous
  have h : IsClosed (J.fiberSubalgebra : Set J.Q) := isClosed_eq hc continuous_const
  exact h.completeSpace_coe

instance fiberCStar : NonUnitalCStarAlgebra J.Fiber where
  norm_mul_self_le a := CStarRing.norm_mul_self_le a.val

def fiberHom : A →⋆ₙₐ[ℂ] J.Fiber where
  toFun a := ⟨J.ideal.quotientStarHom (a : U), by
    change J.augmentation (J.ideal.quotientStarHom (a : U))=0
    exact J.augmentation_mk _⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp [Unitization.inr_add]
  map_mul' a b := by apply Subtype.ext; simp [Unitization.inr_mul]
  map_smul' r a := by apply Subtype.ext; simp [Unitization.inr_smul]
  map_star' a := by
    apply Subtype.ext
    change J.ideal.quotientStarHom ((star a : A) : U) = star (J.ideal.quotientStarHom (a : U))
    rw [Unitization.inr_star,map_star]

theorem fiberHom_eq_zero (a : A) : J.fiberHom a = 0 ↔ (a : U) ∈ J.ideal.ideal := by
  rw [← J.ideal.quotientStarHom_eq_zero]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem fiberHom_surjective : Function.Surjective J.fiberHom := by
  intro x
  obtain ⟨a,ha⟩ := J.ideal.quotientMap_surjective x.val
  have hf : a.fst = 0 := by
    have hx := x.property
    change J.augmentation x.val = 0 at hx
    have ha' : J.ideal.quotientStarHom a = x.val := ha
    rw [← ha',J.augmentation_mk] at hx
    exact hx
  refine ⟨a.snd, Subtype.ext ?_⟩
  change J.ideal.quotientStarHom (a.snd : U) = x.val
  rw [show (a.snd : U) = a from Unitization.ext hf.symm rfl]
  exact ha

theorem fiberHom_norm_le (a : A) : ‖J.fiberHom a‖ ≤ ‖a‖ := by
  change ‖J.ideal.quotientStarHom (a : U)‖ ≤ ‖a‖
  exact (J.ideal.quotientMap_norm_le (a : U)).trans_eq (Unitization.norm_inr _)

theorem fiberHom_norm_lt_rep (x : J.Fiber) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, J.fiberHom a=x ∧ ‖a‖ < ‖x‖+ε := by
  obtain ⟨a,ha,han⟩ := J.ideal.quotient_norm_lt_rep x.val hε
  have hf : a.fst=0 := by
    have hx := x.property
    change J.augmentation x.val = 0 at hx
    have ha' : J.ideal.quotientStarHom a = x.val := ha
    rw [← ha',J.augmentation_mk] at hx
    exact hx
  have he : (a.snd : U)=a := Unitization.ext hf.symm rfl
  refine ⟨a.snd,Subtype.ext ?_,?_⟩
  · change J.ideal.quotientStarHom (a.snd : U) = x.val
    rw [he]
    exact ha
  · rw [← Unitization.norm_inr (𝕜 := ℂ),he]
    exact han

instance fiberSeparableSpace [SeparableSpace A] : SeparableSpace J.Fiber :=
  J.fiberHom_surjective.denseRange.separableSpace ((J.fiberHom : A →ₗ[ℂ] J.Fiber).mkContinuous 1
    (fun a => (J.fiberHom_norm_le a).trans_eq (one_mul _).symm)).continuous

end SliceIdeal
end Bost.Amenable.HigsonKasparov
