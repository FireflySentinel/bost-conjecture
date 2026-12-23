module

public import Bost.Amenable.ProperSliceCentralIdeal

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

universe u v
variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "U" => Unitization ℂ A
local notation "X" => P.space
local notation "α₀" => P.obj.alg.action

def centerTranslate (g : G) (f : C₀(X,ℂ)) : C₀(X,ℂ) where
  toFun := fun x => f (g⁻¹ • x)
  continuous_toFun := f.continuous.comp (continuous_const_smul _)
  zero_at_infty' := (ZeroAtInftyContinuousMapClass.zero_at_infty f).comp
    (Homeomorph.smul (α := X) g⁻¹).isClosedEmbedding.tendsto_cocompact

theorem centerTranslate_apply (g : G) (f : C₀(X,ℂ)) (x : X) : P.centerTranslate g f x=f (g⁻¹ • x) := rfl

theorem centerHom_translate (g : G) (f : C₀(X,ℂ)) : α₀ g (P.centerHom f)=P.centerHom (P.centerTranslate g f) :=
  P.equivariant g f _ (P.centerTranslate_apply g f)

def actionStarHom (g : G) : A →⋆ₙₐ[ℂ] A where
  toFun := α₀ g
  map_zero' := map_zero (α₀ g)
  map_add' := map_add (α₀ g)
  map_mul' := map_mul (α₀ g)
  map_smul' := (α₀).map_smul g
  map_star' := IsometricAction.PreservesStar.map_star (α := α₀) g

def actionUnit (g : G) : U →⋆ₐ[ℂ] U := Unitization.starMap (P.actionStarHom g)

theorem actionUnit_inr (g : G) (a : A) : P.actionUnit g (a : U)=(α₀ g a : U) := by
  unfold actionUnit
  rw [Unitization.starMap_apply]
  simp [actionStarHom]

theorem actionUnit_continuous (g : G) : Continuous (P.actionUnit g) :=
  ((P.actionUnit g : U →ₗ[ℂ] U).mkContinuous 1
    (fun x => (NonUnitalStarAlgHom.norm_apply_le (P.actionUnit g).toNonUnitalStarAlgHom x).trans_eq (one_mul _).symm)).continuous

theorem sliceSpan_action (S T : Set X) (g : G) (hST : ∀ x ∈ T, g⁻¹ • x ∈ S)
    {a : U} (ha : a ∈ P.sliceSpan S) : P.actionUnit g a ∈ P.sliceSpan T := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f,hf,b,rfl⟩ := ha
    have he : P.actionUnit g (P.centerUnit f)=P.centerUnit (P.centerTranslate g f) := by
      unfold centerUnit
      rw [P.actionUnit_inr,P.centerHom_translate]
    rw [map_mul,he]
    exact P.sliceGenerator_mem T (P.centerTranslate g f) (fun x hx => hf (g⁻¹ • x) (hST x hx)) _
  | zero => rw [map_zero]; exact (P.sliceSpan T).zero_mem
  | add a b ha hb h₁ h₂ => rw [map_add]; exact (P.sliceSpan T).add_mem h₁ h₂
  | smul r a ha h => rw [map_smul]; exact (P.sliceSpan T).smul_mem r h

theorem sliceClosure_action (S T : Set X) (g : G) (hST : ∀ x ∈ T, g⁻¹ • x ∈ S)
    {a : U} (ha : a ∈ P.sliceClosure S) : P.actionUnit g a ∈ P.sliceClosure T := by
  have hc : IsClosed {z : U | P.actionUnit g z ∈ P.sliceClosure T} :=
    (P.sliceSpan T).isClosed_topologicalClosure.preimage (P.actionUnit_continuous g)
  exact closure_minimal (show (P.sliceSpan S : Set U) ⊆ {z : U | P.actionUnit g z ∈ P.sliceClosure T} from
    fun z hz => Submodule.le_topologicalClosure _ (P.sliceSpan_action S T g hST hz)) hc ha

theorem sliceFiber_action_kernel (S T : Set X) (g : G) (hST : ∀ x ∈ T, g⁻¹ • x ∈ S)
    (a : A) (ha : (P.sliceIdeal S).fiberHom a=0) : (P.sliceIdeal T).fiberHom (α₀ g a)=0 := by
  rw [(P.sliceIdeal S).fiberHom_eq_zero,P.sliceIdeal_mem] at ha
  rw [(P.sliceIdeal T).fiberHom_eq_zero,P.sliceIdeal_mem,← P.actionUnit_inr]
  exact P.sliceClosure_action S T g hST ha

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
