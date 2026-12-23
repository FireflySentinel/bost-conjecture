module

public import Bost.Criterion.Universal.Stabilization
public import Bost.Criterion.Haar.Plain

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open Universal ContinuousLinearMap
open scoped InnerProductSpace

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := 𝕜) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact (E)

local notation "H₁" => {z : V.H // ‖z‖ = 1}
local notation "T" => tmul (𝕜 := 𝕜) B V.H

abbrev pointV (z : H₁) : GHilbertSpace 𝕜 G where
  H := V.H
  U := 1
  isUnitary _ := one_mem _
  continuous _ := continuous_const
  unit := z.val
  norm_unit := z.property

local notation "C" => (fun z : {v : V.H // ‖v‖ = 1} => create (pointV V z) X)
local notation "D" => (fun z : {v : V.H // ‖v‖ = 1} => annihilate (pointV V z) X)

variable (i j : {z : V.H // ‖z‖ = 1})

theorem create_point (a : B) : (C) i a = (T) i.val a := rfl

theorem point_product (a : B) : (D) i ((C) j a) = ⟪i.val, j.val⟫_𝕜 • a :=
  annihilate_tmul (pointV V i) X j.val a

theorem point_adjoint (a : B) (x : (M).V) :
    (M).inner ((C) i a) x = star a * (D) i x :=
  create_adjoint (pointV V i) X a x

theorem point_create_right (a b : B) : (M).right b ((C) i a) = (C) i (a*b) :=
  create_right (pointV V i) X b a

theorem point_inner (a : B) (x : (M).V) :
    (M).inner x ((C) i a) = star ((D) i x) * a := by
  rw [← (M).inner_star,point_adjoint,star_mul,star_star]

theorem point_right (b : B) (x : (M).V) :
    (D) i ((M).right b x) = (D) i x * b :=
  (stabilizationData (pointV V i) X (fun _ => rfl)).annihilate_right b x

def elementaryOp : B →L[𝕜] ((M).V →L[𝕜] (M).V) :=
  (compL 𝕜 (M).V B (M).V ((C) i)).comp
    (((compL 𝕜 (M).V B B).flip ((D) j)).comp (ContinuousLinearMap.mul 𝕜 B))

theorem elementaryOp_apply (a : B) (x : (M).V) :
    elementaryOp V X i j a x = (C) i (a * (D) j x) := rfl

theorem elementaryOp_adjoint (a : B) : (M).IsAdjoint (elementaryOp V X i j a)
    (elementaryOp V X j i (star a)) := by
  intro x y
  rw [elementaryOp_apply, elementaryOp_apply, point_inner, point_adjoint, star_mul, mul_assoc]

theorem elementaryOp_rankOne (a b : B) :
    elementaryOp V X i j (a*star b) = (M).rankOne ((C) i a) ((C) j b) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [elementaryOp_apply, (M).rankOne_apply, point_adjoint, point_create_right,mul_assoc]

theorem elementaryOp_compact (a : B) : elementaryOp V X i j a ∈ (M).compactOperators := by
  have hspan : Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) ≤
      (M).compactOperators.comap (elementaryOp V X i j).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    change elementaryOp V X i j (a*star b) ∈ (M).compactOperators
    rw [elementaryOp_rankOne]
    exact (M).rankOne_mem_compact _ _
  exact closure_minimal (fun z hz => hspan hz)
    ((M).isClosed_compactOperators.preimage (elementaryOp V X i j).continuous)
    (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a)

def elementary : B →L[𝕜] K where
  toFun a := ⟨⟨elementaryOp V X i j a,_,elementaryOp_adjoint V X i j a⟩,
    elementaryOp_compact V X i j a⟩
  map_add' a b := Subtype.ext (Subtype.ext (map_add (elementaryOp V X i j) a b))
  map_smul' c a := Subtype.ext (Subtype.ext (map_smul (elementaryOp V X i j) c a))
  cont := (((elementaryOp V X i j).continuous.subtype_mk fun a =>
    show elementaryOp V X i j a ∈ (M).adjointable from ⟨_,elementaryOp_adjoint V X i j a⟩).subtype_mk
    fun a => show _ ∈ compact (E) from elementaryOp_compact V X i j a)

theorem elementary_apply (a : B) (x : (M).V) :
    (elementary V X i j a).val.val x = (C) i (a * (D) j x) := rfl

theorem elementary_action (g : G) (a : B) :
    elementary V X i j (X.alg.action g a) =
      plainAction V X g (elementary V X i j a) := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (C) i (X.alg.action g a * (D) j x) = actionCLM (trivialV V) X g
    ((C) i (a * (D) j (actionCLM (trivialV V) X g⁻¹ x)))
  have h (b : B) : actionCLM (trivialV V) X g ((C) i b) = (C) i (X.alg.action g b) :=
    create_equivariant (pointV V i) X (fun _ => rfl) g b
  have e : (D) j (actionCLM (trivialV V) X g⁻¹ x) = X.alg.action g⁻¹ ((D) j x) :=
    annihilate_equivariant (pointV V j) X (fun _ => rfl) g⁻¹ x
  rw [h,e,map_mul (X.alg.action g),← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply]

end Bost.Criterion.Haar
