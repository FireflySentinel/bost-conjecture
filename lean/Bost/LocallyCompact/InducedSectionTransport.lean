module

public import Bost.LocallyCompact.C0SectionAction
public import Bost.Lafforgue.Dirac.Induced

@[expose] public noncomputable section

open Filter Set Topology
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.LocallyCompact.SectionTransport

open Bost.Lafforgue.Dirac

variable {G X : Type} {B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [NonUnitalCStarAlgebra B]
  (T : SectionTransport G X B) (K : Subgroup G) (e : (G ⧸ K) ≃ₜ X)
  (he : ∀ (g : G) (q : G ⧸ K), e (g • q) = g • e q)

local notation "x₀" => e (QuotientGroup.mk (1 : G))
local notation "orbit" => (fun g : G => e (QuotientGroup.mk g))

omit [IsTopologicalGroup G] in
include he in
theorem orbit_eq_smul (g : G) : orbit g = g • x₀ := by
  have h : (QuotientGroup.mk g : G ⧸ K) = g • QuotientGroup.mk (1 : G) := by
    change QuotientGroup.mk g = QuotientGroup.mk (g*1)
    rw [mul_one]
  change e (QuotientGroup.mk g) = g • x₀
  rw [h,he]

omit [IsTopologicalGroup G] in
include he in
theorem subgroup_fixes_base (k : K) : (k:G) • x₀ = x₀ := by
  rw [← orbit_eq_smul K e he]
  have h : (QuotientGroup.mk (k:G) : G ⧸ K) = QuotientGroup.mk (1:G) :=
    (QuotientGroup.eq (s := K)).mpr (by rw [mul_one]; exact K.inv_mem k.property)
  exact congrArg e h

def stabilizerEquiv (k : K) : B ≃+* B where
  toFun := T.transport k x₀
  invFun := T.transport (k:G)⁻¹ x₀
  left_inv b := by
    have h := T.transport_mul (k:G)⁻¹ k x₀ b
    rw [inv_inv,subgroup_fixes_base K e he k,inv_mul_cancel,T.transport_one] at h
    exact h.symm
  right_inv b := by
    have h := T.transport_mul k (k:G)⁻¹ x₀ b
    have hk : (k:G)⁻¹ • x₀ = x₀ := subgroup_fixes_base K e he k⁻¹
    rw [hk,mul_inv_cancel,T.transport_one] at h
    exact h.symm
  map_add' := map_add (T.transport k x₀)
  map_mul' := map_mul (T.transport k x₀)

def stabilizerAction : IsometricAction ℂ K B where
  toMonoidHom :=
    { toFun := T.stabilizerEquiv K e he
      map_one' := RingEquiv.ext (T.transport_one x₀)
      map_mul' k l := RingEquiv.ext fun b => by
        change T.transport ((k:G)*(l:G)) x₀ b = T.transport k x₀ (T.transport l x₀ b)
        have hk : (k:G)⁻¹ • x₀ = x₀ := subgroup_fixes_base K e he k⁻¹
        rw [T.transport_mul,hk] }
  norm_toMonoidHom k b := T.transport_norm k x₀ b
  smul_toMonoidHom k r b := map_smul (T.transport k x₀) r b

local notation "β" => T.stabilizerAction K e he

omit [IsTopologicalGroup G] in
@[simp] theorem stabilizerAction_apply (k : K) (b : B) :
    β k b = T.transport k x₀ b := rfl

instance stabilizerAction_preservesStar : (β).PreservesStar where
  map_star k b := map_star (T.transport k x₀) b

instance stabilizerAction_continuous : (β).StronglyContinuous where
  continuous_orbit b := T.continuous_transport.comp
    ((continuous_subtype_val.prodMk (continuous_const : Continuous (fun _ : K => x₀))).prodMk
      (continuous_const : Continuous (fun _ : K => b)))

def inducedTransportSection (f : C₀(X,B)) : G →ᵇ B :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g => T.transport g⁻¹ x₀ (f (orbit g)))
    (T.continuous_transport.comp ((continuous_inv.prodMk continuous_const).prodMk
      (f.continuous.comp (e.continuous.comp QuotientGroup.continuous_mk)))) ‖f‖
    (fun g => (T.transport_norm g⁻¹ x₀ _).trans_le (f.toBCF.norm_coe_le_norm _))

theorem inducedTransportSection_apply (f : C₀(X,B)) (g : G) :
    T.inducedTransportSection K e f g = T.transport g⁻¹ x₀ (f (orbit g)) := rfl

include he in
theorem inducedTransportSection_mem (f : C₀(X,B)) :
    T.inducedTransportSection K e f ∈ inducedSubalgebra K β := by
  refine ⟨fun g k => ?_,fun ε hε => ?_⟩
  · change T.transport (g*(k:G))⁻¹ x₀ (f (orbit (g*k))) =
      T.transport (k:G)⁻¹ x₀ (T.transport g⁻¹ x₀ (f (orbit g)))
    have hok : orbit (g*k) = orbit g := congrArg e (QuotientGroup.mk_mul_of_mem g k.property)
    rw [hok,mul_inv_rev,T.transport_mul,inv_inv,subgroup_fixes_base K e he k]
  · have hf : ∀ᶠ q : X in cocompact _, ‖f q‖ < ε :=
      ((tendsto_order.mp ((continuous_norm.tendsto (0:B)).comp f.zero_at_infty')).2 ε (by simpa using hε))
    obtain ⟨L,hL,hsub⟩ := mem_cocompact.mp hf
    refine ⟨e.symm '' L,hL.image e.symm.continuous,fun g hg => ?_⟩
    change ‖T.inducedTransportSection K e f g‖ < ε
    rw [inducedTransportSection_apply,T.transport_norm]
    apply hsub
    intro hg'
    exact hg ⟨_,hg',e.symm_apply_apply _⟩

def inducedTransportHom : C₀(X,B) →⋆ₙₐ[ℂ] Induced K β where
  toFun f := ⟨T.inducedTransportSection K e f,T.inducedTransportSection_mem K e he f⟩
  map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun g => map_zero (T.transport g⁻¹ x₀))
  map_add' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun g => map_add (T.transport g⁻¹ x₀) _ _)
  map_mul' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun g => map_mul (T.transport g⁻¹ x₀) _ _)
  map_smul' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun g => map_smul (T.transport g⁻¹ x₀) _ _)
  map_star' _ := Subtype.ext (BoundedContinuousFunction.ext fun g => map_star (T.transport g⁻¹ x₀) _)

@[simp] theorem inducedTransportHom_apply (f : C₀(X,B)) (g : G) :
    (T.inducedTransportHom K e he f : G →ᵇ B) g = T.transport g⁻¹ x₀ (f (orbit g)) := rfl

def uninducedTransportFun (f : Induced K β) : G ⧸ K → B :=
  Quotient.lift (fun g => T.transport g (orbit g) ((f : G →ᵇ B) g)) fun a b h => by
    let k : K := ⟨a⁻¹*b,(QuotientGroup.eq (s := K)).mp (Quotient.sound h)⟩
    have hb : b = a*(k:G) := (mul_inv_cancel_left a b).symm
    have ho : orbit (a*k) = orbit a := congrArg e (QuotientGroup.mk_mul_of_mem a k.property)
    rw [hb,ho,f.apply_mul,T.transport_mul,orbit_eq_smul K e he a,inv_smul_smul]
    change T.transport a (a • x₀) ((f : G →ᵇ B) a) =
      T.transport a (a • x₀) (T.transport k x₀ (T.transport (k:G)⁻¹ x₀ ((f : G →ᵇ B) a)))
    have hT := T.transport_mul k (k:G)⁻¹ x₀ ((f : G →ᵇ B) a)
    have hk : (k:G)⁻¹ • x₀ = x₀ := subgroup_fixes_base K e he k⁻¹
    rw [hk,mul_inv_cancel,T.transport_one] at hT
    exact congrArg (T.transport a (a • x₀)) hT

omit [IsTopologicalGroup G] in
@[simp] theorem uninducedTransportFun_apply (f : Induced K β) (g : G) :
    T.uninducedTransportFun K e he f (QuotientGroup.mk g) =
      T.transport g (orbit g) ((f : G →ᵇ B) g) := rfl

def uninducedTransportSection (f : Induced K β) : C₀(X,B) where
  toFun := T.uninducedTransportFun K e he f ∘ e.symm
  continuous_toFun := ((QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
    (T.continuous_transport.comp ((continuous_id.prodMk (e.continuous.comp QuotientGroup.continuous_mk)).prodMk
      (f : G →ᵇ B).continuous))).comp e.symm.continuous
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨L,hL,h⟩ := f.vanishes ε hε
    filter_upwards [(hL.image e.continuous).compl_mem_cocompact] with x hx
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (e.symm x)
    change dist (T.uninducedTransportFun K e he f (e.symm x)) 0 < ε
    rw [← hg,uninducedTransportFun_apply,dist_zero_right,T.transport_norm]
    exact h g (fun hg' => hx ⟨_,hg',by rw [hg,e.apply_symm_apply]⟩)

omit [IsTopologicalGroup G] in
theorem uninducedTransportSection_apply (f : Induced K β) (g : G) :
    T.uninducedTransportSection K e he f (orbit g) =
      T.transport g (orbit g) ((f : G →ᵇ B) g) := by
  change T.uninducedTransportFun K e he f (e.symm (e (QuotientGroup.mk g))) = _
  rw [e.symm_apply_apply,uninducedTransportFun_apply]

theorem inducedTransportHom_leftInverse :
    Function.LeftInverse (T.uninducedTransportSection K e he) (T.inducedTransportHom K e he) := by
  intro f
  ext x
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (e.symm x)
  have heq : orbit g = x := (congrArg e hg).trans (e.apply_symm_apply x)
  rw [← heq,uninducedTransportSection_apply,inducedTransportHom_apply]
  have hT := T.transport_mul g g⁻¹ (orbit g) (f (orbit g))
  rw [orbit_eq_smul K e he g,inv_smul_smul,mul_inv_cancel,T.transport_one] at hT
  rw [orbit_eq_smul K e he g]
  exact hT.symm

theorem inducedTransportHom_rightInverse :
    Function.RightInverse (T.uninducedTransportSection K e he) (T.inducedTransportHom K e he) := by
  intro f
  apply Subtype.ext
  ext g
  rw [inducedTransportHom_apply,uninducedTransportSection_apply]
  have hT := T.transport_mul g⁻¹ g x₀ ((f : G →ᵇ B) g)
  rw [inv_inv,inv_mul_cancel,T.transport_one] at hT
  rw [orbit_eq_smul K e he g]
  exact hT.symm

def inducedTransportEquiv : C₀(X,B) ≃⋆ₐ[ℂ] Induced K β :=
  StarAlgEquiv.ofBijective (T.inducedTransportHom K e he)
    ⟨(T.inducedTransportHom_leftInverse K e he).injective,(T.inducedTransportHom_rightInverse K e he).surjective⟩

variable [ContinuousSMul G X]

theorem inducedTransportHom_equivariant (g : G) (f : C₀(X,B)) :
    T.inducedTransportHom K e he (T.action g f) =
      inducedAction K β g (T.inducedTransportHom K e he f) := by
  apply Subtype.ext
  ext h
  change T.transport h⁻¹ x₀ (T.transport g (orbit h) (f (g⁻¹ • orbit h))) =
    T.transport (g⁻¹*h)⁻¹ x₀ (f (orbit (g⁻¹*h)))
  have hor : orbit (g⁻¹*h) = g⁻¹ • orbit h := by
    rw [orbit_eq_smul K e he (g⁻¹*h),mul_smul,← orbit_eq_smul K e he h]
  rw [hor,mul_inv_rev,inv_inv,T.transport_mul,inv_inv,orbit_eq_smul K e he h]

end Bost.LocallyCompact.SectionTransport
