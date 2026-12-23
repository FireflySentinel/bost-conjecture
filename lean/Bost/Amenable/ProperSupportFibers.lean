module

public import Bost.Amenable.ProperPointFibers
public import Bost.Amenable.ProperOpenRestriction

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{u,v} G)

local notation "A" => P.obj.alg.carrier
local notation "X" => P.space

theorem pointQuot_eq_zero_of_supportIdeal (R : SubMulAction G X)
    {a : A} (ha : a ∈ P.supportIdeal R) (x : X) (hx : x ∉ R) :
    P.pointQuot x a = 0 := by
  apply closure_minimal (s := (P.localSupport R : Set A))
    (t := {z | P.pointQuot x z=0}) ?_ (isClosed_eq (P.pointQuot_continuous x) continuous_const) ha
  intro b hb
  obtain ⟨f,hf,hfb⟩ := hb
  change P.pointQuot x b=0
  rw [← hfb,P.pointQuot_center_mul,hf x hx,zero_smul]

theorem supportIdeal_of_pointQuot_eq_zero (R : SubMulAction G X)
    (hR : IsOpen (R : Set X)) {a : A}
    (ha : ∀ x ∉ R, P.pointQuot x a=0) : a ∈ P.supportIdeal R := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let K := {x : X | ε/4 ≤ ‖P.pointQuot x a‖}
  have hK : IsCompact K := P.pointQuot_superlevel_compact a (by positivity)
  have hxK : K ⊆ R := by
    intro x hx
    by_contra hn
    have hz := ha x hn
    change ε/4≤‖P.pointQuot x a‖ at hx
    rw [hz,norm_zero] at hx
    linarith
  obtain ⟨f,hf,hfc,hfs,hfn⟩ := P.cutoff R hK hR hxK
  obtain ⟨g,hg,_,hgs,_⟩ := P.cutoff R hfc hR hfs
  refine ⟨P.centerHom f*a, ?_, ?_⟩
  · have he : g*f=f := by
      apply ZeroAtInftyContinuousMap.ext
      intro x
      change g x*f x=f x
      by_cases hx : x ∈ tsupport f
      · rw [hg x hx,one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
    refine ⟨g,fun x hx => image_eq_zero_of_notMem_tsupport (fun hz => hx (hgs hz)),?_⟩
    rw [← mul_assoc,← map_mul,he]
  · rw [dist_eq_norm]
    have hb : ‖a-P.centerHom f*a‖≤ε/2 := by
      apply P.norm_le_of_pointQuot_norm_le _ (half_pos hε).le
      intro x
      rw [map_sub,P.pointQuot_center_mul]
      by_cases hx : x∈K
      · rw [hf x hx,one_smul,sub_self,norm_zero]
        exact (half_pos hε).le
      · have h : ‖P.pointQuot x a‖ < ε/4 := lt_of_not_ge hx
        calc
          _ ≤ ‖P.pointQuot x a‖+‖f x • P.pointQuot x a‖ := norm_sub_le _ _
          _ ≤ ‖P.pointQuot x a‖+‖P.pointQuot x a‖ := by
            rw [norm_smul]
            exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (hfn x))
          _ ≤ ε/2 := by linarith
    exact hb.trans_lt (half_lt_self hε)

variable [SecondCountableTopology G]

def topSupportInverse : EquivHom P.obj (P.supportObject ⊤) where
  toHom :=
    { toFun := fun a => ⟨a,P.supportIdeal_of_pointQuot_eq_zero _ isOpen_univ (fun _ hx => (hx trivial).elim)⟩
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  equivariant _ _ := rfl

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
