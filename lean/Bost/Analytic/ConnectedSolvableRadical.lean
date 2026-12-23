module

public import Bost.Analytic.ConnectedSolvableSubgroups
public import Mathlib.Order.Lattice.Nat
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

open Set Topology

namespace Bost.Analytic

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

def IsConnectedSolvableNormal (U : Subgroup H) : Prop :=
  IsClosed (U : Set H) ∧ IsConnected (U : Set H) ∧ U.Normal ∧ Group.IsSolvable U

omit [IsTopologicalGroup H] in
theorem isConnectedSolvableNormal_bot [T1Space H] : IsConnectedSolvableNormal (⊥ : Subgroup H) :=
  ⟨isClosed_singleton, isConnected_singleton, inferInstance, inferInstance⟩

theorem IsConnectedSolvableNormal.closedSup [T1Space H] {U V : Subgroup H}
    (hU : IsConnectedSolvableNormal U) (hV : IsConnectedSolvableNormal V) :
    IsConnectedSolvableNormal (U ⊔ V).topologicalClosure := by
  let := hU.2.2.1
  let := hV.2.2.1
  let := hU.2.2.2
  let := hV.2.2.2
  exact closedConnectedSolvableNormalSup U V hU.2.1 hV.2.1

theorem exists_greatest_connectedSolvableNormal [T1Space H]
    (rank : Subgroup H → ℕ)
    (hbounded : BddAbove (rank '' {U | IsConnectedSolvableNormal U}))
    (hstrict : ∀ {U V}, IsConnectedSolvableNormal U → IsConnectedSolvableNormal V →
      U < V → rank U < rank V) :
    ∃ R : Subgroup H, IsConnectedSolvableNormal R ∧
      ∀ U, IsConnectedSolvableNormal U → U ≤ R := by
  let S := rank '' {U | IsConnectedSolvableNormal U}
  have hS : S.Nonempty := ⟨rank ⊥, ⟨⊥, isConnectedSolvableNormal_bot, rfl⟩⟩
  obtain ⟨R, hR, hr⟩ := Nat.sSup_mem hS hbounded
  refine ⟨R, hR, fun U hU => ?_⟩
  let P := (R ⊔ U).topologicalClosure
  have hP : IsConnectedSolvableNormal P := hR.closedSup hU
  have hRP : R ≤ P := le_sup_left.trans (Subgroup.le_topologicalClosure _)
  have hUP : U ≤ P := le_sup_right.trans (Subgroup.le_topologicalClosure _)
  have hrank : rank P ≤ rank R := (le_csSup hbounded ⟨P, hP, rfl⟩).trans_eq hr.symm
  have hPR : P ≤ R := by
    by_contra h
    exact (not_lt_of_ge hrank) (hstrict hR hP (lt_of_le_not_ge hRP h))
  exact hUP.trans hPR

omit [IsTopologicalGroup H] in
theorem IsConnectedSolvableNormal.map_equiv {U : Subgroup H}
    (hU : IsConnectedSolvableNormal U) (e : H ≃* H) (he : Continuous e) (he' : Continuous e.symm) :
    IsConnectedSolvableNormal (U.map (e : H →* H)) := by
  have himage : (U.map (e : H →* H) : Set H) = e '' (U : Set H) := rfl
  have hpre : e '' (U : Set H) = e.symm ⁻¹' (U : Set H) := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; simpa only [mem_preimage, e.symm_apply_apply] using hy,
      fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
  let f : U →* U.map (e : H →* H) :=
    ((e : H →* H).comp U.subtype).codRestrict _ fun x => ⟨x, x.property, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  let := hU.2.2.2
  exact ⟨by rw [himage, hpre]; exact hU.1.preimage he',
    by rw [himage]; exact hU.2.1.image e he.continuousOn,
    hU.2.2.1.map _ e.surjective, Group.isSolvable_of_surjective hf⟩

omit [IsTopologicalGroup H] in
theorem greatest_connectedSolvableNormal_invariant {R : Subgroup H}
    (hR : IsConnectedSolvableNormal R) (hmax : ∀ U, IsConnectedSolvableNormal U → U ≤ R)
    (e : H ≃* H) (he : Continuous e) (he' : Continuous e.symm) :
    R.map (e : H →* H) = R := by
  refine le_antisymm (hmax _ (hR.map_equiv e he he')) ?_
  intro x hx
  have h : e.symm x ∈ R := hmax _ (hR.map_equiv e.symm he' he) ⟨x, hx, rfl⟩
  exact ⟨e.symm x, h, e.apply_symm_apply x⟩

theorem normal_map_greatest_connectedSolvableNormal (K : Subgroup H) [K.Normal] {R : Subgroup K}
    (hR : IsConnectedSolvableNormal R) (hmax : ∀ U, IsConnectedSolvableNormal U → U ≤ R) :
    (R.map K.subtype).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ g
  let e : K ≃* K := MulAut.conjNormal g
  have he : Continuous e := by
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have he' : Continuous e.symm := by
    change Continuous (MulAut.conjNormal g⁻¹ : K → K)
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hr := greatest_connectedSolvableNormal_invariant hR hmax e he he'
  have hx' : e x ∈ R.map (e : K →* K) := ⟨x, hx, rfl⟩
  exact ⟨e x, hr ▸ hx', rfl⟩

theorem isConnected_quotientGroup_fiber (R : Subgroup H) (hR : IsConnected (R : Set H))
    (x : H ⧸ R) : IsConnected ((QuotientGroup.mk : H → H ⧸ R) ⁻¹' {x}) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hf : (QuotientGroup.mk : H → H ⧸ R) ⁻¹' {QuotientGroup.mk g} = (fun y => g * y) '' (R : Set H) := by
    ext y
    constructor
    · intro hy
      have he : (QuotientGroup.mk g : H ⧸ R) = QuotientGroup.mk y :=
        (mem_singleton_iff.mp hy).symm
      exact ⟨g⁻¹ * y, QuotientGroup.eq.mp he, mul_inv_cancel_left g y⟩
    · rintro ⟨r, hr, rfl⟩
      exact mem_singleton_iff.mpr (QuotientGroup.mk_mul_of_mem g hr)
  rw [hf]
  exact hR.image _ (continuous_const.mul continuous_id).continuousOn

theorem eq_bot_of_isConnectedSolvableNormal_quotient
    (R : Subgroup H) [R.Normal] [Group.IsSolvable R] (hc : IsConnected (R : Set H))
    (hmax : ∀ U, IsConnectedSolvableNormal U → U ≤ R)
    (U : Subgroup (H ⧸ R)) (hU : IsConnectedSolvableNormal U) : U = ⊥ := by
  let q : H →* H ⧸ R := QuotientGroup.mk' R
  let P := U.comap q
  have hRP : R ≤ P := fun r hr => by
    change (r : H ⧸ R) ∈ U
    rw [(QuotientGroup.eq_one_iff r).mpr hr]
    exact U.one_mem
  let f : R →* P := R.subtype.codRestrict P fun x => hRP x.property
  let g : P →* U := (q.comp P.subtype).codRestrict U fun x => x.property
  have hfg : g.ker ≤ f.range := by
    intro x hx
    have he : (x.val : H ⧸ R) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact ⟨⟨x.val, (QuotientGroup.eq_one_iff x.val).mp he⟩, Subtype.ext rfl⟩
  let := hU.2.2.2
  have hP : IsConnectedSolvableNormal P := by
    refine ⟨hU.1.preimage QuotientGroup.continuous_mk, ?_, hU.2.2.1.comap q,
      Group.isSolvable_of_ker_le_range f g hfg⟩
    exact Topology.IsCoinducing.isConnected_preimage_of_isClosed
      (isConnected_quotientGroup_fiber R hc) (QuotientGroup.isQuotientMap_mk R).isCoinducing hU.1 hU.2.1
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective R x
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff y).mpr (hmax P hP hx))

end Bost.Analytic
