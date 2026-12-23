module

public import Bost.LocallyCompact.CompactInvariantMean
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

open MeasureTheory Set Topology

namespace Bost.Analytic

variable {H Q : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (q : H →* Q) (K : Subgroup Q)

def comapSubgroupHom : K.comap q →* K where
  toFun h := ⟨q h, h.property⟩
  map_one' := Subtype.ext (q.map_one)
  map_mul' a b := Subtype.ext (q.map_mul a b)

omit [IsTopologicalGroup H] [IsTopologicalGroup Q] in
theorem continuous_comapSubgroupHom (hq : Continuous q) : Continuous (comapSubgroupHom q K) :=
  (hq.comp continuous_subtype_val).subtype_mk _

omit [IsTopologicalGroup H] [IsTopologicalGroup Q] in
theorem isOpenMap_comapSubgroupHom (hq : IsOpenMap q) : IsOpenMap (comapSubgroupHom q K) :=
  hq.restrictPreimage K

omit [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem surjective_comapSubgroupHom (hq : Function.Surjective q) : Function.Surjective (comapSubgroupHom q K) := by
  intro k
  obtain ⟨h, heq⟩ := hq k.val
  exact ⟨⟨h, show q h ∈ K from heq.symm ▸ k.property⟩, Subtype.ext heq⟩

def comapSubgroupHom_kernelEquiv : q.ker ≃* (comapSubgroupHom q K).ker where
  toFun h := ⟨⟨h, show q h ∈ K from (show q h = 1 from h.property).symm ▸ K.one_mem⟩,
    Subtype.ext h.property⟩
  invFun h := ⟨h.val, congrArg Subtype.val h.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)

omit [IsTopologicalGroup H] [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem continuous_comapSubgroupHom_kernelEquiv : Continuous (comapSubgroupHom_kernelEquiv q K) :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _

noncomputable def comapCosetHomeomorph (hq : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q) :
    (H ⧸ K.comap q) ≃ₜ (Q ⧸ K) := by
  let F (x : H ⧸ K.comap q) : Q ⧸ K := Quotient.liftOn' x (fun h => QuotientGroup.mk (q h)) (by
    intro a b hab
    have h := (QuotientGroup.eq (s := K.comap q)).mp (Quotient.sound' hab)
    change q (a⁻¹ * b) ∈ K at h
    apply (QuotientGroup.eq (s := K)).mpr
    simpa only [map_mul, map_inv] using h)
  have hF (a : H) : F (QuotientGroup.mk a) = QuotientGroup.mk (q a) := rfl
  have hbij : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · intro x y he
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      apply (QuotientGroup.eq (s := K.comap q)).mpr
      change q (a⁻¹ * b) ∈ K
      simpa only [map_mul, map_inv] using (QuotientGroup.eq (s := K)).mp he
    · intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨h, rfl⟩ := hs g
      exact ⟨QuotientGroup.mk h, hF h⟩
  let e := Equiv.ofBijective F hbij
  have hcont : Continuous e :=
    (QuotientGroup.isQuotientMap_mk (K.comap q)).continuous_iff.mpr (QuotientGroup.continuous_mk.comp hq)
  have hopen : IsOpenMap e := by
    intro U hU
    have hE : e '' U = (QuotientGroup.mk : Q → Q ⧸ K) '' (q '' (QuotientGroup.mk ⁻¹' U)) := by
      ext y
      constructor
      · rintro ⟨x, hx, he⟩
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        exact ⟨q a, ⟨a, hx, rfl⟩, he⟩
      · rintro ⟨b, ⟨a, ha, rfl⟩, hb⟩
        exact ⟨QuotientGroup.mk a, ha, hb⟩
    rw [hE]
    exact QuotientGroup.isOpenMap_coe _ (ho _ (hU.preimage QuotientGroup.continuous_mk))
  exact e.toHomeomorphOfContinuousOpen hcont hopen

noncomputable def invariantMean_comap (hq : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (m : InvariantRUCMean q.ker) (mK : InvariantRUCMean K) : InvariantRUCMean (K.comap q) := by
  let e := comapSubgroupHom_kernelEquiv q K
  let m' := m.pushforward e.toMonoidHom (continuous_comapSubgroupHom_kernelEquiv q K) e.surjective
  exact InvariantRUCMean.kernelExtension (comapSubgroupHom q K) (continuous_comapSubgroupHom q K hq)
    (isOpenMap_comapSubgroupHom q K ho) (surjective_comapSubgroupHom q K hs) m' mK

noncomputable def invariantMean_comap_of_compact [T2Space Q] [MeasurableSpace Q] [BorelSpace Q]
    (hq : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q) (hK : IsCompact (K : Set Q))
    (m : InvariantRUCMean q.ker) : InvariantRUCMean (K.comap q) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact invariantMean_comap q K hq ho hs m InvariantRUCMean.ofCompactGroup

noncomputable def invariantMean_ker_comp {R : Type*} [Group R] (r : Q →* R)
    (hq : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (mq : InvariantRUCMean q.ker) (mr : InvariantRUCMean r.ker) : InvariantRUCMean (r.comp q).ker :=
  invariantMean_comap q r.ker hq ho hs mq mr

end Bost.Analytic
