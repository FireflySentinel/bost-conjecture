module

public import Bost.KK.Proper.Top
public import Bost.Criterion.Haar.Detection
public import Bost.KK.Orbit.Adjunction
public import Bost.KK.PullbackSuspension
public import Bost.KK.SuspensionFullyFaithful
public import Bost.MeyerNest.KKCone.PullbackExact

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped Classical

namespace Bost.KK.Orbit

open Analytic Statement MeyerNest

universe u v

section Orthogonality

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {A B W N : Obj.{u} 𝕜 G}

theorem weakContractible_susp (h : WeaklyContractible N) : WeaklyContractible N.susp := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  change IsZero (N.susp.res K)
  rw [Obj.res_susp]
  exact suspension.map_isZero (h.isZero K hK)

theorem weakContractible_unsusp (h : WeaklyContractible N.susp) : WeaklyContractible N := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  have h' := h.isZero K hK
  change IsZero (N.susp.res K) at h'
  rw [Obj.res_susp] at h'
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (suspension : Obj.{u} 𝕜 K ⥤ _).map_injective
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp h'

theorem weakContractible_of_iso (e : A ≅ B) (h : WeaklyContractible A) :
    WeaklyContractible B := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  exact (h.isZero K hK).of_iso ((res K).mapIso e).symm

theorem weakContractible_openRes (U : OpenSubgroup G) (h : WeaklyContractible N) :
    WeaklyContractible (N.res U.toSubgroup) := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let p : K →* G := U.toSubgroup.subtype.comp K.subtype
  have hp : Continuous p := continuous_subtype_val.comp continuous_subtype_val
  let L := p.range
  have hL : IsCompact (L : Set G) := isCompact_range hp
  let : LocallyCompactSpace L := hL.isClosed.locallyCompactSpace
  let q := p.rangeRestrict
  have hq : Continuous q := hp.subtype_mk _
  exact (pullback q hq).map_isZero (h.isZero L hL)

theorem orthogonal_retract (hA : Orthogonal A) (i : W ⟶ A) (r : A ⟶ W)
    (hi : i ≫ r = 𝟙 W) : Orthogonal W := by
  intro N hN s
  rw [← Category.id_comp s,← hi,Category.assoc,hA hN (r ≫ s),comp_zero]

theorem orthogonal_iso (hA : Orthogonal A) (e : A ≅ B) : Orthogonal B :=
  orthogonal_retract hA e.inv e.hom e.inv_hom_id

theorem orthogonal_susp (hA : Orthogonal A) : Orthogonal A.susp := by
  intro N hN s
  let M := suspension.objPreimage N
  let e : M.susp ≅ N := suspension.objObjPreimageIso N
  have hM : WeaklyContractible M :=
    weakContractible_unsusp (weakContractible_of_iso e.symm hN)
  let z := suspension.preimage (X := A) (Y := M) (s ≫ e.inv)
  have hz : z = 0 := hA hM z
  have he : suspension.map z = s ≫ e.inv := suspension.map_preimage _
  rw [hz,CategoryTheory.Functor.map_zero] at he
  apply (cancel_mono e.inv).mp
  rw [zero_comp]
  exact he.symm

theorem orthogonal_unsusp (hA : Orthogonal A.susp) : Orthogonal A := by
  intro N hN s
  apply (suspension : Obj.{u} 𝕜 G ⥤ _).map_injective
  rw [CategoryTheory.Functor.map_zero]
  exact hA (weakContractible_susp hN) (suspension.map s)

open Factorization in
theorem orthogonal_prod (hA : Orthogonal A) (hB : Orthogonal B) :
    Orthogonal (prodObj A B) := by
  intro N hN s
  have hz :
      (ofHom (prodFst A B) ≫ ofHom (prodInl A B)) +
      (ofHom (prodSnd A B) ≫ ofHom (prodInr A B)) = 𝟙 (prodObj A B) := prod_sum A B
  rw [← Category.id_comp s,← hz,Preadditive.add_comp,Category.assoc,Category.assoc,
    hA hN (ofHom (prodInl A B) ≫ s),hB hN (ofHom (prodInr A B) ≫ s),comp_zero,comp_zero,zero_add]

theorem orthogonal_cone (hA : Orthogonal A) (hB : Orthogonal B) (f : EquivHom A B) :
    Orthogonal (KKCone.obj f) := by
  intro N hN s
  have hz : ofHom (KKCone.incl f) ≫ s = 0 := (orthogonal_susp hB) hN _
  obtain ⟨b,hb⟩ := KKCone.factor_incl_unsusp f s hz
  rw [hb,hA hN b,comp_zero]

theorem orthogonal_induced (U : OpenSubgroup G) (D : Obj.{u} 𝕜 U)
    (hD : Orthogonal D) : Orthogonal (indObj U D) := by
  intro N hN s
  apply (adjunction U D N).injective
  rw [map_zero]
  exact hD (weakContractible_openRes U hN) (restriction U D N s)

theorem orthogonal_stage (W : Obj.{u} 𝕜 G) (U : CompactOpenStage G)
    (hW : Orthogonal (W.res (acting U))) : Orthogonal (stage W U) := by
  let H := liftOpenSubgroup G U.val
  intro N
  exact orthogonal_iso (orthogonal_induced H (W.res H.toSubgroup) hW) (stageInducedIso W U)

end Orthogonality

section ProperSources

open Bost.KK.Proper
open Criterion.Haar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [ProperSMul G Y]
    (𝕜 : Type) [RCLike 𝕜]

theorem proper_slice_orthogonal (s : Slice G Y) (R : SubMulAction G Y)
    (h : (R : Set Y) ⊆ s.saturation)
    (hR : Orthogonal ((ideal 𝕜 R).res (acting s.index))) : Orthogonal (ideal 𝕜 R) :=
  orthogonal_retract (orthogonal_stage _ s.index hR) _ _ (s.separate_select (𝕜 := 𝕜) h)

omit [ProperSMul G Y] in
theorem proper_empty_orthogonal (R : SubMulAction G Y) (he : ∀ y : Y, y ∉ R) :
    Orthogonal (ideal 𝕜 R) := by
  have hz : EquivHom.id (ideal 𝕜 R) = EquivHom.zero _ _ := by
    apply EquivHom.ext
    intro a
    apply forget_ext
    intro y
    exact (show (supported 𝕜 R) from a).prop y (he y)
  intro N _ s
  rw [← Category.id_comp s,← ofHom_id,hz,ofHom_zero,zero_comp]

open Division in
omit [ProperSMul G Y] in
theorem proper_division_orthogonal {R A B : SubMulAction G Y} (d : Division R A B)
    (ha : Orthogonal (ideal 𝕜 A)) (hb : Orthogonal (ideal 𝕜 B))
    (hi : Orthogonal (ideal 𝕜 (A ⊓ B))) : Orthogonal (ideal 𝕜 R) :=
  orthogonal_unsusp (orthogonal_retract
    (orthogonal_cone hi (orthogonal_prod ha hb) (common 𝕜 A B)) _ _ (d.identity (𝕜 := 𝕜)))

variable (hlocal : ∀ (U : CompactOpenStage G) (R : SubMulAction G Y), IsOpen (R : Set Y) →
    Orthogonal ((ideal 𝕜 R).res (acting U)))

include hlocal in
theorem proper_cover_orthogonal (F : Finset (Patch G Y)) (R : SubMulAction G Y)
    (hR : IsOpen (R : Set Y)) (h : ∀ y ∈ R, ∃ p ∈ F, 1 / 2 < p.value y) :
    Orthogonal (ideal 𝕜 R) := by
  induction F using Finset.induction_on generalizing R with
  | empty =>
    apply proper_empty_orthogonal
    intro y hy
    obtain ⟨p,hp,-⟩ := h y hy
    exact Finset.notMem_empty p hp
  | insert p F _ ih =>
    have ha : IsOpen (p.above R : Set Y) := hR.inter (isOpen_lt continuous_const p.value.continuous)
    have hb : IsOpen (p.below R : Set Y) := hR.inter (isOpen_lt p.value.continuous continuous_const)
    apply proper_division_orthogonal 𝕜 (p.split R)
    · exact proper_slice_orthogonal 𝕜 p.slice _ (p.above_subset R) (hlocal _ _ ha)
    · apply ih _ hb
      intro y hy
      obtain ⟨q,hq,hv⟩ := h y hy.1
      rcases Finset.mem_insert.mp hq with he|hm
      · subst q
        exact (lt_asymm hy.2 hv).elim
      · exact ⟨q,hm,hv⟩
    · apply proper_slice_orthogonal 𝕜 p.slice _
        (show ((p.above R ⊓ p.below R : SubMulAction G Y) : Set Y) ⊆ p.slice.saturation from
          fun _ hy => p.above_subset R hy.1)
      exact hlocal _ _ (ha.inter hb)

include hlocal in
theorem proper_cocompact_orthogonal (K : Set Y) (hK : IsCompact K)
    (h : ∀ y : Y, ∃ g : G, g⁻¹ • y ∈ K) :
    Orthogonal (ideal 𝕜 (⊤ : SubMulAction G Y)) := by
  obtain ⟨F,hF⟩ := finite_cover K hK h
  exact proper_cover_orthogonal 𝕜 hlocal F _ isOpen_univ (fun y _ => hF y)

end ProperSources

section Cocompact

open Bost.KK.Proper Criterion.Haar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜]
    (S : Type u) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

private theorem spaceObj_orthogonal_of_local (Z : CocompactSubspace G S)
    (hlocal : ∀ (U : CompactOpenStage G) (R : SubMulAction G Z), IsOpen (R : Set Z) →
      Orthogonal ((ideal 𝕜 R).res (acting U))) : Orthogonal (spaceObj 𝕜 Z) := by
  obtain ⟨K,hK,hcover⟩ := Z.exists_isCompact_cover
  exact orthogonal_iso (proper_cocompact_orthogonal 𝕜 hlocal K hK hcover)
    (KKCone.isoOfBijective (entire S 𝕜 Z) (entire_bijective S Z))

theorem top_map_bijective_of_local_orthogonal {A B : Obj.{u} 𝕜 G} {f : A ⟶ B}
    (hf : WeakMap f) (h : ∀ (Z : CocompactSubspace G S) (U : CompactOpenStage G)
      (R : SubMulAction G Z), IsOpen (R : Set Z) → Orthogonal ((ideal 𝕜 R).res (acting U))) :
    Function.Bijective (Top.map S f) := by
  have h₀ (Z : CocompactSubspace G S) : Orthogonal (spaceObj 𝕜 Z) := by
    intro N
    exact spaceObj_orthogonal_of_local S Z (h Z)
  exact Top.map_bijective_of_weak S hf h₀ (fun Z => orthogonal_susp (h₀ Z))

end Cocompact

end Bost.KK.Orbit
