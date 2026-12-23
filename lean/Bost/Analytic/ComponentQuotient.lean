module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Regular

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace Bost.Analytic

variable (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

abbrev identityComponent := Subgroup.connectedComponentOfOne G

instance identityComponentNormal : (identityComponent G).Normal where
  conj_mem n hn g := by
    have hc : Continuous (fun x : G => g * x * g⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hh := hc.image_connectedComponent_subset (1 : G) (mem_image_of_mem _ hn)
    change g * n * g⁻¹ ∈ connectedComponent (1 : G)
    simpa only [mul_one, mul_inv_cancel] using hh

instance identityComponentClosed : IsClosed (identityComponent G : Set G) :=
  isClosed_connectedComponent

abbrev ComponentQuotient := G ⧸ identityComponent G

abbrev componentProjection : G →* ComponentQuotient G := QuotientGroup.mk' (identityComponent G)

theorem continuous_componentProjection : Continuous (componentProjection G) := QuotientGroup.continuous_mk

theorem surjective_componentProjection : Function.Surjective (componentProjection G) :=
  QuotientGroup.mk_surjective

section QuotientMap

variable {H : Type*} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

theorem mapsTo_identityComponent (q : G →* H) (hq : Continuous q) :
    MapsTo q (identityComponent G : Set G) (identityComponent H : Set H) := by
  intro g hg
  change q g ∈ connectedComponent (1 : H)
  simpa only [map_one] using hq.image_connectedComponent_subset (1 : G) (mem_image_of_mem q hg)

def componentQuotientMap (q : G →* H) (hq : Continuous q) : ComponentQuotient G →* ComponentQuotient H :=
  QuotientGroup.lift (identityComponent G) ((componentProjection H).comp q)
    fun g hg => (QuotientGroup.eq_one_iff (q g)).mpr (mapsTo_identityComponent G q hq hg)

@[simp] theorem componentQuotientMap_projection (q : G →* H) (hq : Continuous q) (g : G) :
    componentQuotientMap G q hq (componentProjection G g) = componentProjection H (q g) := rfl

theorem continuous_componentQuotientMap (q : G →* H) (hq : Continuous q) :
    Continuous (componentQuotientMap G q hq) :=
  (QuotientGroup.isQuotientMap_mk (identityComponent G)).continuous_iff.mpr
    ((continuous_componentProjection H).comp hq)

theorem surjective_componentQuotientMap (q : G →* H) (hq : Continuous q) (hs : Function.Surjective q) :
    Function.Surjective (componentQuotientMap G q hq) := by
  intro y
  obtain ⟨h, rfl⟩ := surjective_componentProjection H y
  obtain ⟨g, rfl⟩ := hs h
  exact ⟨componentProjection G g, rfl⟩

theorem compactSpace_componentQuotient_of_surjective [CompactSpace (ComponentQuotient G)]
    (q : G →* H) (hq : Continuous q) (hs : Function.Surjective q) : CompactSpace (ComponentQuotient H) :=
  (surjective_componentQuotientMap G q hq hs).compactSpace (continuous_componentQuotientMap G q hq)

theorem finite_componentQuotient_of_surjective [CompactSpace (ComponentQuotient G)] [LocallyConnectedSpace H]
    (q : G →* H) (hq : Continuous q) (hs : Function.Surjective q) : Finite (ComponentQuotient H) := by
  let : CompactSpace (ComponentQuotient H) := compactSpace_componentQuotient_of_surjective G q hq hs
  let : DiscreteTopology (ComponentQuotient H) := QuotientGroup.discreteTopology isOpen_connectedComponent
  exact finite_univ_iff.mp isCompact_univ.finite_of_discrete

end QuotientMap

theorem componentProjection_fiber (g : G) :
    componentProjection G ⁻¹' {componentProjection G g} = connectedComponent g := by
  have he : g • connectedComponent (1 : G) = connectedComponent g := by
    rw [smul_connectedComponent, mul_one]
  rw [← he]
  ext x
  change ((x : ComponentQuotient G) = (g : ComponentQuotient G)) ↔ x ∈ g • connectedComponent (1 : G)
  rw [eq_comm, QuotientGroup.eq, mem_leftCoset_iff]
  rfl

instance componentQuotientTotallyDisconnected : TotallyDisconnectedSpace (ComponentQuotient G) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  have hfiber (x : ComponentQuotient G) : IsConnected (componentProjection G ⁻¹' {x}) := by
    obtain ⟨g, rfl⟩ := surjective_componentProjection G x
    rw [componentProjection_fiber]
    exact isConnected_connectedComponent
  have hq := (QuotientGroup.isQuotientMap_mk (identityComponent G)).isCoinducing
  have hh := hq.image_connectedComponent hfiber (1 : G)
  change componentProjection G '' connectedComponent (1 : G) = connectedComponent (componentProjection G 1) at hh
  rw [map_one] at hh
  rw [← hh, ← componentProjection_fiber, map_one,
    image_preimage_eq _ (surjective_componentProjection G)]

theorem exists_compactOpenSubgroup [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    ∃ U : OpenSubgroup G, IsCompact (U : Set G) := by
  obtain ⟨K, hK, hK₁⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hV, hV₁, hVK⟩ := exists_isClopen_mem_of_isOpen isOpen_interior (mem_interior_iff_mem_nhds.mpr hK₁)
  have hc : IsCompact V := hK.of_isClosed_subset hV.isClosed (hVK.trans interior_subset)
  have hleft : ∀ᶠ g : G in 𝓝 1, ∀ v ∈ V, g * v ∈ V := by
    apply hc.eventually_forall_of_forall_eventually
    intro v hv
    have ha : ContinuousAt (fun p : G × G => p.1 * p.2) (1, v) :=
      (continuous_fst.mul continuous_snd).continuousAt
    apply ha (hV.isOpen.mem_nhds ?_)
    simpa using hv
  have hinv : ∀ᶠ g : G in 𝓝 1, ∀ v ∈ V, g⁻¹ * v ∈ V := by
    exact (continuous_inv.continuousAt : ContinuousAt (fun g : G => g⁻¹) 1).eventually
      (by simpa only [inv_one] using hleft)
  let U := MulAction.stabilizer G V
  have hU : IsOpen (U : Set G) := U.isOpen_of_mem_nhds (g := 1) <| by
    filter_upwards [hleft, hinv] with g hg hginv
    change g • V = V
    exact Subset.antisymm (image_subset_iff.mpr hg) fun v hv =>
      ⟨g⁻¹ * v, hginv v hv, by simp⟩
  let U' : OpenSubgroup G := ⟨U, hU⟩
  refine ⟨U', hc.of_isClosed_subset U'.isClosed ?_⟩
  intro g hg
  have he : g • V = V := hg
  rw [← he]
  exact ⟨1, hV₁, mul_one g⟩

theorem connectedComponent_openSubgroup (U : OpenSubgroup G) :
    ((↑) : U → G) '' connectedComponent (1 : U) = connectedComponent (1 : G) := by
  have hU : connectedComponent (1 : G) ⊆ (U : Set G) :=
    isPreconnected_connectedComponent.subset_isClopen ⟨U.isClosed, U.isOpen⟩
      ⟨1, mem_connectedComponent, U.one_mem⟩
  have hc : IsPreconnected (((↑) : U → G) ⁻¹' connectedComponent 1) := by
    have hI : IsInducing ((↑) : U → G) := IsInducing.subtypeVal
    apply hI.isPreconnected_image.mp
    have he : ((↑) : U → G) '' (((↑) : U → G) ⁻¹' connectedComponent 1) = connectedComponent 1 := by
      ext g
      exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun hg => ⟨⟨g, hU hg⟩, hg, rfl⟩⟩
    exact he.symm ▸ isPreconnected_connectedComponent
  refine (continuous_subtype_val.image_connectedComponent_subset (1 : U)).antisymm ?_
  refine fun g hg => ⟨⟨g, hU hg⟩, hc.subset_connectedComponent (show (1 : U) ∈ _ from mem_connectedComponent) hg, rfl⟩

abbrev liftOpenSubgroup (U : OpenSubgroup (ComponentQuotient G)) : OpenSubgroup G :=
  U.comap (componentProjection G) (continuous_componentProjection G)

instance openSubgroupIsTopologicalGroup (U : OpenSubgroup G) : IsTopologicalGroup U := by
  change IsTopologicalGroup U.toSubgroup
  infer_instance

def openSubgroupProjection (U : OpenSubgroup (ComponentQuotient G)) : liftOpenSubgroup G U →* U where
  toFun g := ⟨componentProjection G g, g.property⟩
  map_one' := Subtype.ext (map_one (componentProjection G))
  map_mul' g h := Subtype.ext (map_mul (componentProjection G) (g : G) (h : G))

noncomputable def openComponentQuotientHomeomorph (U : OpenSubgroup (ComponentQuotient G)) :
    ComponentQuotient (liftOpenSubgroup G U) ≃ₜ U := by
  let H := liftOpenSubgroup G U
  let p : H →* U := openSubgroupProjection G U
  have hsurj : Function.Surjective p := by
    intro u
    obtain ⟨g, hg⟩ := surjective_componentProjection G u
    exact ⟨⟨g, show componentProjection G g ∈ U from hg.symm ▸ u.property⟩, Subtype.ext hg⟩
  have hker : identityComponent H = p.ker := by
    ext h
    change h ∈ connectedComponent (1 : H) ↔ p h = 1
    have H₀ := connectedComponent_openSubgroup G H
    constructor
    · intro hh
      apply Subtype.ext
      apply (QuotientGroup.eq_one_iff (h : G)).mpr
      change (h : G) ∈ connectedComponent (1 : G)
      exact H₀ ▸ mem_image_of_mem ((↑) : H → G) hh
    · intro hh
      have h₀ : (h : G) ∈ connectedComponent (1 : G) :=
        (QuotientGroup.eq_one_iff (h : G)).mp (congrArg Subtype.val hh)
      obtain ⟨g, hg, he⟩ := H₀.symm ▸ h₀
      exact (Subtype.ext he : g = h) ▸ hg
  let e := (QuotientGroup.liftEquiv (identityComponent H) hsurj hker).toEquiv
  have hcomp : (e : ComponentQuotient H → U) ∘ componentProjection H = p := rfl
  have hp : Continuous p := ((continuous_componentProjection G).comp continuous_subtype_val).subtype_mk _
  have he : Continuous e := (QuotientGroup.isQuotientMap_mk (identityComponent H)).continuous_iff.mpr hp
  have hopen : IsOpenMap p := by
    intro A hA
    have ho : IsOpen ((componentProjection G) '' (((↑) : H → G) '' A)) :=
      QuotientGroup.isOpenMap_coe (N := identityComponent G) _
        (H.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hA)
    have heq : ((↑) : U → ComponentQuotient G) '' (p '' A) =
        (componentProjection G) '' (((↑) : H → G) '' A) := by
      ext x
      constructor
      · rintro ⟨v, ⟨g, hg, hvg⟩, hvx⟩
        exact ⟨g, ⟨g, hg, rfl⟩, (congrArg Subtype.val hvg).trans hvx⟩
      · rintro ⟨v, ⟨g, hg, hvg⟩, hvx⟩
        exact ⟨p g, ⟨g, hg, rfl⟩, (congrArg (componentProjection G) hvg).trans hvx⟩
    exact U.isOpen.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr (heq.symm ▸ ho)
  refine e.toHomeomorphOfContinuousOpen he ?_
  intro A hA
  have heq : e '' A = p '' ((componentProjection H) ⁻¹' A) := by
    rw [← hcomp]
    change e '' A = (fun x => e (componentProjection H x)) '' ((componentProjection H) ⁻¹' A)
    rw [← image_image e (componentProjection H), image_preimage_eq _ (surjective_componentProjection H)]
  rw [heq]
  exact hopen _ (hA.preimage (continuous_componentProjection H))

theorem compactSpace_componentQuotient_lift (U : OpenSubgroup (ComponentQuotient G))
    (hU : IsCompact (U : Set (ComponentQuotient G))) : CompactSpace (ComponentQuotient (liftOpenSubgroup G U)) := by
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  exact (openComponentQuotientHomeomorph G U).symm.compactSpace

theorem center_quotient_center_eq_bot [ConnectedSpace G] [DiscreteTopology (Subgroup.center G)] :
    Subgroup.center (G ⧸ Subgroup.center G) = ⊥ := by
  refine bot_unique fun a ha => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hcentral (h : G) : g * h * g⁻¹ * h⁻¹ ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (g * h * g⁻¹ * h⁻¹) = 1
    have he : q h * q g = q g * q h := Subgroup.mem_center_iff.mp ha (q h)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← he]
    simp [mul_assoc]
  let c (h : G) : Subgroup.center G := ⟨g * h * g⁻¹ * h⁻¹, hcentral h⟩
  have hc : Continuous c :=
    (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv).subtype_mk _
  have hcomm (h : G) : g * h * g⁻¹ * h⁻¹ = 1 := by
    have he : c h = c 1 := TotallyDisconnectedSpace.eq_of_continuous c hc h 1
    simpa [c] using congrArg Subtype.val he
  change q g = 1
  apply (QuotientGroup.eq_one_iff g).mpr
  rw [Subgroup.mem_center_iff]
  intro h
  calc
    h * g = (g * h * g⁻¹ * h⁻¹) * h * g := by rw [hcomm, one_mul]
    _ = g * h := by simp [mul_assoc]

end Bost.Analytic
