module

public import Bost.LieQuotient.Defs
public import Bost.LieQuotient.Induced
public import Bost.LieQuotient.Cartan.Main
public import Bost.LieQuotient.Yamabe.Main
public import Bost.LieQuotient.Kernel.Main
public import Bost.LieQuotient.Gleason.Main
public import Bost.LocallyCompact.InvariantMean
public import Bost.LocallyCompact.CompactQuotientPullback
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Baire.LocallyCompactRegular

@[expose] public section

open Set Filter Topology
open scoped Matrix

namespace Bost.LieQuotient

universe u

structure SymmetricModel (H : Type u) [Group H] [TopologicalSpace H] where
  n : ℕ
  G : Subgroup (GL (Fin n) ℝ)
  isClosed_G : IsClosed (G : Set (GL (Fin n) ℝ))
  transpose_mem : ∀ g ∈ G, ∃ h ∈ G,
    (h : Matrix (Fin n) (Fin n) ℝ) = (g : Matrix (Fin n) (Fin n) ℝ)ᵀ
  exp_smul_mem : ∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ = A →
    (∃ g ∈ G, (g : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp A) →
    ∀ t : ℝ, ∃ g ∈ G, (g : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (t • A)
  ρ : H →* GL (Fin n) ℝ
  continuous_ρ : Continuous ρ
  range_le : ρ.range ≤ G
  component_subset : connectedComponentIn (G : Set (GL (Fin n) ℝ)) 1 ⊆ ρ.range
  amenable : ∀ K : Subgroup (GL (Fin n) ℝ), IsCompact (K : Set (GL (Fin n) ℝ)) →
    Nonempty (Bost.Analytic.InvariantRUCMean (K.comap ρ))
  isClosed_range : IsClosed (ρ.range : Set (GL (Fin n) ℝ))
  component_mem_nhds : connectedComponentIn (G : Set (GL (Fin n) ℝ)) 1 ∈ 𝓝[(G : Set (GL (Fin n) ℝ))] 1

theorem compactSpace_componentQuotient_of_surjective {H L : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [Group L] [TopologicalSpace L] [IsTopologicalGroup L] (f : H →* L)
    (hf : Continuous f) (hs : Function.Surjective f)
    [CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H)] :
    CompactSpace (L ⧸ Subgroup.connectedComponentOfOne L) := by
  have hle : Subgroup.connectedComponentOfOne H ≤
      (Subgroup.connectedComponentOfOne L).comap f := fun x hx => by
    have h := hf.image_connectedComponent_subset (1 : H) ⟨x, hx, rfl⟩
    rw [map_one] at h
    exact h
  let φ : H ⧸ Subgroup.connectedComponentOfOne H → L ⧸ Subgroup.connectedComponentOfOne L :=
    Quotient.map' f fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      have := hle hab
      rwa [Subgroup.mem_comap, map_mul, map_inv] at this
  have hφ : Continuous φ :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (QuotientGroup.continuous_mk.comp hf)
  refine Function.Surjective.compactSpace hφ fun y => ?_
  obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨h, rfl⟩ := hs l
  exact ⟨QuotientGroup.mk h, rfl⟩

theorem isClosed_range_of_component_subset {n : ℕ} {H : Type*} [Group H] (ρ : H →* GL (Fin n) ℝ)
    (G : Subgroup (GL (Fin n) ℝ)) (hG : IsClosed (G : Set (GL (Fin n) ℝ))) (hle : ρ.range ≤ G)
    (hcomp : connectedComponentIn (G : Set (GL (Fin n) ℝ)) 1 ⊆ ρ.range)
    (hopen : connectedComponentIn (G : Set (GL (Fin n) ℝ)) 1 ∈ 𝓝[(G : Set (GL (Fin n) ℝ))] 1) :
    IsClosed (ρ.range : Set (GL (Fin n) ℝ)) := by
  let R : Subgroup G := ρ.range.subgroupOf G
  have hR : (R : Set G) ∈ 𝓝 (1 : G) := by
    rw [mem_nhds_subtype_iff_nhdsWithin]
    refine Filter.mem_of_superset hopen fun x hx => ?_
    have hxG : x ∈ G := connectedComponentIn_subset _ _ hx
    exact ⟨⟨x, hxG⟩, hcomp hx, rfl⟩
  have hRc : IsClosed (R : Set G) := R.isClosed_of_isOpen (R.isOpen_of_mem_nhds hR)
  have himage : ((↑) : G → GL (Fin n) ℝ) '' (R : Set G) = ρ.range := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hle hx⟩, hx, rfl⟩
  rw [← himage]
  exact hG.isClosedEmbedding_subtypeVal.isClosedMap _ hRc

theorem isOpenMap_rangeRestrict_of_isClosed {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] {n : ℕ}
    (ρ : H →* GL (Fin n) ℝ) (hρ : Continuous ρ) (hcl : IsClosed (ρ.range : Set (GL (Fin n) ℝ))) :
    IsOpenMap ρ.rangeRestrict := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  have : LocallyCompactSpace ρ.range := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : BaireSpace ρ.range := BaireSpace.of_t2Space_locallyCompactSpace
  exact MonoidHom.isOpenMap_of_sigmaCompact _ (MonoidHom.rangeRestrict_surjective ρ) (hρ.subtype_mk _)

theorem nonempty_symmetricModel (H : Type u) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    (hH : CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H)) :
    Nonempty (SymmetricModel H) := by
  obtain ⟨C, hCn, hCc, hnss⟩ := exists_compact_normal_noSmallSubgroups H hH
  have : IsClosed (C : Set H) := hCc.isClosed
  obtain ⟨D⟩ := nonempty_lieData (H ⧸ C) hnss
  obtain ⟨b, hcl, htr, hexp, hcomp, hopen⟩ := exists_cartan_basis (semisimplePart D)
  have := compactSpace_componentQuotient_of_surjective (QuotientGroup.mk' C)
    QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective C)
  obtain ⟨mN⟩ := nonempty_invariantMean_ker_rhoL (H ⧸ C) D b
  let ρ : H →* GL (Fin (Module.finrank ℝ (semisimplePart D))) ℝ :=
    (rhoL D b).comp (QuotientGroup.mk' C)
  have hρc : Continuous ρ := (continuous_rhoL D b).comp QuotientGroup.continuous_mk
  have hrange : ρ.range ≤ autGL b := by
    rintro _ ⟨h, rfl⟩
    exact rhoL_mem_autGL D b _
  have hsub : connectedComponentIn (autGL b : Set (GL (Fin (Module.finrank ℝ (semisimplePart D))) ℝ)) 1
      ⊆ ρ.range := by
    intro x hx
    have hx' := hcomp hx
    refine (Subgroup.closure_le ρ.range).mpr ?_ hx'
    rintro g ⟨Y, hY⟩
    obtain ⟨X, rfl⟩ := proj_surjective D Y
    obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective C (D.exp X)
    refine ⟨h, Units.ext ?_⟩
    change ((rhoL D b (QuotientGroup.mk' C h) : GL (Fin (Module.finrank ℝ (semisimplePart D))) ℝ) :
      Matrix (Fin (Module.finrank ℝ (semisimplePart D))) (Fin (Module.finrank ℝ (semisimplePart D))) ℝ) = _
    rw [hh, rhoL_exp, hY]
  have hclosed := isClosed_range_of_component_subset ρ (autGL b) hcl hrange hsub hopen
  refine ⟨⟨Module.finrank ℝ (semisimplePart D), autGL b, hcl, htr, hexp, ρ, hρc, hrange, hsub,
    fun K hK => ?_, hclosed, hopen⟩⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp hCc
  let : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  have mC : Bost.Analytic.InvariantRUCMean (QuotientGroup.mk' C).ker :=
    (Bost.Analytic.InvariantRUCMean.ofCompactGroup (G := C)).pushforward
      (Subgroup.inclusion (QuotientGroup.ker_mk' C).ge) (continuous_subtype_val.subtype_mk _)
      (fun x => ⟨⟨x, (QuotientGroup.ker_mk' C).le x.2⟩, rfl⟩)
  have hmkopen : IsOpenMap (QuotientGroup.mk' C : H →* H ⧸ C) := QuotientGroup.isOpenMap_coe
  have mker : Bost.Analytic.InvariantRUCMean ρ.ker :=
    Bost.Analytic.invariantMean_ker_comp (QuotientGroup.mk' C) (rhoL D b)
      QuotientGroup.continuous_mk hmkopen (QuotientGroup.mk'_surjective C) mC mN
  let Q := ρ.range
  let ρ' : H →* Q := ρ.rangeRestrict
  have hρ'c : Continuous ρ' := hρc.subtype_mk _
  have hρ's : Function.Surjective ρ' := MonoidHom.rangeRestrict_surjective ρ
  have hρ'o : IsOpenMap ρ' := isOpenMap_rangeRestrict_of_isClosed ρ hρc hclosed
  let K' : Subgroup Q := K.comap Q.subtype
  have hK' : IsCompact (K' : Set Q) := hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  have mker' : Bost.Analytic.InvariantRUCMean ρ'.ker :=
    mker.pushforward (Subgroup.inclusion (MonoidHom.ker_rangeRestrict ρ).ge) (continuous_subtype_val.subtype_mk _)
      (fun x => ⟨⟨x, (MonoidHom.ker_rangeRestrict ρ).le x.2⟩, rfl⟩)
  have m' := Bost.Analytic.invariantMean_comap_of_compact ρ' K' hρ'c hρ'o hρ's hK' mker'
  exact ⟨m'.pushforward (Subgroup.inclusion (fun x hx => hx)) (continuous_subtype_val.subtype_mk _)
    (fun x => ⟨⟨x, x.2⟩, rfl⟩)⟩

end Bost.LieQuotient
