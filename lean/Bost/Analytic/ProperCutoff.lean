module

public import Bost.Analytic.CutoffProjection
public import Bost.Analytic.CoefficientMap
public import Bost.Proper.Nerve
public import Bost.CoefficientAssembly.CompactSupport

@[expose] public section

noncomputable section
open scoped Classical ZeroAtInfty Topology
open Filter

namespace Bost.Analytic

variable {G : Type*} [Group G]

structure ProperPatch (G : Type*) [Group G] where
  space : Set (Proper.Simplex G)
  closed : IsClosed space
  stable : ∀ (g : G) x, x ∈ space → g • x ∈ space
  representatives : Finset G
  covered : ∀ x ∈ space, ∃ g : G, x.val.val.support ⊆ ((representatives.image (g * ·)) : Set G)

namespace ProperPatch

variable (Y : ProperPatch G)

abbrev Points := ↥Y.space

def translatedFace (D : Finset G) : Set (Proper.Simplex G) :=
  {x | ∃ g, x.val.val.support ⊆ ((D.image (g * ·)) : Set G)}

theorem translatedFace_closed (D : Finset G) : IsClosed (translatedFace D) := by
  apply Proper.realizes.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  intro F
  let C := F.powerset.filter (fun E => ∃ g, E ⊆ D.image (g * ·))
  let face (E : Finset G) := {z : Proper.Face F | z.val.val.support ⊆ (E : Set G)}
  have hface (E : Finset G) : IsClosed (face E) := by
    have he : face E = ⋂ g : {g // g ∉ E}, {z : Proper.Face F | z.val.val g.val = 0} := by
      ext z
      simp only [face, Set.mem_ofPred, Set.mem_iInter]
      exact ⟨fun h g => not_ne_iff.mp fun hn => g.property (h hn), fun h g hg => by
        by_contra hn
        exact hg (h ⟨g, hn⟩)⟩
    rw [he]
    exact isClosed_iInter fun g => isClosed_eq (EFin.continuous_apply' continuous_subtype_val _) continuous_const
  have hUnion : IsClosed (⋃ E ∈ C, face E) := C.finite_toSet.isClosed_biUnion fun E _ => hface E
  convert hUnion using 1
  ext z
  constructor
  · rintro ⟨g, hg⟩
    let E := F ∩ D.image (g * ·)
    refine Set.mem_iUnion₂.mpr ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      Finset.inter_subset_left, g, Finset.inter_subset_right⟩, ?_⟩
    exact fun _ hx => Finset.mem_inter.mpr ⟨z.property hx, hg hx⟩
  · intro h
    obtain ⟨E, hE, hz⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hE).2
    exact ⟨g, fun _ hx => hg (hz hx)⟩

def ofFace (D : Finset G) : ProperPatch G where
  space := translatedFace D
  closed := translatedFace_closed D
  stable h x := by
    rintro ⟨g, hg⟩
    refine ⟨h * g, fun a ha => ?_⟩
    rw [Function.mem_support, Proper.val_smul, EFin.smul_apply] at ha
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (hg ha)
    refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
    rw [mul_assoc, he, mul_inv_cancel_left]
  representatives := D
  covered _ := id

theorem ofFace_mono {D E : Finset G} (h : D ⊆ E) : (ofFace D).space ⊆ (ofFace E).space := by
  rintro x ⟨g, hg⟩
  exact ⟨g, fun a ha => Finset.image_subset_image h (hg ha)⟩

theorem exists_ofFace_containing {K : Set (Proper.Simplex G)} (hK : IsCompact K) :
    ∃ D : Finset G, K ⊆ (ofFace D).space := by
  obtain ⟨D, hD⟩ := Proper.compact_support_bounded hK
  exact ⟨D, fun x hx => ⟨1, by simpa only [one_mul, Finset.image_id'] using hD x hx⟩⟩

instance : MulAction G Y.Points where
  smul g x := ⟨g • x.val, Y.stable g x.val x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

instance : ContinuousConstSMul G Y.Points where
  continuous_const_smul g := ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _

def identityFace : Finset G := Y.representatives.biUnion fun x => Y.representatives.image (x⁻¹ * ·)

theorem support_subset_identityFace (x : Y.Points) (hx : x.val.val.val 1 ≠ 0) :
    x.val.val.val.support ⊆ (Y.identityFace : Set G) := by
  obtain ⟨g, hg⟩ := Y.covered x.val x.property
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (hg hx)
  have hg' : g = a⁻¹ := eq_inv_of_mul_eq_one_left he
  intro b hb
  exact Finset.mem_biUnion.mpr ⟨a, ha, hg' ▸ hg hb⟩

theorem isCompact_simplex_face (D : Finset G) :
    IsCompact {x : Proper.Simplex G | x.val.val.support ⊆ (D : Set G)} := by
  let V := ⋃ S ∈ Proper.Flag.inFace D, Set.range S.point
  have hV : IsCompact V := (Proper.Flag.finite_inFace D).isCompact_biUnion fun S _ =>
    isCompact_range S.cont_point
  convert hV using 1
  ext x
  constructor
  · intro h
    obtain ⟨S, z, hx, _, hs⟩ := Proper.Flag.cover x
    have hS : S ∈ Proper.Flag.inFace D := fun F hF =>
      Finset.mem_powerset.mpr (fun g hg => h (hs F hF hg))
    exact Set.mem_iUnion₂.mpr ⟨S, hS, z, hx⟩
  · intro h
    obtain ⟨S, hS, z, rfl⟩ := Set.mem_iUnion₂.mp h
    exact (S.support z).trans (fun g hg => by
      obtain ⟨F, hF, hgf⟩ := Finset.mem_biUnion.mp hg
      exact (Finset.mem_powerset.mp (hS hF)) hgf)

def identityCutoff : C₀(Y.Points, ℝ) where
  toFun x := x.val.val.val 1
  continuous_toFun := (EFin.continuous_apply' Proper.cont_val 1).comp continuous_subtype_val
  zero_at_infty' := by
    let K := {x : Proper.Simplex G | x.val.val.support ⊆ (Y.identityFace : Set G)}
    have hK : IsCompact (Subtype.val ⁻¹' K : Set Y.Points) :=
      Y.closed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_simplex_face Y.identityFace)
    apply tendsto_const_nhds.congr'
    filter_upwards [hK.compl_mem_cocompact] with x hx
    exact (not_ne_iff.mp fun h => hx (Y.support_subset_identityFace x h)).symm

@[simp] theorem identityCutoff_apply (x : Y.Points) : Y.identityCutoff x = x.val.val.val 1 := rfl

@[simp] theorem identityCutoff_translate (g : G) (x : Y.Points) : Y.identityCutoff (g⁻¹ • x) = x.val.val.val g := by
  change (g⁻¹ • x.val).val.val 1 = _
  rw [Proper.val_smul, EFin.smul_apply, inv_inv, mul_one]

def compactCutoff : CompactCutoff G Y.Points where
  function := Y.identityCutoff
  nonneg x := x.val.val.nonneg 1
  supportLabels := Y.identityFace
  outside g hg x := by
    rw [identityCutoff_apply, identityCutoff_translate]
    by_contra hn
    exact hg (Y.support_subset_identityFace x (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn))
  summable x := by
    simp only [identityCutoff_translate]
    exact summable_of_ne_finset_zero (s := x.val.val.finite_supp.toFinset) fun g hg => by
      by_contra hn
      exact hg ((Set.Finite.mem_toFinset _).mpr hn)
  sum_one x := by
    simp only [identityCutoff_translate]
    exact (tsum_eq_finsum x.val.val.finite_supp).trans x.val.val.sum_eq

section Restriction

variable {Y Z : ProperPatch G} (h : Y.space ⊆ Z.space) (𝕜 : Type*) [RCLike 𝕜]

def inclusionCocompact : CocompactMap Y.Points Z.Points := by
  have hi := Topology.IsClosedEmbedding.inclusion h (Y.closed.preimage continuous_subtype_val)
  exact ⟨⟨Set.inclusion h, hi.continuous⟩, hi.tendsto_cocompact⟩

def restrict : C₀(Z.Points, 𝕜) →ₙₐ[𝕜] C₀(Y.Points, 𝕜) :=
  ZeroAtInftyContinuousMap.compNonUnitalAlgHom (inclusionCocompact h)

theorem norm_restrict_le (f : C₀(Z.Points, 𝕜)) : ‖restrict h 𝕜 f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x =>
    f.toBCF.norm_coe_le_norm (Set.inclusion h x)

theorem restrict_equivariant (g : G) (f : C₀(Z.Points, 𝕜)) :
    restrict h 𝕜 (zeroAtInftyAction (𝕜 := 𝕜) g f) = zeroAtInftyAction (𝕜 := 𝕜) g (restrict h 𝕜 f) := by
  ext x
  rfl

def restrictCrossed :
    CrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Z.Points) (A := 𝕜)) →ₙₐ[𝕜]
      CrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y.Points) (A := 𝕜)) :=
  CrossedProduct.mapCoefficients (restrict h 𝕜) (norm_restrict_le h 𝕜) (restrict_equivariant h 𝕜)

@[simp] theorem restrictCrossed_cutoffProjection :
    restrictCrossed h 𝕜 (Z.compactCutoff.projection 𝕜) = Y.compactCutoff.projection 𝕜 := by
  apply CrossedProduct.ext
  intro g
  ext x
  rfl

end Restriction

end ProperPatch

end Bost.Analytic
