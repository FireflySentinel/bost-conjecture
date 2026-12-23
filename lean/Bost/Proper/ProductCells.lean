module

public import Bost.Proper.ProductFlag
public import Bost.CoefficientAssembly.CompactSupport

@[expose] public section

noncomputable section
open scoped Classical Topology
open Topology

namespace Bost.Proper

variable {ι G : Type*}

def ProductCell (ι G : Type*) :=
  {S : Flag (ι × G) // ∀ F ∈ S.sets, ∀ i, (Layers.fiber i F).Nonempty}

namespace ProductCell

variable (S : ProductCell ι G)

abbrev Points := S.val.Points

def interior (z : S.Points) : ProductFlag ι G where
  layers := (S.val.layers z).barycentric
  fiber_nonempty i F hF := S.property F (S.val.active z hF) i
  sum_weights := by
    calc
      _ = ∑ F : ↥(S.val.layers z).sets, (F.val.card : ℝ) * (S.val.layers z).weight F.val :=
        Finset.sum_subtype (S.val.layers z).sets
          (p := fun F => F ∈ (S.val.layers z).sets) (fun _ => Iff.rfl) _
      _ = ∑ᶠ a, (S.val.layers z).profile a := (S.val.layers z).total
      _ = 1 := S.val.mass z

variable [Group G]

def point (z : S.Points) (i : ι) : Simplex G := (S.interior z).point i

theorem point_apply (z : S.Points) (i : ι) (a : G) :
    (S.point z i).val.val a = ∑ F ∈ S.val.sets,
      if (i, a) ∈ F then (F.card : ℝ) * S.val.coef z F / (Layers.fiber i F).card else 0 := by
  rw [point, ProductFlag.point, Layers.toSimplex_profile, ProductFlag.projection,
    Layers.normalized_project_profile]
  refine (Finset.sum_congr rfl (fun F _ => ?_)).trans (Finset.sum_subset (S.val.active z) ?_)
  · by_cases h : (i, a) ∈ F <;> simp [interior, Layers.barycentric, Flag.layers, h]
  · intro F _ hF
    have h := (S.val.layers z).zero F hF
    change S.val.coef z F = 0 at h
    rw [h, mul_zero, zero_div, ite_self]

theorem support_point (z : S.Points) (i : ι) :
    (S.point z i).val.val.support ⊆ (Layers.fiber i S.val.vertices : Set G) := by
  intro a ha
  by_contra hn
  apply ha
  rw [point_apply]
  exact Finset.sum_eq_zero fun F hF => ite_eq_right (fun hh =>
    hn ((Layers.mem_fiber i S.val.vertices a).mpr (S.val.le_vertices hF hh)))

theorem continuous_point : Continuous S.point := by
  apply continuous_pi
  intro i
  refine through_face (f := fun z => (S.point z i).val) ?_ (Layers.fiber i S.val.vertices)
    (fun z => S.support_point z i)
  apply EFin.continuous_mk'
  intro a
  simp only [point_apply]
  apply continuous_finsetSum
  intro F _
  by_cases h : (i, a) ∈ F
  · simp only [ite_eq_left h]
    exact (continuous_const.mul (S.val.cont_coef F)).div_const _
  · simp only [ite_eq_right h]
    exact continuous_const

theorem point_injective : Function.Injective S.point := by
  intro z w h
  have he := congrArg ProductFlag.layers (ProductFlag.point_injective h)
  have hw := Layers.barycentric_injective he
  apply Subtype.ext
  funext F
  rw [← S.val.coef_eq z F, ← S.val.coef_eq w F]
  exact congrArg (fun u : Layers (ι × G) => (F.val.card : ℝ) * u.weight F.val) hw

theorem isClosedEmbedding_point : IsClosedEmbedding S.point :=
  S.continuous_point.isClosedEmbedding S.point_injective

def ofProductFlag (P : ProductFlag ι G) : ProductCell ι G :=
  ⟨P.layers.flag, fun F hF i => P.fiber_nonempty i F hF⟩

omit [Group G] in
theorem normalized_mass (P : ProductFlag ι G) : ∑ᶠ p, P.layers.normalized.profile p = 1 := by
  rw [← Layers.total]
  calc
    _ = ∑ F ∈ P.layers.sets, P.layers.normalized.barycentric.weight F :=
      (Finset.sum_subtype P.layers.sets (p := fun F => F ∈ P.layers.sets) (fun _ => Iff.rfl) _).symm
    _ = 1 := by rw [Layers.barycentric_normalized, P.sum_weights]

def coords (P : ProductFlag ι G) : (ofProductFlag P).Points :=
  P.layers.normalized.coordinates (normalized_mass P)

omit [Group G] in
@[simp] theorem interior_coords (P : ProductFlag ι G) : (ofProductFlag P).interior (coords P) = P := by
  apply ProductFlag.ext
  change ((P.layers.normalized.flag.layers (P.layers.normalized.coordinates (normalized_mass P))).barycentric) = P.layers
  rw [Layers.layers_coord, Layers.barycentric_normalized]

@[simp] theorem point_coords (P : ProductFlag ι G) : (ofProductFlag P).point (coords P) = P.point := by
  exact congrArg ProductFlag.point (interior_coords P)

theorem vertex_subset_support (P : ProductFlag ι G) {F : Finset (ι × G)} (hF : F ∈ P.layers.sets)
    {i : ι} {a : G} (ha : (i, a) ∈ F) : a ∈ (P.point i).val.val.support := by
  have hmem : Layers.fiber i F ∈ (P.projection i).normalized.sets :=
    Finset.mem_image_of_mem _ hF
  have hm := (P.projection i).normalized.subset_supp hmem ((Layers.mem_fiber i F a).mpr ha)
  rwa [ProductFlag.point, Layers.toSimplex_profile]

variable [Finite ι] [Nonempty ι]

theorem cover (x : ι → Simplex G) : ∃ (S : ProductCell ι G) (z : S.Points), S.point z = x := by
  obtain ⟨P, hP⟩ := ProductFlag.point_surjective x
  exact ⟨ofProductFlag P, coords P, (point_coords P).trans hP⟩

theorem compact_cover {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {x : Z → ι → Simplex G}
    (hx : Continuous x) : ∃ C : Finset (ProductCell ι G),
      ∀ z, ∃ P : ProductFlag ι G, ofProductFlag P ∈ C ∧ P.point = x z := by
  letI : Fintype ι := Fintype.ofFinite ι
  have hi : ∀ i : ι, Continuous (fun z : Z => x z i) := continuous_pi_iff.mp hx
  choose F hF using fun i : ι => continuous_support_bounded (hi i)
  let D := Finset.univ.biUnion fun i => (F i).image fun a => (i, a)
  let K : Set (ProductCell ι G) := {S | S.val ∈ Flag.inFace D}
  have hK : K.Finite := (Flag.finite_inFace D).preimage Subtype.val_injective.injOn
  refine ⟨hK.toFinset, fun z => ?_⟩
  obtain ⟨P, hP⟩ := ProductFlag.point_surjective (x z)
  refine ⟨P, (Set.Finite.mem_toFinset hK).mpr ?_, hP⟩
  intro E hE
  refine Finset.mem_powerset.mpr ?_
  intro ⟨i, a⟩ ha
  have hmem := vertex_subset_support P hE ha
  rw [hP] at hmem
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, hF i z hmem, rfl⟩⟩

theorem continuous_comp_of_cells {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Z] {f : (ι → Simplex G) → Y} (hf : ∀ S : ProductCell ι G, Continuous (f ∘ S.point))
    {x : Z → ι → Simplex G} (hx : Continuous x) : Continuous (f ∘ x) := by
  obtain ⟨C, hC⟩ := compact_cover hx
  apply continuous_iff_isClosed.mpr
  intro U hU
  let V := ⋃ S ∈ C, S.point '' ((f ∘ S.point) ⁻¹' U)
  have hV : IsClosed V := C.finite_toSet.isClosed_biUnion fun S _ =>
    (S.isClosedEmbedding_point.isClosedMap _ (hU.preimage (hf S)))
  have he : (f ∘ x) ⁻¹' U = x ⁻¹' V := by
    ext z
    constructor
    · intro hz
      obtain ⟨P, hP, ht⟩ := hC z
      have he := (point_coords P).trans ht
      exact Set.mem_iUnion₂.mpr ⟨ofProductFlag P, hP, coords P,
        show f ((ofProductFlag P).point (coords P)) ∈ U by rw [he]; exact hz, he⟩
    · intro hz
      obtain ⟨S, _, t, ht, he⟩ := Set.mem_iUnion₂.mp hz
      exact show f (x z) ∈ U by rw [← he]; exact ht
  rw [he]
  exact hV.preimage hx

end ProductCell

end Bost.Proper
