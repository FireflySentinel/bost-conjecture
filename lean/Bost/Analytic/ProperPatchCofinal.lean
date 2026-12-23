module

public import Bost.Analytic.ProperCutoff

@[expose] public section

noncomputable section
open scoped Classical Topology
open Topology

namespace Bost.Proper

variable {G : Type*} [Group G]

abbrev OrbitSpace (G : Type*) [Group G] := MulAction.orbitRel.Quotient G (Simplex G)

def orbitPoint (x : Simplex G) : OrbitSpace G := Quotient.mk _ x

theorem orbitPoint_smul (g : G) (x : Simplex G) : orbitPoint (g • x) = orbitPoint x :=
  Quotient.sound (show g • x ∈ MulAction.orbit G x from ⟨g, rfl⟩)

def faceDifferences (D : Finset G) : Finset G := (D.product D).image fun p => p.1⁻¹ * p.2

def differences (x : Simplex G) : Finset G := faceDifferences x.val.finite_supp.toFinset

theorem mem_differences (x : Simplex G) (a : G) : a ∈ differences x ↔
    ∃ b ∈ x.val.val.support, ∃ c ∈ x.val.val.support, b⁻¹ * c = a := by
  constructor
  · intro h
    obtain ⟨⟨b, c⟩, hbc, he⟩ := Finset.mem_image.mp h
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
    exact ⟨b, (Set.Finite.mem_toFinset _).mp hb, c, (Set.Finite.mem_toFinset _).mp hc, he⟩
  · rintro ⟨b, hb, c, hc, h⟩
    exact Finset.mem_image.mpr ⟨(b, c), Finset.mem_product.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr hb, (Set.Finite.mem_toFinset _).mpr hc⟩, h⟩

theorem mem_support_smul (g : G) (x : Simplex G) (a : G) :
    a ∈ (g • x).val.val.support ↔ g⁻¹ * a ∈ x.val.val.support := by
  rw [Function.mem_support, Function.mem_support, val_smul, EFin.smul_apply]

theorem differences_smul (g : G) (x : Simplex G) : differences (g • x) = differences x := by
  ext a
  simp only [mem_differences, mem_support_smul]
  constructor
  · rintro ⟨b, hb, c, hc, h⟩
    exact ⟨g⁻¹ * b, hb, g⁻¹ * c, hc, by simpa [mul_inv_rev, mul_assoc] using h⟩
  · rintro ⟨b, hb, c, hc, h⟩
    exact ⟨g * b, by simpa, g * c, by simpa, by simpa [mul_inv_rev, mul_assoc] using h⟩

theorem mem_patch_of_differences (x : Simplex G) {D : Finset G} (h : differences x ⊆ D) :
    x ∈ (Analytic.ProperPatch.ofFace D).space := by
  obtain ⟨b, hb⟩ := x.val.exists_pos
  refine ⟨b, fun c hc => Finset.mem_image.mpr ⟨b⁻¹ * c, h ?_, mul_inv_cancel_left _ _⟩⟩
  exact (mem_differences x _).mpr ⟨b, hb.ne', c, hc, rfl⟩

theorem differences_le_of_face (D : Finset G) (x : Face D) :
    differences (⟨x.val⟩ : Simplex G) ⊆ faceDifferences D := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := (mem_differences _ _).mp ha
  exact Finset.mem_image.mpr ⟨(b, c), Finset.mem_product.mpr ⟨x.property hb, x.property hc⟩, rfl⟩

theorem differences_eq_of_orbitPoint_eq {x y : Simplex G} (h : orbitPoint x = orbitPoint y) :
    differences x = differences y := by
  obtain ⟨g, rfl⟩ := (Quotient.exact h : x ∈ MulAction.orbit G y)
  exact differences_smul g y

theorem finite_orbit_inter_face (F : Finset G) (x : Simplex G) :
    {z : Face F | orbitPoint (⟨z.val⟩ : Simplex G) = orbitPoint x}.Finite := by
  obtain ⟨b, hb⟩ := x.val.exists_pos
  let S : Set G := {g | g * b ∈ F}
  have hS : S.Finite := F.finite_toSet.preimage (Equiv.mulRight b).injective.injOn
  let e : Face F → Simplex G := fun q => ⟨q.val⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Simplex.val h)
  refine ((hS.image (fun g => g • x)).preimage he.injOn).subset ?_
  intro z hz
  obtain ⟨g, hg⟩ := (Quotient.exact hz : e z ∈ MulAction.orbit G x)
  have hm : g * b ∈ (g • x).val.val.support := by
    rw [mem_support_smul, inv_mul_cancel_left]
    exact hb.ne'
  have he : g • x = (⟨z.val⟩ : Simplex G) := hg
  have hz' : g * b ∈ (⟨z.val⟩ : Simplex G).val.val.support := by rwa [← he]
  exact ⟨g, z.property hz', hg⟩

private theorem isClosed_orbits_of_differences {o : ℕ → Simplex G} {a : ℕ → G}
    (ha : Function.Injective a) (hs : ∀ n, a n ∈ differences (o n)) (T : Set (OrbitSpace G))
    (hT : T ⊆ Set.range (orbitPoint ∘ o)) : IsClosed T := by
  apply (isQuotientMap_quotient_mk' (s := MulAction.orbitRel G (Simplex G))).isClosed_preimage.mp
  apply realizes.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  intro F
  let faceMap : Face F → Simplex G := fun z => ⟨z.val⟩
  have : T2Space (Face F) := T2Space.of_injective_continuous (f := faceMap)
    (fun _ _ he => Subtype.ext (congrArg Simplex.val he)) (realizes.continuous.comp continuous_sigmaMk)
  let C := {n | a n ∈ faceDifferences F}
  have hC : C.Finite := (faceDifferences F).finite_toSet.preimage ha.injOn
  apply Set.Finite.isClosed
  refine (hC.biUnion (fun n _ => finite_orbit_inter_face F (o n))).subset ?_
  intro z hz
  obtain ⟨n, hn⟩ := hT hz
  have he : orbitPoint (⟨z.val⟩ : Simplex G) = orbitPoint (o n) := hn.symm
  exact Set.mem_iUnion₂.mpr ⟨n, differences_le_of_face F z ((differences_eq_of_orbitPoint_eq he).symm ▸ hs n), he⟩

theorem compact_orbit_differences {K : Set (OrbitSpace G)} (hK : IsCompact K) :
    ∃ D : Finset G, ∀ x : Simplex G, orbitPoint x ∈ K → differences x ⊆ D := by
  by_contra h
  have hbad (D : Finset G) : ∃ x : Simplex G, orbitPoint x ∈ K ∧ ∃ a ∈ differences x, a ∉ D := by
    by_contra hn
    exact h ⟨D, fun x hx a ha => Classical.byContradiction fun hm => hn ⟨x, hx, a, ha, hm⟩⟩
  choose p hp a ha hn using hbad
  let D : ℕ → Finset G := fun n => Nat.iterate (fun F => F ∪ differences (p F)) n ∅
  have hDnext (n : ℕ) : D (n + 1) = D n ∪ differences (p (D n)) := Function.iterate_succ_apply' _ _ _
  have hD : Monotone D := monotone_nat_of_le_succ fun n => by
    rw [hDnext]
    exact Finset.subset_union_left
  let x : ℕ → Simplex G := p ∘ D
  let b : ℕ → G := a ∘ D
  let o := orbitPoint ∘ x
  have hb (n : ℕ) : b n ∈ differences (x n) := ha (D n)
  have hbn (n : ℕ) : b n ∉ D n := hn (D n)
  have hb_prefix (n m : ℕ) (hnm : n < m) : differences (x n) ⊆ D m := by
    apply Finset.Subset.trans _ (hD (Nat.succ_le_of_lt hnm))
    rw [hDnext]
    exact Finset.subset_union_right
  have hinj_b : Function.Injective b := by
    intro n m he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hnm | hmn
    · exact hbn m (he ▸ hb_prefix n m hnm (hb n))
    · exact hbn n (he.symm ▸ hb_prefix m n hmn (hb m))
  have hinj_o : Function.Injective o := by
    have hne (m n : ℕ) (hmn : m < n) : o m ≠ o n := by
      intro he
      have hd := differences_eq_of_orbitPoint_eq he
      exact hbn n (hb_prefix m n hmn (hd.symm ▸ hb n))
    intro m n he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hmn | hnm
    · exact hne m n hmn he
    · exact hne n m hnm he.symm
  have hsub : Set.range o ⊆ K := by rintro _ ⟨n, rfl⟩; exact hp (D n)
  have hclosed (T : Set (OrbitSpace G)) (hT : T ⊆ Set.range o) : IsClosed T :=
    isClosed_orbits_of_differences hinj_b hb T hT
  let O := Set.range o
  haveI : CompactSpace O := isCompact_iff_compactSpace.mp (hK.of_isClosed_subset
    (hclosed O Set.Subset.rfl) hsub)
  haveI : DiscreteTopology O := discreteTopology_iff_isOpen_singleton.mpr fun u => by
    rw [← isClosed_compl_iff]
    have hC : IsClosed (Subtype.val '' (({u} : Set O)ᶜ)) :=
      hclosed _ (by rintro _ ⟨z, _, rfl⟩; exact z.property)
    have he : Subtype.val ⁻¹' (Subtype.val '' (({u} : Set O)ᶜ)) = ({u} : Set O)ᶜ := by
      ext z
      constructor
      · rintro ⟨w, hw, hz⟩
        exact Subtype.val_injective hz ▸ hw
      · exact fun h => ⟨z, h, rfl⟩
    exact he ▸ hC.preimage continuous_subtype_val
  letI : Finite O := finite_of_compact_of_discrete
  letI : Finite ℕ := Finite.of_injective (fun n => (⟨o n, n, rfl⟩ : O))
    (fun _ _ he => hinj_o (congrArg Subtype.val he))
  exact not_finite ℕ

theorem compact_orbit_covered {K : Set (OrbitSpace G)} (hK : IsCompact K) :
    ∃ D : Finset G, orbitPoint ⁻¹' K ⊆ (Analytic.ProperPatch.ofFace D).space := by
  obtain ⟨D, hD⟩ := compact_orbit_differences hK
  exact ⟨D, fun x hx => mem_patch_of_differences x (hD x hx)⟩

theorem compact_patch_orbit_image (D : Finset G) :
    IsCompact (orbitPoint '' (Analytic.ProperPatch.ofFace D).space) := by
  let F := {x : Simplex G | x.val.val.support ⊆ (D : Set G)}
  have he : orbitPoint '' (Analytic.ProperPatch.ofFace D).space = orbitPoint '' F := by
    ext o
    constructor
    · rintro ⟨x, ⟨g, hg⟩, rfl⟩
      refine ⟨g⁻¹ • x, ?_, orbitPoint_smul _ _⟩
      intro b hb
      rw [mem_support_smul, inv_inv] at hb
      obtain ⟨c, hc, hbc⟩ := Finset.mem_image.mp (hg hb)
      exact (mul_left_cancel hbc) ▸ hc
    · rintro ⟨x, hx, rfl⟩
      change x.val.val.support ⊆ (D : Set G) at hx
      exact ⟨x, ⟨1, by simpa only [one_mul, Finset.image_id'] using hx⟩, rfl⟩
  rw [he]
  exact (Analytic.ProperPatch.isCompact_simplex_face D).image continuous_quotient_mk'

theorem exists_countable_patch_exhaustion [Countable G] :
    ∃ D : ℕ → Finset G, Monotone D ∧ ∀ K : Set (OrbitSpace G), IsCompact K →
      ∃ n, orbitPoint ⁻¹' K ⊆ (Analytic.ProperPatch.ofFace (D n)).space := by
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let D (n : ℕ) := (Finset.range n).image e
  refine ⟨D, fun a b h => Finset.image_subset_image (Finset.range_subset_range.mpr h), fun K hK => ?_⟩
  obtain ⟨P, hP⟩ := compact_orbit_covered hK
  choose index hindex using he
  refine ⟨P.sup index + 1, hP.trans (Analytic.ProperPatch.ofFace_mono ?_)⟩
  intro g hg
  exact Finset.mem_image.mpr ⟨index g, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hg)), hindex g⟩

end Bost.Proper
