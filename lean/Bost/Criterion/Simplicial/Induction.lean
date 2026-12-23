module

public import Bost.Criterion.Simplicial.Complex
public import Mathlib.Algebra.FiveLemma

@[expose] public noncomputable section

open Set
open scoped Classical

namespace Bost.Simplicial

universe v w

variable {G : Type v} {V : Type} [Group G] [MulAction G V]

def Complex.topCells (K : Complex G V) (n : ℕ) : Set (Finset V) :=
  {s | s ∈ K.faces ∧ s.card = n + 1}

variable (G) in
def faceOrbit (s : Finset V) : Set (Finset V) := range fun g : G => s.image (g • ·)

variable (G) in
def InvariantCells (P : Set (Finset V)) : Prop := ∀ g : G, ∀ s ∈ P, s.image (g • ·) ∈ P

theorem mem_faceOrbit_self (s : Finset V) : s ∈ faceOrbit G s := ⟨1,image_one_smul s⟩

theorem invariant_faceOrbit (s : Finset V) : InvariantCells G (faceOrbit G s) := by
  rintro g _ ⟨h,rfl⟩
  exact ⟨g * h,(image_smul_smul g h s).symm⟩

theorem invariant_biUnion_faceOrbit (F : Finset (Finset V)) :
    InvariantCells G (⋃ s ∈ F, faceOrbit G s) := by
  intro g t ht
  obtain ⟨s,hs,ht⟩ := mem_iUnion₂.mp ht
  exact mem_iUnion₂.mpr ⟨s,hs,invariant_faceOrbit s g t ht⟩

theorem faceOrbit_subset {P : Set (Finset V)} (hP : InvariantCells G P) {s : Finset V}
    (hs : s ∈ P) : faceOrbit G s ⊆ P := by
  rintro _ ⟨g,rfl⟩
  exact hP g s hs

variable (G V) in
structure SkeletalTheory where
  total : Complex G V → ℤ → Type w
  cells : Set (Finset V) → ℤ → Type w
  totalGroup : ∀ K j, AddCommGroup (total K j)
  cellsGroup : ∀ P j, AddCommGroup (cells P j)
  incl : ∀ (K : Complex G V) (n : ℕ) (j : ℤ),
    total (K.skeleton n) j →+ total (K.skeleton (n+1)) j
  res : ∀ (K : Complex G V) (n : ℕ) (j : ℤ),
    total (K.skeleton (n+1)) j →+ cells (K.topCells n) j
  bd : ∀ (K : Complex G V) (n : ℕ) (j : ℤ),
    cells (K.topCells n) j →+ total (K.skeleton n) (j+1)
  exact_incl : ∀ K n j, Function.Exact (bd K n j) (incl K n (j+1))
  exact_res : ∀ K n j, Function.Exact (incl K n j) (res K n j)
  exact_bd : ∀ K n j, Function.Exact (res K n j) (bd K n j)
  total_empty : ∀ (K : Complex G V) (j : ℤ), K.faces = ∅ → Subsingleton (total K j)
  cells_empty : ∀ j : ℤ, Subsingleton (cells ∅ j)
  split : ∀ (n : ℕ) (P Q : Set (Finset V)), (∀ s ∈ P, s.card = n + 1) → (∀ s ∈ Q, s.card = n + 1) →
    Disjoint P Q → InvariantCells G P → InvariantCells G Q →
    ∀ j : ℤ, cells (P ∪ Q) j ≃+ cells P j × cells Q j

attribute [instance] SkeletalTheory.totalGroup SkeletalTheory.cellsGroup

structure SkeletalTransformation (H H' : SkeletalTheory.{v,w} G V) where
  total : ∀ K j, H.total K j →+ H'.total K j
  cells : ∀ P j, H.cells P j →+ H'.cells P j
  incl_comm : ∀ K n j x, total _ j (H.incl K n j x) = H'.incl K n j (total _ j x)
  res_comm : ∀ K n j x, cells _ j (H.res K n j x) = H'.res K n j (total _ j x)
  bd_comm : ∀ K n j x, total _ (j+1) (H.bd K n j x) = H'.bd K n j (cells _ j x)
  split_comm : ∀ n P Q cP cQ hd hP hQ j x,
    H'.split n P Q cP cQ hd hP hQ j (cells (P ∪ Q) j x) =
      (cells P j (H.split n P Q cP cQ hd hP hQ j x).1,
        cells Q j (H.split n P Q cP cQ hd hP hQ j x).2)

namespace SkeletalTransformation

variable {H H' : SkeletalTheory.{v,w} G V} (η : SkeletalTransformation H H')

theorem cells_bijective_union (n : ℕ) (P Q : Set (Finset V)) (cP : ∀ s ∈ P, s.card = n + 1)
    (cQ : ∀ s ∈ Q, s.card = n + 1) (hd : Disjoint P Q)
    (hP : InvariantCells G P) (hQ : InvariantCells G Q) (j : ℤ)
    (p : Function.Bijective (η.cells P j)) (q : Function.Bijective (η.cells Q j)) :
    Function.Bijective (η.cells (P ∪ Q) j) := by
  have he : ⇑(η.cells (P ∪ Q) j) =
      (H'.split n P Q cP cQ hd hP hQ j).symm ∘ Prod.map (η.cells P j) (η.cells Q j) ∘
        H.split n P Q cP cQ hd hP hQ j := by
    funext x
    exact ((H'.split n P Q cP cQ hd hP hQ j).eq_symm_apply).mpr
      (η.split_comm n P Q cP cQ hd hP hQ j x)
  rw [he]
  exact (H'.split n P Q cP cQ hd hP hQ j).symm.bijective.comp
    ((p.prodMap q).comp (H.split n P Q cP cQ hd hP hQ j).bijective)

theorem cells_bijective_orbits (n : ℕ) (j : ℤ) (F : Finset (Finset V))
    (hc : ∀ s ∈ F, s.card = n + 1)
    (h : ∀ s ∈ F, Function.Bijective (η.cells (faceOrbit G s) j)) :
    Function.Bijective (η.cells (⋃ s ∈ F, faceOrbit G s) j) := by
  induction F using Finset.induction_on with
  | empty =>
    have he : (⋃ s ∈ (∅ : Finset (Finset V)), faceOrbit G s) = ∅ := by
      simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
    rw [he]
    have := H.cells_empty j
    have := H'.cells_empty j
    exact ⟨fun a b _ => Subsingleton.elim a b,fun b => ⟨0,Subsingleton.elim _ b⟩⟩
  | insert s F _ ih =>
    have hF := ih (fun t ht => hc t (Finset.mem_insert_of_mem ht))
      fun t ht => h t (Finset.mem_insert_of_mem ht)
    rw [Finset.set_biUnion_insert]
    by_cases hs : s ∈ ⋃ t ∈ F, faceOrbit G t
    · rw [union_eq_right.mpr (faceOrbit_subset (invariant_biUnion_faceOrbit F) hs)]
      exact hF
    · refine η.cells_bijective_union n _ _ ?_ ?_ ?_ (invariant_faceOrbit s)
        (invariant_biUnion_faceOrbit F) j (h s (Finset.mem_insert_self _ _)) hF
      · rintro _ ⟨g,rfl⟩
        exact (card_image_smul g s).trans (hc s (Finset.mem_insert_self _ _))
      · intro u hu
        obtain ⟨t,ht,g,rfl⟩ := mem_iUnion₂.mp hu
        exact (card_image_smul g t).trans (hc t (Finset.mem_insert_of_mem ht))
      refine disjoint_left.mpr ?_
      rintro _ ⟨g,rfl⟩ hg
      apply hs
      have k := invariant_biUnion_faceOrbit F g⁻¹ _ hg
      rwa [image_inv_smul_smul] at k

theorem cells_bijective_top
    (h : ∀ (K : Complex G V), ∀ s ∈ K.faces, ∀ j : ℤ,
      Function.Bijective (η.cells (faceOrbit G s) j))
    (K : Complex G V) (n : ℕ) (j : ℤ) : Function.Bijective (η.cells (K.topCells n) j) := by
  obtain ⟨F,hF⟩ := K.finite_orbits
  let E := (F.image id).filter fun t => ∃ g : G, t.image (g • ·) ∈ K.topCells n
  have hE : ∀ t ∈ E, t ∈ K.topCells n := by
    intro t ht
    obtain ⟨g,hg⟩ := (Finset.mem_filter.mp ht).2
    refine ⟨?_,(card_image_smul g t).symm.trans hg.2⟩
    have k := K.smul_face g⁻¹ _ hg.1
    rwa [image_inv_smul_smul] at k
  have hi : InvariantCells G (K.topCells n) := fun g s hs =>
    ⟨K.smul_face g s hs.1,(card_image_smul g s).trans hs.2⟩
  have he : K.topCells n = ⋃ t ∈ E, faceOrbit G t := by
    refine Subset.antisymm (fun s hs => ?_) (iUnion₂_subset fun t ht =>
      faceOrbit_subset hi (hE t ht))
    obtain ⟨g,t,ht,rfl⟩ := hF s hs.1
    refine mem_iUnion₂.mpr ⟨t,Finset.mem_filter.mpr ⟨?_,g,hs⟩,g,rfl⟩
    rw [Finset.image_id]
    exact ht
  rw [he]
  exact η.cells_bijective_orbits n j E (fun t ht => (hE t ht).2) fun t ht => h K t (hE t ht).1 j

theorem total_bijective_of_orbits
    (h : ∀ (K : Complex G V), ∀ s ∈ K.faces, ∀ j : ℤ,
      Function.Bijective (η.cells (faceOrbit G s) j))
    (K : Complex G V) (j : ℤ) : Function.Bijective (η.total K j) := by
  have key : ∀ (n : ℕ) (K : Complex G V) (j : ℤ),
      Function.Bijective (η.total (K.skeleton n) j) := by
    intro n
    induction n with
    | zero =>
      intro K j
      have := H.total_empty _ j K.skeleton_zero_faces
      have := H'.total_empty _ j K.skeleton_zero_faces
      exact ⟨fun a b _ => Subsingleton.elim a b,fun b => ⟨0,Subsingleton.elim _ b⟩⟩
    | succ n ih =>
      intro K j
      obtain ⟨i,rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1,by omega⟩
      exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
        (H.bd K n i) (H.incl K n (i+1)) (H.res K n (i+1)) (H.bd K n (i+1))
        (H'.bd K n i) (H'.incl K n (i+1)) (H'.res K n (i+1)) (H'.bd K n (i+1))
        (η.cells _ i) (η.total _ (i+1)) (η.total _ (i+1)) (η.cells _ (i+1)) (η.total _ (i+1+1))
        (AddMonoidHom.ext fun x => (η.bd_comm K n i x).symm)
        (AddMonoidHom.ext fun x => (η.incl_comm K n (i+1) x).symm)
        (AddMonoidHom.ext fun x => (η.res_comm K n (i+1) x).symm)
        (AddMonoidHom.ext fun x => (η.bd_comm K n (i+1) x).symm)
        (H.exact_incl K n i) (H.exact_res K n (i+1)) (H.exact_bd K n (i+1))
        (H'.exact_incl K n i) (H'.exact_res K n (i+1)) (H'.exact_bd K n (i+1))
        (η.cells_bijective_top h K n i).2 (ih K (i+1))
        (η.cells_bijective_top h K n (i+1)) (ih K (i+1+1)).1
  obtain ⟨n,hn⟩ := K.exists_skeleton_eq
  rw [← hn]
  exact key n K j

end SkeletalTransformation

end Bost.Simplicial
