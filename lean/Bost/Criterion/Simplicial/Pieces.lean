module

public import Bost.Criterion.Simplicial.Complex
public import Bost.Criterion.Simplicial.Induction
public import Bost.Criterion.Simplicial.TriangleColimit
public import Bost.Criterion.Simplicial.Extension
public import Bost.TopSide.Cocompact

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
open scoped Classical ZeroAtInfty

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)

def support (x : E.Space) : Finset V := x.prop.2.choose.filter fun v => x.val v ≠ 0

theorem mem_support (x : E.Space) (v : V) : v ∈ support E x ↔ x.val v ≠ 0 := by
  refine Finset.mem_filter.trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra hv
  exact h (x.prop.2.choose_spec.2.1 v hv)

theorem support_nonempty (x : E.Space) : (support E x).Nonempty := by
  have hs : ∑ v ∈ support E x, x.val v = 1 :=
    (Finset.sum_filter_ne_zero _).trans x.prop.2.choose_spec.2.2
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hs
  exact zero_ne_one hs

theorem support_mem_faces (x : E.Space) : support E x ∈ E.faces :=
  E.down _ x.prop.2.choose_spec.1 _ (Finset.filter_subset _ _) (support_nonempty E x)

theorem support_smul (g : G) (x : E.Space) : support E (g • x) = (support E x).image (g • ·) := by
  ext v
  rw [mem_support,Finset.mem_image,Ambient.smul_val]
  constructor
  · exact fun h => ⟨g⁻¹ • v,(mem_support E x _).mpr h,smul_inv_smul g v⟩
  · rintro ⟨w,hw,rfl⟩
    rw [inv_smul_smul]
    exact (mem_support E x w).mp hw

theorem isLocallyClosed_support (Φ : Set (Finset V)) (hΦ : Φ.OrdConnected) :
    IsLocallyClosed {x : E.Space | support E x ∈ Φ} := by
  have hpos (u : Finset V) : IsOpen {x : E.Space | ∀ v ∈ u, 0 < x.val v} := by
    have he : {x : E.Space | ∀ v ∈ u, 0 < x.val v} = ⋂ v ∈ u, {x : E.Space | 0 < x.val v} := by
      ext x
      simp only [mem_iInter,mem_ofPred_eq]
    rw [he]
    exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (E.continuous_coordinate v)
  have hsupp (x : E.Space) (u : Finset V) : (∀ v ∈ u, 0 < x.val v) ↔ u ⊆ support E x :=
    ⟨fun h v hv => (mem_support E x v).mpr (ne_of_gt (h v hv)),fun h v hv =>
      lt_of_le_of_ne (x.prop.1 v) (Ne.symm ((mem_support E x v).mp (h hv)))⟩
  refine ⟨⋃ u ∈ Φ, {x : E.Space | ∀ v ∈ u, 0 < x.val v},
    {x : E.Space | ∃ u ∈ Φ, support E x ⊆ u},isOpen_biUnion fun u _ => hpos u,?_,?_⟩
  · refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx => ?_)
    refine ⟨{y : E.Space | ∀ v ∈ support E x, 0 < y.val v},?_,hpos _,
      (hsupp x _).mpr Subset.rfl⟩
    rintro y hy ⟨u,hu,hyu⟩
    exact hx ⟨u,hu,((hsupp y _).mp hy).trans hyu⟩
  · ext x
    constructor
    · intro hx
      exact ⟨mem_biUnion hx ((hsupp x _).mpr Subset.rfl),_,hx,Subset.rfl⟩
    · rintro ⟨ho,u,hu,hxu⟩
      obtain ⟨w,hw,hwx⟩ := mem_iUnion₂.mp ho
      exact hΦ.out hw hu ⟨(hsupp x w).mp hwx,hxu⟩

structure CellType (G : Type v) (V : Type) [Group G] [MulAction G V] where
  set : Set (Finset V)
  ordConnected : set.OrdConnected
  invariant : InvariantCells G set

def faceType (K : Complex G V) : CellType G V where
  set := K.faces
  ordConnected := ⟨fun s hs t ht u hu =>
    K.down t ht u hu.2 ((K.nonempty_face s hs).mono hu.1)⟩
  invariant := K.smul_face

def coreType (P : Set (Finset V)) : CellType G V where
  set := {s | Maximal (fun t : Finset V => ∀ g : G, t.image (g • ·) ∈ P) s}
  ordConnected := ⟨fun x hx y hy z hz => by
    have h : y ≤ x := hx.2 hy.1 (hz.1.trans hz.2)
    have k : z = x := le_antisymm (hz.2.trans h) hz.1
    rw [k]
    exact hx⟩
  invariant g s hs := by
    refine ⟨fun k => ?_,fun t ht hst => ?_⟩
    · rw [image_smul_smul]
      exact hs.1 _
    · have h : t.image (g⁻¹ • ·) ≤ s := by
        refine hs.2 (fun k => ?_) ?_
        · rw [image_smul_smul]
          exact ht _
        · have k := Finset.image_subset_image (f := fun v => g⁻¹ • v) hst
          rwa [image_inv_smul_smul] at k
      have k := Finset.image_subset_image (f := fun v => g • v) h
      rwa [image_smul_smul,mul_inv_cancel,image_one_smul] at k

theorem coreType_set {P : Set (Finset V)} (hP : InvariantCells G P) (n : ℕ)
    (hc : ∀ s ∈ P, s.card = n + 1) : (coreType (G := G) P).set = P := by
  ext s
  constructor
  · intro hs
    have h := hs.1 1
    rwa [image_one_smul] at h
  · intro hs
    refine ⟨fun g => hP g s hs,fun t ht hst => ?_⟩
    have h := ht 1
    rw [image_one_smul] at h
    exact (Finset.eq_of_subset_of_card_le hst ((hc t h).trans (hc s hs).symm).le).symm.le

theorem topCells_invariant (K : Complex G V) (n : ℕ) : InvariantCells G (K.topCells n) :=
  fun g s hs => ⟨K.smul_face g s hs.1,(card_image_smul g s).trans hs.2⟩

theorem coreType_topCells (K : Complex G V) (n : ℕ) :
    (coreType (G := G) (K.topCells n)).set = K.topCells n :=
  coreType_set (topCells_invariant K n) n fun _ hs => hs.2

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

abbrev Total := CocompactSubspace G (S × E.Space)

variable (X X' X'' : Total E (S := S)) (Φ Ψ : CellType G V)

def piece : SubMulAction G X where
  carrier := {x | support E x.val.2 ∈ Φ.set}
  smul_mem' g x hx := by
    change support E (g • x.val.2) ∈ Φ.set
    rw [support_smul]
    exact Φ.invariant g _ hx

instance piece_locallyCompact : LocallyCompactSpace (piece E X Φ) :=
  ((isLocallyClosed_support E Φ.set Φ.ordConnected).preimage
    (continuous_snd.comp continuous_subtype_val)).locallyCompactSpace

instance piece_continuousSMul : ContinuousSMul G (piece E X Φ) :=
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

instance piece_secondCountable : SecondCountableTopology (piece E X Φ) :=
  inferInstanceAs (SecondCountableTopology {x : X | support E x.val.2 ∈ Φ.set})

abbrev obj : Obj.{u} ℂ G := fn (piece E X Φ)

def pieceMap {X X' : Total E (S := S)} (h : X ≤ X') : C(piece E X Φ,piece E X' Φ) :=
  ⟨fun y => ⟨⟨y.val.val,h y.val.prop⟩,y.prop⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem pieceMap_closed {X X' : Total E (S := S)} (h : X ≤ X') :
    IsClosedEmbedding (pieceMap E Φ h) := by
  refine ⟨?_,?_⟩
  · exact IsEmbedding.of_comp (pieceMap E Φ h).continuous
      (continuous_subtype_val.comp continuous_subtype_val)
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
        IsEmbedding fun y : piece E X Φ => y.val.val)
  · have he : range (pieceMap E Φ h) =
        (fun y : piece E X' Φ => y.val.val) ⁻¹' (X.carrier) := by
      ext z
      constructor
      · rintro ⟨y,rfl⟩
        exact y.val.prop
      · intro hz
        exact ⟨⟨⟨z.val.val,hz⟩,z.prop⟩,rfl⟩
    rw [he]
    exact X.isClosed.preimage (continuous_subtype_val.comp continuous_subtype_val)

def cellMap {Φ Ψ : CellType G V} (h : Φ.set ⊆ Ψ.set) : C(piece E X Φ,piece E X Ψ) :=
  ⟨fun y => ⟨y.val,h y.prop⟩,continuous_subtype_val.subtype_mk _⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem cellMap_embedding {Φ Ψ : CellType G V} (h : Φ.set ⊆ Ψ.set) :
    IsEmbedding (cellMap E X h) :=
  IsEmbedding.of_comp (cellMap E X h).continuous continuous_subtype_val IsEmbedding.subtypeVal

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem cellMap_range {Φ Ψ : CellType G V} (h : Φ.set ⊆ Ψ.set) :
    range (cellMap E X h) = {z : piece E X Ψ | support E z.val.val.2 ∈ Φ.set} := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact y.prop
  · intro hz
    exact ⟨⟨z.val,hz⟩,rfl⟩

def restrictMap {X X' : Total E (S := S)} (h : X ≤ X') : EquivHom (obj E X' Φ) (obj E X Φ) :=
  closedRestrict (pieceMap E Φ h) (fun _ _ => rfl) (pieceMap_closed E Φ h)

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] in
theorem restrictMap_id : restrictMap E Φ (le_refl X) = EquivHom.id (obj E X Φ) :=
  EquivHom.ext fun _ => value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] in
theorem restrictMap_comp {X X' X'' : Total E (S := S)} (h : X ≤ X') (k : X' ≤ X'') :
    (restrictMap E Φ k).comp (restrictMap E Φ h) = restrictMap E Φ (h.trans k) :=
  EquivHom.ext fun _ => value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)

instance total_nonempty : Nonempty (Total (G := G) E (S := S)) :=
  ⟨⟨∅,fun _ _ h => h,isClosed_empty,⟨∅,isCompact_empty,empty_subset _⟩⟩⟩

def system : InverseSystem (Total (G := G) E (S := S)) (Stabilized.{u,v} (G := G)) where
  obj X := stab.obj (obj E X Φ)
  map _ _ h := stab.map (ofHom (restrictMap E Φ h))
  map_self X := (congrArg (fun f => stab.map (ofHom f)) (restrictMap_id E X Φ)).trans (stab.map_id _)
  map_comp _ _ _ h k := by
    rw [← Functor.map_comp,← ofHom_comp,restrictMap_comp]

def restriction {Φ Ψ : CellType G V} (h : Φ.set ⊆ Ψ.set)
    (hc : ∀ X : Total E (S := S), IsClosedEmbedding (cellMap E X h)) :
    InverseSystem.Hom (system E (S := S) Ψ) (system E (S := S) Φ) where
  app X := stab.map (ofHom (closedRestrict (cellMap E X h) (fun _ _ => rfl) (hc X)))
  naturality X X' k := by
    change stab.map _ ≫ stab.map _ = stab.map _ ≫ stab.map _
    rw [← Functor.map_comp,← Functor.map_comp,← ofHom_comp,← ofHom_comp]
    apply congrArg (fun f => stab.map (ofHom f))
    exact EquivHom.ext fun _ => value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] in
theorem restrict_openExtend {X X' : Total E (S := S)} (k : X ≤ X') {Φ Ψ : CellType G V}
    (h : Φ.set ⊆ Ψ.set) (ho : IsOpenEmbedding (cellMap E X h))
    (ho' : IsOpenEmbedding (cellMap E X' h)) :
    (openExtend (cellMap E X' h) (fun _ _ => rfl) ho').comp (restrictMap E Ψ k) =
      (restrictMap E Φ k).comp (openExtend (cellMap E X h) (fun _ _ => rfl) ho) := by
  refine EquivHom.ext fun a => value_injective (extendFunction_ext (cellMap E X h) (fun y => ?_)
    fun z hz => ?_)
  · change value ((openExtend (cellMap E X' h) (fun _ _ => rfl) ho').toHom a)
        (cellMap E X' h (pieceMap E Φ k y)) =
      value ((openExtend (cellMap E X h) (fun _ _ => rfl) ho).toHom
        ((restrictMap E Φ k).toHom a)) (cellMap E X h y)
    exact (openExtend_value (G := G) (cellMap E X' h) (fun _ _ => rfl) ho' a
      (pieceMap E Φ k y)).trans (openExtend_value (G := G) (cellMap E X h) (fun _ _ => rfl) ho
        ((restrictMap E Φ k).toHom a) y).symm
  · change value ((openExtend (cellMap E X' h) (fun _ _ => rfl) ho').toHom a)
        (pieceMap E Ψ k z) =
      value ((openExtend (cellMap E X h) (fun _ _ => rfl) ho).toHom
        ((restrictMap E Φ k).toHom a)) z
    refine Eq.trans ?_ (openExtend_value_notMem (G := G) (cellMap E X h) (fun _ _ => rfl) ho
      ((restrictMap E Φ k).toHom a) z hz).symm
    refine openExtend_value_notMem (G := G) (cellMap E X' h) (fun _ _ => rfl) ho' a
      (pieceMap E Ψ k z) fun hm => hz ?_
    rw [cellMap_range] at hm ⊢
    exact hm

def extension {Φ Ψ : CellType G V} (h : Φ.set ⊆ Ψ.set)
    (ho : ∀ X : Total E (S := S), IsOpenEmbedding (cellMap E X h)) :
    InverseSystem.Hom (system E (S := S) Φ) (system E (S := S) Ψ) where
  app X := stab.map (ofHom (openExtend (cellMap E X h) (fun _ _ => rfl) (ho X)))
  naturality X X' k := by
    change stab.map _ ≫ stab.map _ = stab.map _ ≫ stab.map _
    rw [← Functor.map_comp,← Functor.map_comp,← ofHom_comp,← ofHom_comp]
    exact congrArg (fun f => stab.map (ofHom f)) (restrict_openExtend E k h (ho X) (ho X')).symm

end Bost.Simplicial
