module

public import Bost.Criterion.Simplicial.Pieces
public import Bost.Criterion.Simplicial.Cofinal
public import Bost.Criterion.Simplicial.Skeleton

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
open scoped Classical ZeroAtInfty

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {s : Finset V} (hs : s ∈ E.faces)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] in
theorem support_openSimplex {t : Finset V} {x : E.Space} (hx : x ∈ E.openSimplex t) :
    support E x = t :=
  Finset.ext fun v => (mem_support E x v).trans
    ⟨fun h => (hx v).mp (lt_of_le_of_ne (x.prop.1 v) (Ne.symm h)),fun h => ne_of_gt ((hx v).mpr h)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace V] [DiscreteTopology V] [Countable V] [ContinuousSMul G V] in
include hs in
theorem core_faceOrbit :
    (coreType (G := G) (faceOrbit G s)).set = faceOrbit G s := by
  have h := (E.nonempty_face s hs).card_pos
  refine coreType_set (invariant_faceOrbit s) (s.card - 1) ?_
  rintro _ ⟨g,rfl⟩
  exact (card_image_smul g s).trans (by omega)

variable (S) in
abbrev CellIndexSet := CocompactSubspace (faceStabilizer G s) S

variable (L : CellIndexSet (G := G) S (s := s))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [Countable V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem cellSet_support {w : S × E.Space} (h : w ∈ E.cellSet s L) :
    support E w.2 ∈ faceOrbit G s := by
  obtain ⟨g,h2,_⟩ := h
  exact ⟨g,(support_openSimplex E h2).symm⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [Countable V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ProperSMul G S] in
include hs in
theorem cellSet_closed_in {w : S × E.Space} (hw : support E w.2 ∈ faceOrbit G s)
    (hn : w ∉ E.cellSet s L) : ∃ U : Set (S × E.Space), IsOpen U ∧ w ∈ U ∧
      ∀ w' ∈ U, w' ∉ E.cellSet s L := by
  obtain ⟨g,hg⟩ := hw
  have hg' : support E w.2 = s.image (g • ·) := hg.symm
  have hm : g⁻¹ • w.1 ∉ L := by
    intro h
    refine hn ⟨g,fun v => ?_,h⟩
    rw [← hg',mem_support]
    exact ⟨ne_of_gt,fun k => lt_of_le_of_ne (w.2.prop.1 v) (Ne.symm k)⟩
  refine ⟨{w' | (∀ v ∈ s.image (g • ·), 0 < w'.2.val v) ∧ g⁻¹ • w'.1 ∉ L},?_,
    ⟨fun v hv => ?_,hm⟩,?_⟩
  · have h1 : IsOpen {w' : S × E.Space | ∀ v ∈ s.image (g • ·), 0 < w'.2.val v} := by
      have he : {w' : S × E.Space | ∀ v ∈ s.image (g • ·), 0 < w'.2.val v} =
          ⋂ v ∈ s.image (g • ·), {w' : S × E.Space | 0 < w'.2.val v} := by
        ext w'
        simp only [mem_iInter,mem_ofPred_eq]
      rw [he]
      exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const
        ((E.continuous_coordinate v).comp continuous_snd)
    exact h1.inter (L.isClosed.isOpen_compl.preimage (continuous_fst.const_smul g⁻¹))
  · rw [← hg',mem_support] at hv
    exact lt_of_le_of_ne (w.2.prop.1 v) (Ne.symm hv)
  · rintro w' ⟨hp,hq⟩ ⟨g',h2,h1⟩
    have hsub : s.image (g • ·) ⊆ s.image (g' • ·) := fun v hv => (h2 v).mp (hp v hv)
    have he := Finset.eq_of_subset_of_card_le hsub
      ((card_image_smul g' s).trans (card_image_smul g s).symm).le
    have hu : g⁻¹ * g' ∈ faceStabilizer G s := (E.image_eq_iff hs g g').mp he
    apply hq
    have k : g⁻¹ • w'.1 = (⟨_,hu⟩ : faceStabilizer G s) • g'⁻¹ • w'.1 := by
      change _ = (g⁻¹ * g') • g'⁻¹ • w'.1
      rw [mul_smul,smul_inv_smul]
    rw [k]
    exact L.smul_mem _ h1

include hs in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [Countable V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ProperSMul G S] in
theorem cellSet_locallyClosed :
    IsLocallyClosed (E.cellSet s L : Set (S × E.Space)) := by
  have hc := core_faceOrbit E hs
  have h := (isLocallyClosed_support E _ (coreType (G := G) (faceOrbit G s)).ordConnected).preimage
    (continuous_snd : Continuous (Prod.snd : S × E.Space → E.Space))
  rw [hc] at h
  have he : (E.cellSet s L : Set (S × E.Space)) =
      closure (E.cellSet s L : Set (S × E.Space)) ∩
        Prod.snd ⁻¹' {x : E.Space | support E x ∈ faceOrbit G s} := by
    refine Subset.antisymm (fun w hw => ⟨subset_closure hw,cellSet_support E L hw⟩)
      fun w ⟨hw,ho⟩ => ?_
    by_contra hn
    obtain ⟨U,hU,hwU,hd⟩ := cellSet_closed_in E hs L ho hn
    obtain ⟨w',hw'U,hw'⟩ := mem_closure_iff.mp hw U hU hwU
    exact hd w' hw'U hw'
  rw [he]
  exact isClosed_closure.isLocallyClosed.inter h

abbrev CellSpace := E.cellSet s L

instance cellSpace_locallyCompact : LocallyCompactSpace (CellSpace E L) := by
  by_cases hs : s ∈ E.faces
  · exact (cellSet_locallyClosed E hs L).locallyCompactSpace
  · have he : (E.cellSet s L : Set (S × E.Space)) = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => hs ?_
      obtain ⟨g,h2,_⟩ := hw
      have h := support_mem_faces E w.2
      rw [support_openSimplex E h2] at h
      have k := E.smul_face g⁻¹ _ h
      rwa [image_inv_smul_smul] at k
    have h : IsLocallyClosed (E.cellSet s L : Set (S × E.Space)) := he ▸ isClosed_empty.isLocallyClosed
    exact h.locallyCompactSpace

instance cellSpace_continuousSMul : ContinuousSMul G (CellSpace E L) :=
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

instance cellSpace_secondCountable : SecondCountableTopology (CellSpace E L) :=
  inferInstanceAs (SecondCountableTopology {w : S × E.Space | w ∈ E.cellSet s L})

variable (S) in
abbrev cellObj (L : CellIndexSet (G := G) S (s := s)) : Obj.{u} ℂ G :=
  fn (CellSpace E L)

def cellInclusionMap {L L' : CellIndexSet (G := G) S (s := s)} (h : L ≤ L') :
    C(CellSpace E L,CellSpace E L') :=
  ⟨fun w => ⟨w.val,w.prop.imp fun _ k => ⟨k.1,h k.2⟩⟩,continuous_subtype_val.subtype_mk _⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [Countable V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ProperSMul G S] in
include hs in
theorem cellSpace_inclusion_closed {L L' : CellIndexSet (G := G) S (s := s)} (h : L ≤ L') :
    IsClosedEmbedding (cellInclusionMap E h) := by
  refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal,?_⟩
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun w hw => ?_)
  have hn : w.val ∉ E.cellSet s L := fun k => hw ⟨⟨w.val,k⟩,rfl⟩
  obtain ⟨U,hU,hwU,hd⟩ := cellSet_closed_in E hs L (cellSet_support E L' w.prop) hn
  refine ⟨Subtype.val ⁻¹' U,?_,hU.preimage continuous_subtype_val,hwU⟩
  rintro w' hw' ⟨y,hy⟩
  exact hd w'.val hw' (by rw [← congrArg Subtype.val hy]; exact y.prop)

def cellRestriction {L L' : CellIndexSet (G := G) S (s := s)} (h : L ≤ L') :
    EquivHom (cellObj E S L') (cellObj E S L) :=
  closedRestrict (G := G) (cellInclusionMap E h) (fun _ _ => Subtype.ext rfl)
    (cellSpace_inclusion_closed E hs h)

def cellSystem : InverseSystem (CellIndexSet (G := G) S (s := s))
    (Stabilized.{u,v} (G := G)) where
  obj L := stab.obj (cellObj E S L)
  map _ _ h := stab.map (ofHom (cellRestriction E hs h))
  map_self L := by
    have h : cellRestriction E hs (le_refl L) = EquivHom.id (cellObj E S L) :=
      EquivHom.ext fun _ => value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    exact (congrArg (fun f => stab.map (ofHom f)) h).trans (stab.map_id _)
  map_comp L L' L'' h k := by
    refine (stab.map_comp _ _).symm.trans (congrArg stab.map ?_)
    rw [← ofHom_comp]
    exact congrArg ofHom (EquivHom.ext fun _ =>
      value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))

local notation "Φ" => coreType (G := G) (faceOrbit G s)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
include hs in
theorem piece_support {X : Total E (S := S)} (z : piece E X Φ) :
    support E z.val.val.2 ∈ faceOrbit G s := by
  have h : support E z.val.val.2 ∈ (coreType (G := G) (faceOrbit G s)).set := z.prop
  rwa [core_faceOrbit E hs] at h

omit [IsTopologicalGroup G] [ContinuousSMul G S] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Countable V] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S] in
theorem toCell_closed {X : Total E (S := S)} {L : CellIndexSet (G := G) S (s := s)}
    (h : ∀ z : piece E X Φ, z.val.val ∈ E.cellSet s L) :
    IsClosedEmbedding (fun z : piece E X Φ => (⟨z.val.val,h z⟩ : CellSpace E L)) := by
  refine ⟨IsEmbedding.of_comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val
    (show IsEmbedding (fun z : piece E X Φ => z.val.val) from
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal),?_⟩
  have he : range (fun z : piece E X Φ => (⟨z.val.val,h z⟩ : CellSpace E L)) =
      (fun w : CellSpace E L => w.val) ⁻¹' X.carrier := by
    ext w
    constructor
    · rintro ⟨z,rfl⟩
      exact z.val.prop
    · intro hw
      refine ⟨⟨⟨w.val,hw⟩,?_⟩,rfl⟩
      change support E w.val.2 ∈ (coreType (G := G) (faceOrbit G s)).set
      have k := (E.nonempty_face s)
      obtain ⟨g,h2,_⟩ := w.prop
      have hsup := support_openSimplex E h2
      refine ⟨fun a => ?_,fun t ht hst => ?_⟩
      · rw [hsup,image_smul_smul]
        exact ⟨a * g,rfl⟩
      · obtain ⟨b,hb⟩ := ht 1
        rw [image_one_smul] at hb
        refine (Finset.eq_of_subset_of_card_le hst ?_).symm.le
        rw [← hb,hsup,card_image_smul,card_image_smul]
  rw [he]
  exact X.isClosed.preimage continuous_subtype_val

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Countable V] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S] in
include hs in
theorem toPiece_closed {X : Total E (S := S)} {L : CellIndexSet (G := G) S (s := s)}
    (h : ∀ w : CellSpace E L, w.val ∈ X)
    (k : ∀ w : CellSpace E L, support E w.val.2 ∈ (coreType (G := G) (faceOrbit G s)).set) :
    IsClosedEmbedding (fun w : CellSpace E L =>
      (⟨⟨w.val,h w⟩,k w⟩ : piece E X Φ)) := by
  refine ⟨IsEmbedding.of_comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)
    (continuous_subtype_val.comp continuous_subtype_val) IsEmbedding.subtypeVal,?_⟩
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun z hz => ?_)
  have hn : z.val.val ∉ E.cellSet s L := fun c => hz ⟨⟨z.val.val,c⟩,rfl⟩
  obtain ⟨U,hU,hzU,hd⟩ := cellSet_closed_in E hs L (piece_support E hs z) hn
  refine ⟨(fun z : piece E X Φ => z.val.val) ⁻¹' U,?_,
    hU.preimage (continuous_subtype_val.comp continuous_subtype_val),hzU⟩
  rintro z' hz' ⟨y,hy⟩
  refine hd z'.val.val hz' ?_
  have e : y.val = z'.val.val := congrArg (fun q : piece E X Φ => q.val.val) hy
  rw [← e]
  exact y.prop

end Bost.Simplicial
