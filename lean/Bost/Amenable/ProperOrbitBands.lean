module

public import Bost.Amenable.ProperSupportSliceCover
public import Bost.Amenable.ProperSupportPieces
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.PartitionOfUnity

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty Classical

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.Statement Bost.KK.Proper
open MeyerNest.Loop MeyerNest.KKCone Factorization unitInterval

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (P : ProperSupportedObject.{max u v,v} G)

local notation "X" => P.space

abbrev orbitSpace := Quotient (MulAction.orbitRel G X)

def orbitMap (x : X) : P.orbitSpace := Quotient.mk _ x

instance : LocallyCompactSpace P.orbitSpace :=
  MulAction.isOpenQuotientMap_quotientMk.locallyCompactSpace

instance : SecondCountableTopology P.orbitSpace :=
  MulAction.isOpenQuotientMap_quotientMk.secondCountableTopology

theorem orbitMap_continuous : Continuous P.orbitMap := continuous_quotient_mk'

theorem orbitMap_smul (g : G) (x : X) : P.orbitMap (g • x)=P.orbitMap x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit x g))

def orbitPreimage (U : Set P.orbitSpace) : SubMulAction G X where
  carrier := P.orbitMap ⁻¹' U
  smul_mem' g x hx := by
    change P.orbitMap (g • x)∈U
    rw [P.orbitMap_smul]
    exact hx

theorem orbitPreimage_open {U : Set P.orbitSpace} (hU : IsOpen U) :
    IsOpen (P.orbitPreimage U : Set X) :=
  hU.preimage P.orbitMap_continuous

def exhaustion : CompactExhaustion P.orbitSpace := CompactExhaustion.choice _

def orbitBand (n : ℕ) : Set P.orbitSpace :=
  interior (P.exhaustion.shiftr (n+2)) \ P.exhaustion.shiftr n

theorem orbitBand_open (n : ℕ) : IsOpen (P.orbitBand n) :=
  isOpen_interior.sdiff (P.exhaustion.shiftr.isCompact n).isClosed

theorem orbitBand_subset (n : ℕ) : P.orbitBand n ⊆ P.exhaustion.shiftr (n+2) :=
  fun _ hx => interior_subset hx.1

theorem orbitBand_disjoint (i j : ℕ) (h : i+2≤j) :
    Disjoint (P.orbitBand i) (P.orbitBand j) := by
  apply disjoint_left.mpr
  intro x hi hj
  exact hj.2 ((P.exhaustion.shiftr.subset h) (P.orbitBand_subset i hi))

theorem orbitBand_cover (q : P.orbitSpace) : ∃ n, q∈P.orbitBand n := by
  let K := P.exhaustion
  refine ⟨K.find q,?_⟩
  constructor
  · have h : q∈K.shiftr (K.find q+1) := K.mem_find q
    exact K.shiftr.subset_interior_succ _ h
  · intro hx
    have h := K.shiftr.mem_iff_find_le.mp hx
    rw [CompactExhaustion.find_shiftr] at h
    omega

def evenBands (i : ℕ) : SubMulAction G X := P.orbitPreimage (P.orbitBand (2*i))

def oddBands (i : ℕ) : SubMulAction G X := P.orbitPreimage (P.orbitBand (2*i+1))

theorem evenBands_open (i : ℕ) : IsOpen (P.evenBands i : Set X) :=
  P.orbitPreimage_open (P.orbitBand_open _)

theorem oddBands_open (i : ℕ) : IsOpen (P.oddBands i : Set X) :=
  P.orbitPreimage_open (P.orbitBand_open _)

theorem evenBands_disjoint : PairwiseDisjoint (univ:Set ℕ) (fun i => (P.evenBands i : Set X)) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne h with hlt|hgt
  · exact disjoint_left.mp (P.orbitBand_disjoint (2*i) (2*j) (by omega)) hi hj
  · exact disjoint_left.mp (P.orbitBand_disjoint (2*j) (2*i) (by omega)) hj hi

theorem oddBands_disjoint : PairwiseDisjoint (univ:Set ℕ) (fun i => (P.oddBands i : Set X)) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne h with hlt|hgt
  · exact disjoint_left.mp (P.orbitBand_disjoint (2*i+1) (2*j+1) (by omega)) hi hj
  · exact disjoint_left.mp (P.orbitBand_disjoint (2*j+1) (2*i+1) (by omega)) hj hi

abbrev evenSupport := P.unionSupport P.evenBands

abbrev oddSupport := P.unionSupport P.oddBands

theorem evenSupport_open : IsOpen (P.evenSupport : Set X) :=
  P.unionSupport_open _ P.evenBands_open

theorem oddSupport_open : IsOpen (P.oddSupport : Set X) :=
  P.unionSupport_open _ P.oddBands_open

theorem bands_cover (x : X) : x∈P.evenSupport ∨ x∈P.oddSupport := by
  obtain ⟨n,hn⟩ := P.orbitBand_cover (P.orbitMap x)
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · left
    apply mem_iUnion.mpr
    refine ⟨n/2,?_⟩
    change P.orbitMap x∈P.orbitBand (2*(n/2))
    rw [show 2*(n/2)=n by omega]
    exact hn
  · right
    apply mem_iUnion.mpr
    refine ⟨n/2,?_⟩
    change P.orbitMap x∈P.orbitBand (2*(n/2)+1)
    rw [show 2*(n/2)+1=n by omega]
    exact hn

def overlapBands (i : ℕ) : SubMulAction G X := P.evenBands i ⊓ P.oddSupport

theorem overlapBands_open (i : ℕ) : IsOpen (P.overlapBands i : Set X) :=
  (P.evenBands_open i).inter P.oddSupport_open

theorem overlapBands_disjoint : PairwiseDisjoint (univ:Set ℕ) (fun i => (P.overlapBands i : Set X)) := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro x hxi hxj
  exact disjoint_left.mp (P.evenBands_disjoint hi hj hij) hxi.1 hxj.1

theorem overlapBands_union : P.unionSupport P.overlapBands=P.evenSupport ⊓ P.oddSupport := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨mem_iUnion.mpr ⟨i,hi.1⟩,hi.2⟩
  · rintro ⟨he,ho⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨i,hi,ho⟩


def orbitEven : Set P.orbitSpace := ⋃ i, P.orbitBand (2*i)

def orbitOdd : Set P.orbitSpace := ⋃ i, P.orbitBand (2*i+1)

theorem orbitEven_open : IsOpen P.orbitEven := isOpen_iUnion (fun _ => P.orbitBand_open _)

theorem orbitOdd_open : IsOpen P.orbitOdd := isOpen_iUnion (fun _ => P.orbitBand_open _)

theorem orbitEvenOdd_cover (q : P.orbitSpace) : q∈P.orbitEven ∨ q∈P.orbitOdd := by
  refine Quotient.inductionOn q fun x => ?_
  rcases P.bands_cover x with h|h
  · left
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hi⟩
  · right
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hi⟩

theorem nonempty_bandsDivision :
    Nonempty (Division (⊤ : SubMulAction G X) P.evenSupport P.oddSupport) := by
  have hd : Disjoint P.orbitEvenᶜ P.orbitOddᶜ :=
    disjoint_left.mpr fun q he ho => (P.orbitEvenOdd_cover q).elim he ho
  obtain ⟨f,hf0,hf1,hf⟩ := exists_continuous_zero_one_of_isClosed
    P.orbitEven_open.isClosed_compl P.orbitOdd_open.isClosed_compl hd
  let τ : C(P.orbitSpace,I) := ⟨fun q => ⟨f q,hf q⟩,f.continuous.subtype_mk _⟩
  refine ⟨⟨le_top,le_top,τ.comp ⟨P.orbitMap,P.orbitMap_continuous⟩,?_,?_,?_⟩⟩
  · intro g x
    change τ (P.orbitMap (g • x))=τ (P.orbitMap x)
    rw [P.orbitMap_smul]
  · intro y _ hy
    apply Subtype.ext
    apply hf0
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact hy (mem_iUnion.mpr ⟨i,hi⟩)
  · intro y _ hy
    apply Subtype.ext
    apply hf1
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact hy (mem_iUnion.mpr ⟨i,hi⟩)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem orbitCompact_finite_sliceCover (K : Set P.orbitSpace) (hK : IsCompact K) :
    ∃ F : Finset P.SlicePatch, ∀ x, P.orbitMap x∈K → ∃ p∈F, 1/2<p.value x := by
  let U (p : P.SlicePatch) := P.orbitMap '' {x | 1/2<p.value x}
  have hU (p : P.SlicePatch) : IsOpen (U p) :=
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (isOpen_lt continuous_const p.value.continuous)
  have hc : K⊆⋃ p,U p := by
    intro q _
    refine Quotient.inductionOn q fun x => ?_
    obtain ⟨p,hp⟩ := P.slicePatch_at x
    exact mem_iUnion.mpr ⟨p,x,show 1/2<p.value x from by rw [hp]; norm_num,rfl⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U hU hc
  refine ⟨F,fun x hx => ?_⟩
  obtain ⟨p,hp,x',hx',he⟩ := mem_iUnion₂.mp (hF hx)
  refine ⟨p,hp,?_⟩
  obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he.symm)
  rw [show x=g • x' from hg.symm,p.invariant]
  exact hx'

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
