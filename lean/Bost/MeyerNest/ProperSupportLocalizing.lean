module

public import Bost.Amenable.ProperOrbitBands
public import Bost.Amenable.ProperSupportDirectSum
public import Bost.Amenable.ProperSupportRetraction
public import Bost.MeyerNest.CompactStageResolution
public import Bost.MeyerNest.LocalizingRetract
public import Bost.MeyerNest.TensorCompactLocalizing

@[expose] public noncomputable section

open Set Topology CategoryTheory Limits Pretriangulated
open scoped Classical ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.KK.Factorization Bost.KK.Proper Bost.LieQuotient
open Bost.MeyerNest Bost.Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (P : ProperSupportedObject.{max u v,v} G)

set_option hygiene false in
local notation "A" => Obj.{max u v} ℂ G
set_option hygiene false in
local notation "Σ" => (KK.suspension : A ⥤ A)
local notation "C" => Stable.Stab Σ
local notation "j" => Stable.incl Σ 0
local notation "X" => P.space

local instance : Pretriangulated C := (KKCone.coneClass (𝕜:=ℂ) (G:=G)).pretriangulated

set_option hygiene false in
local notation "L" => (localizingClosure (compactInducedComplex.{u,v} (G:=G)) : ObjectProperty C)

private theorem hL : IsLocalizing (L : ObjectProperty C) := isLocalizing_localizingClosure _

private theorem prodObj_mem {B D : A} (hB : L ((j).obj B)) (hD : L ((j).obj D)) :
    L ((j).obj (prodObj B D)) := by
  let T : Bool → C := fun k => if k then (j).obj D else (j).obj B
  let f : ∀ k, T k ⟶ (j).obj (prodObj B D)
    | false => (j).map (ofHom (prodInl B D))
    | true => (j).map (ofHom (prodInr B D))
  let r := Sigma.desc f
  let s : (j).obj (prodObj B D) ⟶ ∐ T :=
    (j).map (ofHom (prodFst B D)) ≫ Sigma.ι T false +
      (j).map (ofHom (prodSnd B D)) ≫ Sigma.ι T true
  have hs : s ≫ r = 𝟙 ((j).obj (prodObj B D)) := by
    simp only [s,r,Preadditive.add_comp,Category.assoc,Sigma.ι_comp_desc]
    change (j).map (ofHom (prodFst B D)) ≫ (j).map (ofHom (prodInl B D)) +
      (j).map (ofHom (prodSnd B D)) ≫ (j).map (ofHom (prodInr B D)) = _
    rw [← (j).map_comp,← (j).map_comp,← (j).map_add,prod_sum,(j).map_id]
  apply hL.prop_retract s r hs
  apply hL.sigma T
  intro k
  cases k
  · exact hB
  · exact hD

private theorem slice_mem {x : X} (s : ProperSliceAt (G:=G) x) (R : SubMulAction G X)
    (hR : IsOpen (R : Set X)) (h : (R : Set X) ⊆ s.neighborhood) :
    L ((j).obj (P.supportObject R)) := by
  obtain ⟨K,hK,B,⟨e⟩⟩ := P.support_isInduced_of_slice s R hR h
  let : IsClosed (K : Set G) := hK.isClosed
  exact le_localizingClosure compactInducedComplex.{u,v} _ ⟨K,hK,B,⟨(j).mapIso e.symm⟩⟩

private theorem combinedSupport_mem {R S T : SubMulAction G X} (d : Division R S T)
    (hR : IsOpen (R : Set X)) (hS : IsOpen (S : Set X)) (hT : IsOpen (T : Set X))
    (hs : L ((j).obj (P.supportObject S))) (ht : L ((j).obj (P.supportObject T)))
    (hi : L ((j).obj (P.supportObject (S ⊓ T)))) : L ((j).obj (P.supportObject R)) := by
  let f := P.supportCommon S T
  let W := KKCone.tri f
  let Tr := Stable.basicTri Σ W 0
  have hW : W ∈ (KKCone.coneClass (𝕜:=ℂ) (G:=G)).mem :=
    ⟨W,⟨_,_,f,rfl⟩,⟨Stable.CTri.Iso.refl W⟩⟩
  have hd : Tr ∈ distTriang C := (KKCone.coneClass (𝕜:=ℂ) (G:=G)).mem_distTriang W hW 0
  have h₁ : L Tr.obj₁ := (atZero_susp L hL _).mpr (prodObj_mem hs ht)
  have h₃ : L Tr.obj₃ := hi
  have hc : L ((j).obj (KKCone.obj f)) := hL.ext₂ Tr hd h₁ h₃
  let i := (j).map (ofHom (P.supportToCone d hS hT))
  let r := (j).map (ofHom (P.supportFromCone d))
  have hir : i ≫ r = 𝟙 _ := by
    rw [← (j).map_comp,P.supportIdentity d hR hS hT,(j).map_id]
  exact (atZero_susp L hL _).mp (hL.prop_retract i r hir hc)

private theorem emptySupport_mem (R : SubMulAction G X) (hR : ∀ x : X, x∉R) :
    L ((j).obj (P.supportObject R)) := by
  apply hL.prop_zero
  apply (j).map_isZero
  rw [IsZero.iff_id_eq_zero,← ofHom_id,← ofHom_zero]
  apply congrArg ofHom
  apply EquivHom.ext
  intro a
  apply Subtype.ext
  apply P.pointQuot_ext
  intro x
  change P.pointQuot x a.val = P.pointQuot x 0
  rw [map_zero]
  exact P.pointQuot_eq_zero_of_supportIdeal R a.prop x (hR x)

private theorem finiteSupport_mem (F : Finset P.SlicePatch) (R : SubMulAction G X)
    (hR : IsOpen (R : Set X)) (hcov : ∀ x∈R, ∃ p∈F, 1/2<p.value x) :
    L ((j).obj (P.supportObject R)) := by
  induction F using Finset.induction_on generalizing R with
  | empty =>
    apply P.emptySupport_mem R
    intro x hx
    obtain ⟨p,hp,_⟩ := hcov x hx
    exact Finset.notMem_empty p hp
  | insert p F _ ih =>
    have hs := p.above_open R hR
    have ht := p.below_open R hR
    apply P.combinedSupport_mem (p.division R) hR hs ht
    · exact P.slice_mem p.slice _ hs (p.above_subset R)
    · apply ih _ ht
      intro y hy
      obtain ⟨q,hq,hval⟩ := hcov y hy.1
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact (lt_asymm hy.2 hval).elim
      · exact ⟨q,hq,hval⟩
    · exact P.slice_mem p.slice _ (hs.inter ht) (fun _ hx => p.above_subset R hx.1)

private theorem compactOrbitSupport_mem (R : SubMulAction G X) (hR : IsOpen (R : Set X))
    {K : Set P.orbitSpace} (hK : IsCompact K) (he : ∀ x∈R, P.orbitMap x∈K) :
    L ((j).obj (P.supportObject R)) := by
  obtain ⟨F,hF⟩ := P.orbitCompact_finite_sliceCover K hK
  exact P.finiteSupport_mem F R hR (fun x hx => hF x (he x hx))

private theorem disjointSupport_mem {ι : Type} [Countable ι] (U : ι → SubMulAction G X)
    (hd : PairwiseDisjoint (univ : Set ι) (fun i => (U i : Set X))) (hU : ∀ i, IsOpen (U i : Set X))
    (hz : ∀ i, L ((j).obj (P.supportObject (U i)))) :
    L ((j).obj (P.supportObject (P.unionSupport U))) := by
  let Y (i : ι) := P.supportObject (U i)
  have h := atZero_coproduct L hL Y hz
  let e : Coproduct.obj Y ≅ ∐ Y :=
    (Coproduct.isColimit Y).coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor Y))
  exact hL.prop_of_iso ((j).mapIso (e.symm ≪≫ (P.supportPiecesIso U hd hU).symm)) h

theorem compactInducedLocalizing : L ((j).obj P.obj) := by
  have he (i : ℕ) : L ((j).obj (P.supportObject (P.evenBands i))) :=
    P.compactOrbitSupport_mem _ (P.evenBands_open i) (P.exhaustion.shiftr.isCompact (2*i+2))
      (fun _ hx => P.orbitBand_subset (2*i) hx)
  have ho (i : ℕ) : L ((j).obj (P.supportObject (P.oddBands i))) :=
    P.compactOrbitSupport_mem _ (P.oddBands_open i) (P.exhaustion.shiftr.isCompact (2*i+1+2))
      (fun _ hx => P.orbitBand_subset (2*i+1) hx)
  have hi (i : ℕ) : L ((j).obj (P.supportObject (P.overlapBands i))) :=
    P.compactOrbitSupport_mem _ (P.overlapBands_open i) (P.exhaustion.shiftr.isCompact (2*i+2))
      (fun _ hx => P.orbitBand_subset (2*i) hx.1)
  have hE := P.disjointSupport_mem _ P.evenBands_disjoint P.evenBands_open he
  have hO := P.disjointSupport_mem _ P.oddBands_disjoint P.oddBands_open ho
  have hI := P.disjointSupport_mem _ P.overlapBands_disjoint P.overlapBands_open hi
  rw [P.overlapBands_union] at hI
  obtain ⟨d⟩ := P.nonempty_bandsDivision
  have h := P.combinedSupport_mem d isOpen_univ P.evenSupport_open P.oddSupport_open hE hO hI
  exact hL.prop_of_iso ((j).mapIso P.topSupportIso) h

theorem all_mem_of_unit_retract (b : Obj.unit ⟶ P.obj) (a : P.obj ⟶ Obj.unit)
    (h : b ≫ a = 𝟙 Obj.unit) (N : A) : L ((j).obj N) := by
  have hUnit : L ((j).obj (Obj.unit : A)) :=
    hL.prop_retract ((j).map b) ((j).map a) (by rw [← (j).map_comp,h,(j).map_id]) P.compactInducedLocalizing
  have hTensor := compactInducedLocalizing_tensor N (Obj.unit : A) hUnit
  exact hL.prop_of_iso ((j).mapIso (tensorRightUnitIso N)) hTensor

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
