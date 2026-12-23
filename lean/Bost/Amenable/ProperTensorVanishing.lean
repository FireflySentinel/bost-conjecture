module

public import Bost.Amenable.ProperOrbitBands
public import Bost.Amenable.ProperSupportDirectSum
public import Bost.Amenable.ProperSupportRetraction
public import Bost.KK.Proper.TensorCoproduct
public import Bost.KK.InductionTensorFlip
public import Bost.KK.InductionTensorIso
public import Bost.KK.Proper.TensorCone
public import Bost.KK.External.CategoryComposition
public import Bost.KK.Proper.TensorProduct
public import Bost.MeyerNest.WeaklyContractible

@[expose] public noncomputable section

open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.KK.Proper Bost.Statement Bost.LieQuotient Bost.MeyerNest
open Bost.KK.External Bost.KK.Factorization

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (P : ProperSupportedObject.{max u v,v} G) (N : Obj.{max u v} ℂ G)

local notation "X" => P.space
local notation "W" => fun R => Obj.tensor (P.supportObject R) N

private def tensorProperIso {A B : Obj.{max u v} ℂ G} (e : A ≅ B) :
    A.tensor N ≅ B.tensor N where
  hom := tensorClassMap N e.hom
  inv := tensorClassMap N e.inv
  hom_inv_id := by rw [← tensorClassMap_comp,e.hom_inv_id,tensorClassMap_id]
  inv_hom_id := by rw [← tensorClassMap_comp,e.inv_hom_id,tensorClassMap_id]

theorem sliceTensor_isZero (hN : WeaklyContractible N) {x : X}
    (s : ProperSliceAt (G:=G) x) (R : SubMulAction G X) (hR : IsOpen (R : Set X))
    (h : (R : Set X) ⊆ s.neighborhood) : IsZero (W R) := by
  obtain ⟨K,hK,B,hB⟩ := P.support_isInduced_of_slice s R hR h
  let : IsClosed (K : Set G) := hK.isClosed
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  obtain ⟨e⟩ := hB
  let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  have : IsHaarMeasure μ := inferInstanceAs (IsHaarMeasure (Measure.haarMeasure (⊤ : PositiveCompacts K)))
  have hZ := inducedTensor_isZero K N B hK μ (hN.isZero K hK)
  exact hZ.of_iso ((tensorProperIso N e) ≪≫ tensorFlipIso (B.ind K) N)

theorem combinedSupportTensor_isZero {R S T : SubMulAction G X} (d : Division R S T)
    (hR : IsOpen (R : Set X)) (hS : IsOpen (S : Set X)) (hT : IsOpen (T : Set X))
    (hs : IsZero (W S)) (ht : IsZero (W T)) (hi : IsZero (W (S ⊓ T))) :
    IsZero (W R) := by
  have hp := tensorProd_isZero (P.supportObject S) (P.supportObject T) N hs ht
  have hc := tensorCone_isZero (P.supportCommon S T) N hi hp
  apply isZero_of_tensorSusp (EquivHom.id (P.supportObject R)) N
  rw [IsZero.iff_id_eq_zero]
  have e := congrArg (tensorClassMap N) (P.supportIdentity d hR hS hT)
  rw [tensorClassMap_comp,tensorClassMap_id] at e
  rw [← e,hc.eq_of_src (tensorClassMap N (ofHom (P.supportFromCone d))) 0,comp_zero]

theorem emptySupportTensor_isZero (R : SubMulAction G X) (hR : ∀ x : X, x∉R) :
    IsZero (W R) := by
  apply tensorObj_isZero_left N
  rw [IsZero.iff_id_eq_zero,← ofHom_id,← ofHom_zero]
  apply congrArg ofHom
  apply EquivHom.ext
  intro a
  apply Subtype.ext
  apply P.pointQuot_ext
  intro x
  change P.pointQuot x a.val=P.pointQuot x 0
  rw [map_zero]
  exact P.pointQuot_eq_zero_of_supportIdeal R a.prop x (hR x)

theorem finiteSupportTensor_isZero (hN : WeaklyContractible N)
    (F : Finset P.SlicePatch) (R : SubMulAction G X) (hR : IsOpen (R : Set X))
    (hcov : ∀ x∈R, ∃ p∈F, 1/2<p.value x) : IsZero (W R) := by
  induction F using Finset.induction_on generalizing R with
  | empty =>
    apply P.emptySupportTensor_isZero N R
    intro x hx
    obtain ⟨p,hp,_⟩ := hcov x hx
    exact Finset.notMem_empty p hp
  | insert p F _ ih =>
    have hs := p.above_open R hR
    have ht := p.below_open R hR
    apply P.combinedSupportTensor_isZero N (p.division R) hR hs ht
    · exact P.sliceTensor_isZero N hN p.slice _ hs (p.above_subset R)
    · apply ih _ ht
      intro x hx
      obtain ⟨q,hq,hval⟩ := hcov x hx.1
      rcases Finset.mem_insert.mp hq with hqp|hq
      · subst q
        exact (lt_asymm hx.2 hval).elim
      · exact ⟨q,hq,hval⟩
    · exact P.sliceTensor_isZero N hN p.slice _ (hs.inter ht)
        (fun _ hx => p.above_subset R hx.1)

theorem compactOrbitSupportTensor_isZero (hN : WeaklyContractible N)
    (R : SubMulAction G X) (hR : IsOpen (R : Set X)) {K : Set P.orbitSpace}
    (hK : IsCompact K) (he : ∀ x∈R, P.orbitMap x∈K) : IsZero (W R) := by
  obtain ⟨F,hF⟩ := P.orbitCompact_finite_sliceCover K hK
  exact P.finiteSupportTensor_isZero N hN F R hR (fun x hx => hF x (he x hx))

theorem disjointSupportTensor_isZero {ι : Type} [Countable ι] (U : ι → SubMulAction G X)
    (hd : PairwiseDisjoint (univ : Set ι) (fun i => (U i : Set X))) (hU : ∀ i, IsOpen (U i : Set X))
    (hz : ∀ i, IsZero (W (U i))) : IsZero (W (P.unionSupport U)) := by
  have h := tensorSum_isZero (fun i => P.supportObject (U i)) N hz
  exact h.of_iso (tensorProperIso N (P.supportPiecesIso U hd hU))

theorem properTensor_isZero (hN : WeaklyContractible N) : IsZero (P.obj.tensor N) := by
  have he (i : ℕ) : IsZero (W (P.evenBands i)) :=
    P.compactOrbitSupportTensor_isZero N hN _ (P.evenBands_open i)
      (P.exhaustion.shiftr.isCompact (2*i+2)) (fun _ hx => P.orbitBand_subset (2*i) hx)
  have ho (i : ℕ) : IsZero (W (P.oddBands i)) :=
    P.compactOrbitSupportTensor_isZero N hN _ (P.oddBands_open i)
      (P.exhaustion.shiftr.isCompact (2*i+1+2)) (fun _ hx => P.orbitBand_subset (2*i+1) hx)
  have hi (i : ℕ) : IsZero (W (P.overlapBands i)) :=
    P.compactOrbitSupportTensor_isZero N hN _ (P.overlapBands_open i)
      (P.exhaustion.shiftr.isCompact (2*i+2)) (fun _ hx => P.orbitBand_subset (2*i) hx.1)
  have hE := P.disjointSupportTensor_isZero N _ P.evenBands_disjoint P.evenBands_open he
  have hO := P.disjointSupportTensor_isZero N _ P.oddBands_disjoint P.oddBands_open ho
  have hI := P.disjointSupportTensor_isZero N _ P.overlapBands_disjoint P.overlapBands_open hi
  rw [P.overlapBands_union] at hI
  obtain ⟨d⟩ := P.nonempty_bandsDivision
  have h := P.combinedSupportTensor_isZero N d isOpen_univ P.evenSupport_open P.oddSupport_open hE hO hI
  exact h.of_iso (tensorProperIso N P.topSupportIso.symm)

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
