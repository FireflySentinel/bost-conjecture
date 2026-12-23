module

public import Bost.Criterion.Simplicial.CellSquareIdentity
public import Bost.Criterion.Simplicial.InducedCells
public import Bost.Criterion.Simplicial.SumPreservation
public import Bost.Criterion.Simplicial.SuspensionCommute
public import Bost.Criterion.Simplicial.GroupTransport
public import Bost.KK.Orbit.ClosedMackeyNaturality

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise DirectSum

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction
  Criterion.Haar

universe u v

attribute [local instance] Top.group

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance cellBijectiveSummandVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSummandSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSummandLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveSummandSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveSummandProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveSummandOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveSummandOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSummandOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSummandOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveSummandSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveSummandSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveSummandStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveSummandStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveSummandStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveSummandMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveSummandBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

section Summand

variable {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s) (A : Obj.{max u v} ℂ H)

local notation "C" => faceStabilizer G s

local notation "Vi" => doubleCosetStabilizer H (faceStabilizer G s) i

local notation "Hi" => faceStabilizer H (orbitFace H s i)

local notation "n" => Finset.card s - 1

local notation "m" => Finset.card (orbitFace H s i) - 1

def orbitDegree : Obj.{max u v} ℂ (Hi).toSubgroup := (A.res (Hi).toSubgroup).suspN (7*m)

def orbitWordIso :
    ((orbitPair H s i).functor.obj (orbitDegree H i A)).suspN m ≅
      A.pullback (doubleCosetConjugation H C i) (continuous_doubleCosetConjugation H C i) :=
  pullSuspNApp (orbitPair H s i).toHom (orbitPair H s i).continuous_toHom m (orbitDegree H i A) ≪≫
    (orbitPair H s i).functor.mapIso
      ((desuspensionIso.{max u v,v} (𝕜 := ℂ) (G := (Hi).toSubgroup) m).app (A.res (Hi).toSubgroup))

def cubeWordIso :
    (((orbitPair H s i).functor.obj (orbitDegree H i A)).ind Vi).suspN n ≅
      (A.pullback (doubleCosetConjugation H C i) (continuous_doubleCosetConjugation H C i)).ind Vi :=
  (cubeChange.{max u v,v} (G := (C).toSubgroup) (orbitCube H E s i hs)).app
      (((orbitPair H s i).functor.obj (orbitDegree H i A)).ind Vi) ≪≫
    ((indSuspNIso.{u,v} (G := (C).toSubgroup) Vi Measure.haar m).app
      ((orbitPair H s i).functor.obj (orbitDegree H i A))).symm ≪≫
    (ClosedInduction.indFunctor.{u,v} (G := (C).toSubgroup) Vi Measure.haar).mapIso
      (orbitWordIso H i A)

def summandAlpha :
    ((orbitPair H s i).functor.obj (orbitDegree H i A)).ind Vi ⟶
      ((A.pullback (doubleCosetConjugation H C i)
        (continuous_doubleCosetConjugation H C i)).ind Vi).suspN (7*n) :=
  (desuspensionEquiv n (((orbitPair H s i).functor.obj (orbitDegree H i A)).ind Vi)
    ((A.pullback (doubleCosetConjugation H C i)
      (continuous_doubleCosetConjugation H C i)).ind Vi)).symm (cubeWordIso H E hs i A).hom

omit [Countable V] hc in
theorem desuspension_summandAlpha :
    desuspensionEquiv n _ _ (summandAlpha H E hs i A) = (cubeWordIso H E hs i A).hom :=
  (desuspensionEquiv n _ _).apply_symm_apply _

omit [Countable V] hc in
theorem isIso_summandAlpha : IsIso (summandAlpha H E hs i A) := by
  let X := (A.pullback (doubleCosetConjugation H C i)
    (continuous_doubleCosetConjugation H C i)).ind Vi
  have h : (suspensionN n).map (summandAlpha H E hs i A) ≫
      ((desuspensionIso n).app X).hom = (cubeWordIso H E hs i A).hom :=
    desuspension_summandAlpha H E hs i A
  have l : IsIso ((suspensionN n).map (summandAlpha H E hs i A)) := by
    rw [(Iso.eq_comp_inv ((desuspensionIso n).app X)).mpr h]
    exact (cubeWordIso H E hs i A ≪≫ ((desuspensionIso n).app X).symm).isIso_hom
  exact isIso_of_reflects_iso (summandAlpha H E hs i A) (suspensionN n)

def summandMor :
    ((orbitPair H s i).functor.obj (orbitDegree H i A)).ind Vi ⟶
      ((A.ind H).res (C).toSubgroup).suspN (7*n) :=
  summandAlpha H E hs i A ≫ (suspensionN (7*n)).map (doubleCosetInclusion H C A i)

omit [Countable V] hc in
theorem doubleCosetInclusion_natural [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    [IsHaarMeasure μ] {X Y : Obj.{max u v} ℂ H} (y : X ⟶ Y) :
    (doubleCosetInduction.{u,v} H C i).map y ≫ doubleCosetInclusion H C Y i =
      doubleCosetInclusion H C X i ≫
        (KK.res (C).toSubgroup).map ((ClosedInduction.indFunctor H μ).map y) :=
  natural_of_ofHom (U := doubleCosetInduction.{u,v} H C i)
    (V := ClosedInduction.indFunctor H μ ⋙ KK.res (C).toSubgroup)
    (fun Z => doubleCosetInclusion H C Z i)
    (fun f => (doubleCosetInclusion_natural_ofHom H C μ i f).symm) y

omit [Countable V] hc in
theorem pullback_conjugation_map {X Y : Obj.{max u v} ℂ H} (y : X ⟶ Y) :
    (KK.pullback (doubleCosetConjugation H C i) (continuous_doubleCosetConjugation H C i)).map y =
      (orbitPair H s i).functor.map ((KK.res (Hi).toSubgroup).map y) := by
  obtain ⟨c,rfl⟩ := cls_surjective y
  rfl

end Summand

end Bost.Simplicial
