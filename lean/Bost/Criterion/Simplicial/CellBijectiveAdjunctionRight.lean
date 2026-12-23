module

public import Bost.Criterion.Simplicial.CellBijectiveSquare
public import Bost.Criterion.Simplicial.CellBijectiveWord
public import Bost.Criterion.Simplicial.CellBijectiveSwap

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

local instance cellSquareRightVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareRightSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareRightLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellSquareRightSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellSquareRightProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellSquareRightOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellSquareRightOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareRightOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareRightOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellSquareRightSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellSquareRightSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellSquareRightStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellSquareRightStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellSquareRightStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellSquareRightMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellSquareRightBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
  {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s) (A : Obj.{max u v} ℂ H)
  (L : CellIndexSet (G := H) S (s := orbitFace H s i))
  (M : CellIndexSet (G := G) S (s := s))
  (hM : ∀ (c : (faceStabilizer G s).toSubgroup) (x : shiftedSpace H i L), c • (x : S) ∈ M)
  (y : cellTarget.{u,v} H i L ⟶ A)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.KK.Orbit.indObj in
def cellSquareRight :=
  (suspensionN (Finset.card s - 1)).map
      (ofHom (inducedPull (G := ((faceStabilizer G s)).toSubgroup) (doubleCosetStabilizer H (faceStabilizer G s) i) (shiftedSpace H i L) M hM) ≫
        (ClosedInduction.indFunctor.{u,v} (G := ((faceStabilizer G s)).toSubgroup) (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar).map
          ((transportIso (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i) L).hom ≫
            (orbitPair H s i).functor.map
              (compressionEquiv ((faceStabilizer H (orbitFace H s i))) (Finset.card (orbitFace H s i) - 1) (c0Obj ℂ (H := ((faceStabilizer H (orbitFace H s i))).toSubgroup) L) A y))) ≫
    (cubeWordIso.{u,v} H E hs i A).hom ≫ doubleCosetInclusion.{u,v} H (faceStabilizer G s) A i

end Bost.Simplicial
