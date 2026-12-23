module

public import Bost.Criterion.Simplicial.CellBijectiveSquare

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

local instance cellBijectiveColimitDefsVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitDefsSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitDefsLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveColimitDefsSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveColimitDefsProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveColimitDefsOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveColimitDefsOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitDefsOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitDefsOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveColimitDefsSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveColimitDefsSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveColimitDefsStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveColimitDefsStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveColimitDefsStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveColimitDefsMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveColimitDefsBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

abbrev sourceObject (B : Obj.{max u v} ℂ H) (j : ℤ) : Obj.{max u v} ℂ H :=
  (stab.{max u v,v} (G := H)).inv.obj (coefficient.{max u v,v} B j)

abbrev sourceIso (B : Obj.{max u v} ℂ H) (j : ℤ) :
    stab.obj (sourceObject.{u,v} H B j) ≅ coefficient.{max u v,v} B j :=
  (stab.{max u v,v} (G := H)).asEquivalence.counitIso.app (coefficient.{max u v,v} B j)

abbrev targetIso [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
    (B : Obj.{max u v} ℂ H) (j : ℤ) :
    stab.obj ((sourceObject.{u,v} H B j).ind.{u,v} H) ≅
      coefficient.{max u v,v} (B.ind.{u,v} H) j :=
  (indStab.{u,v} H μ).mapIso (sourceIso.{u,v} H B j) ≪≫ indCoefficient.{u,v} H μ B j

def colimitTotal {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s)
    (L : CellIndexSet (G := H) S (s := orbitFace H s i)) :
    Total (G := H) (E.restrict H) (S := S) :=
  totalIndexOf.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs) L

omit [LocallyCompactSpace G] [T2Space G] [Countable V] [LocallyCompactSpace S]
  [SecondCountableTopology S] [ContinuousSMul G S] hc in
theorem colimitTotal_mem {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s)
    (L : CellIndexSet (G := H) S (s := orbitFace H s i)) :
    ∀ w : CellSpace (E.restrict H) L, w.val ∈ colimitTotal.{u,v} H E hs i L :=
  (exists_toPiece.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs) L).choose_spec.1

omit [LocallyCompactSpace G] [T2Space G] [Countable V] [LocallyCompactSpace S]
  [SecondCountableTopology S] [ContinuousSMul G S] hc in
theorem colimitTotal_support {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s)
    (L : CellIndexSet (G := H) S (s := orbitFace H s i)) :
    ∀ w : CellSpace (E.restrict H) L, support (E.restrict H) w.val.2 ∈
      (coreType (G := H) (faceOrbit H (orbitFace H s i))).set :=
  (exists_toPiece.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs) L).choose_spec.2

def colimitSaturation {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s)
    (L : CellIndexSet (G := H) S (s := orbitFace H s i)) : Total (G := G) E (S := S) :=
  saturation.{u,v} H E (colimitTotal.{u,v} H E hs i L)

def colimitCoefficient (B : Obj.{max u v} ℂ H) {s : Finset V} (hs : s ∈ E.faces)
    (i : orbitIndex H s) (j : ℤ) (L : CellIndexSet (G := H) S (s := orbitFace H s i))
    (y : cellTarget.{u,v} H i L ⟶ sourceObject.{u,v} H B j) :
    (cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).obj L ⟶
      coefficient.{max u v,v} B j :=
  (cellCoefficientEquiv.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs)
      (sourceIso.{u,v} H B j) L).symm
    ((cellObjIso ℂ (faceStabilizer H (orbitFace H s i)) ((orbitFace H s i).card - 1)).hom ≫ y)

def colimitElement [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
    (B : Obj.{max u v} ℂ H) {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s) (j : ℤ)
    (L : CellIndexSet (G := H) S (s := orbitFace H s i))
    (w : (cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).obj L ⟶
      coefficient.{max u v,v} B j) :
    stab.obj (obj E (colimitSaturation.{u,v} H E hs i L)
        (coreType (G := G) (faceOrbit G s))) ⟶
      coefficient.{max u v,v} (B.ind.{u,v} H) j :=
  satHom.{u,v} H E μ (coreType_subgroup H (invariant_faceOrbit s)) (coefficient.{max u v,v} B j)
      (colimitTotal.{u,v} H E hs i L)
      (stab.map (ofHom (pieceRestriction.{max u v,v} H E s hs i (colimitTotal.{u,v} H E hs i L))) ≫
        stab.map (ofHom (toPieceMap.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs) L
          (colimitTotal.{u,v} H E hs i L) (colimitTotal_mem.{u,v} H E hs i L)
          (colimitTotal_support.{u,v} H E hs i L))) ≫ w) ≫
    (indCoefficient.{u,v} H μ B j).hom

end Bost.Simplicial
