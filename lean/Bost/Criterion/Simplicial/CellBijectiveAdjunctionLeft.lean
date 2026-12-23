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

local instance cellSquareLeftVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareLeftSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareLeftLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellSquareLeftSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellSquareLeftProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellSquareLeftOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellSquareLeftOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareLeftOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellSquareLeftOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellSquareLeftSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellSquareLeftSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellSquareLeftStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellSquareLeftStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellSquareLeftStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellSquareLeftMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellSquareLeftBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
  {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s) (A : Obj.{max u v} ℂ H)
  (L : CellIndexSet (G := H) S (s := orbitFace H s i))
  (M : CellIndexSet (G := G) S (s := s))
  (Xt : Total (G := H) (E.restrict H) (S := S)) (Y : Total (G := G) E (S := S))
  (hY : ∀ (g : G), ∀ y ∈ stageSet E H Xt, g • y ∈ Y)
  (hcell : ∀ z : piece E Y (coreType (G := G) (faceOrbit G s)), z.val.val ∈ E.cellSet s M)
  (hX : ∀ w : CellSpace (E.restrict H) L, w.val ∈ Xt)
  (hk : ∀ w : CellSpace (E.restrict H) L,
    support (E.restrict H) w.val.2 ∈
      (coreType (G := H) (faceOrbit H (orbitFace H s i))).set)
  (y : cellTarget.{u,v} H i L ⟶ A)

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.KK.Orbit.indObj

def cellSquareLeft :=
  KK.Orbit.adjunction (faceStabilizer G s)
    ((c0Obj ℂ (H := (faceStabilizer G s).toSubgroup) M).suspN (Finset.card s - 1)) (A.ind.{u,v} H)
    ((cellObjIso ℂ (faceStabilizer G s) (Finset.card s - 1)).inv ≫ (cellStageIso E hs M).inv ≫
      ofHom (cellBetaHom.{u,v} H E hs i L M Xt Y hY hcell hX hk) ≫
      (ClosedInduction.indFunctor.{u,v} H μ).map y)

end Bost.Simplicial
