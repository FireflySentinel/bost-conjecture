module

public import Bost.Criterion.Simplicial.CellBijectiveSummand
public import Bost.Criterion.Simplicial.CellSquareMain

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

local instance cellBijectiveSquareVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSquareSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSquareLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveSquareSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveSquareProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveSquareOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveSquareOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSquareOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSquareOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveSquareSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveSquareSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveSquareStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveSquareStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveSquareStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveSquareMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveSquareBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

theorem cellNu_beta
  {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s)
  (L : CellIndexSet (G := H) S (s := orbitFace H s i))
  (M : CellIndexSet (G := G) S (s := s))
  (Xt : Total (G := H) (E.restrict H) (S := S)) (Y : Total (G := G) E (S := S))
  (hY : ∀ (g : G), ∀ y ∈ stageSet.{u,v} E H Xt, g • y ∈ Y)
  (hcell : ∀ z : piece E Y (coreType (G := G) (faceOrbit G s)), z.val.val ∈ E.cellSet s M)
  (hX : ∀ w : CellSpace (E.restrict H) L, w.val ∈ Xt)
  (hk : ∀ w : CellSpace (E.restrict H) L,
    support (E.restrict H) w.val.2 ∈
      (coreType (G := H) (faceOrbit H (orbitFace H s i))).set)
  (hM : ∀ (c : (faceStabilizer G s).toSubgroup) (x : shiftedSpace.{u,v} H i L),
    c • (x : S) ∈ M) :
    ofHom (cellNuHom.{u,v} E hs M) ≫
        (KK.res (faceStabilizer G s).toSubgroup).map (ofHom (cellBetaHom.{u,v} H E hs i L M Xt Y hY hcell hX hk)) =
      ofHom (swapHom.{u,v} H E hs i L M hM Measure.haar) ≫
        (ClosedInduction.indFunctor.{u,v} (G := (faceStabilizer G s).toSubgroup) (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar).map
          (ofHom (coordinateHom.{u,v} H i L)) ≫
        doubleCosetInclusion.{u,v} H (faceStabilizer G s) (cellTarget.{u,v} H i L) i := by
  have q := congrArg ofHom (cellSquare_star.{u,v} H E hs i L M Xt Y hY hcell hX hk hM Measure.haar)
  let a1 := cellNuHom.{u,v} E hs M
  let a2 := (cellBetaHom.{u,v} H E hs i L M Xt Y hY hcell hX hk).pullback
    (faceStabilizer G s).toSubgroup.subtype continuous_subtype_val
  let a3 := doubleCosetHom.{u,v} H (faceStabilizer G s) (cellTarget.{u,v} H i L)
  let d1 := swapHom.{u,v} H E hs i L M hM Measure.haar
  let d2 := ClosedInduction.indHom (doubleCosetStabilizer H (faceStabilizer G s) i)
    (coordinateHom.{u,v} H i L)
  let d3 := KK.Coproduct.ιHom (doubleCosetBlock.{u,v} H (faceStabilizer G s)
    (cellTarget.{u,v} H i L)) i
  have l : ofHom a1 ≫ ofHom a2 ≫ ofHom a3 = ofHom (a1.comp (a2.comp a3)) :=
    (congrArg (ofHom a1 ≫ ·) (ofHom_comp a2 a3).symm).trans (ofHom_comp a1 (a2.comp a3)).symm
  have r : ofHom (d1.comp (d2.comp d3)) = ofHom d1 ≫ ofHom d2 ≫ ofHom d3 :=
    (ofHom_comp d1 (d2.comp d3)).trans (congrArg (ofHom d1 ≫ ·) (ofHom_comp d2 d3))
  have t := (Iso.eq_comp_inv (doubleCosetIso.{u,v} H (faceStabilizer G s)
    (cellTarget.{u,v} H i L))).mpr ((Category.assoc _ _ _).trans (l.trans (q.trans r)))
  have b : (KK.res (faceStabilizer G s).toSubgroup).map
        (ofHom (cellBetaHom.{u,v} H E hs i L M Xt Y hY hcell hX hk)) =
      ofHom ((cellBetaHom.{u,v} H E hs i L M Xt Y hY hcell hX hk).pullback
        (faceStabilizer G s).toSubgroup.subtype continuous_subtype_val) := pullback_map_ofHom _ _ _
  have c : (ClosedInduction.indFunctor.{u,v} (G := (faceStabilizer G s).toSubgroup)
        (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar).map
          (ofHom (coordinateHom.{u,v} H i L)) =
      ofHom (ClosedInduction.indHom (doubleCosetStabilizer H (faceStabilizer G s) i)
        (coordinateHom.{u,v} H i L)) := ClosedInduction.indFunctor_ofHom _ _ _
  refine (congrArg (ofHom (cellNuHom.{u,v} E hs M) ≫ ·) b).trans (t.trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (ofHom (swapHom.{u,v} H E hs i L M hM
    Measure.haar) ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans (congrArg (· ≫ doubleCosetInclusion.{u,v} H
    (faceStabilizer G s) (cellTarget.{u,v} H i L) i) c.symm)

end Bost.Simplicial
