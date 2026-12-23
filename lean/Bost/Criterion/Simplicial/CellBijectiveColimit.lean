module

public import Bost.Criterion.Simplicial.CellBijectiveColimitDefs
public import Bost.Criterion.Simplicial.CellBijectiveColimitRight
public import Bost.Criterion.Simplicial.CellBijectiveColimitLeftMain
public import Bost.Criterion.Simplicial.CellBijectiveStage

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

local instance cellBijectiveColimitVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveColimitSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveColimitProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveColimitOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveColimitOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveColimitSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveColimitSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveColimitStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveColimitStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveColimitStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveColimitMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveColimitBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

theorem orbit_square [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
    (B : Obj.{max u v} ℂ H) {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s) (j : ℤ)
    (x : (system.{max u v,v} (E.restrict H) (S := S) (orbitType H s i)).Colim (coefficient.{max u v,v} B j)) :
    orbitTopEquiv.{max u v,v} E (S := S) hs (targetIso.{u,v} H μ B j)
        (cellInduction.{u,v} H E (S := S) μ B (faceOrbit G s) j
          (orbitInclusion.{max u v,v} H E s hs B i j x)) =
      Top.map (G := (faceStabilizer G s).toSubgroup) S (summandMor.{u,v} H E hs i (sourceObject.{u,v} H B j))
        (inducedTop.{u,v} (G := (faceStabilizer G s).toSubgroup) (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar
          ((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i (sourceObject.{u,v} H B j)))
          (topTransport (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i)
            (orbitDegree.{u,v} H i (sourceObject.{u,v} H B j))
            (orbitTopEquiv.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)
              (sourceIso.{u,v} H B j) x))) := by
  obtain ⟨z,rfl⟩ := (cellColimIso.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)
    (coefficient.{max u v,v} B j)).symm.surjective x
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih L w =>
    obtain ⟨y0,rfl⟩ := (cellCoefficientEquiv.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs)
      (sourceIso.{u,v} H B j) L).symm.surjective w
    obtain ⟨y,rfl⟩ : ∃ y : cellTarget.{u,v} H i L ⟶ sourceObject.{u,v} H B j,
        y0 = (cellObjIso ℂ (faceStabilizer H (orbitFace H s i))
          ((orbitFace H s i).card - 1)).hom ≫ y :=
      ⟨(cellObjIso ℂ (faceStabilizer H (orbitFace H s i)) ((orbitFace H s i).card - 1)).inv ≫ y0,
        ((cellObjIso ℂ (faceStabilizer H (orbitFace H s i))
          ((orbitFace H s i).card - 1)).hom_inv_id_assoc y0).symm⟩
    refine (congrArg (orbitTopEquiv.{max u v,v} E (S := S) hs (targetIso.{u,v} H μ B j))
      (orbit_square_left.{u,v} H E μ B hs i j L
        (colimitCoefficient.{u,v} H E B hs i j L y))).trans
      ((orbit_square_stage.{u,v} H E μ B hs i j L y).trans ?_)
    exact (congrArg (fun a => Top.map (G := (faceStabilizer G s).toSubgroup) S
        (summandMor.{u,v} H E hs i (sourceObject.{u,v} H B j))
        (inducedTop.{u,v} (G := (faceStabilizer G s).toSubgroup)
          (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar
          ((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i (sourceObject.{u,v} H B j)))
          (topTransport (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i)
            (orbitDegree.{u,v} H i (sourceObject.{u,v} H B j)) a)))
      (orbit_square_right.{u,v} H E B hs i j L y)).symm

end Bost.Simplicial
