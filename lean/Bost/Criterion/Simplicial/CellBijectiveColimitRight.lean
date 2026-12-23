module

public import Bost.Criterion.Simplicial.CellBijectiveColimitDefs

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

local instance cellBijectiveColimitRightVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitRightSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitRightLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveColimitRightSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveColimitRightProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveColimitRightOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveColimitRightOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitRightOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitRightOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveColimitRightSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveColimitRightSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveColimitRightStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveColimitRightStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveColimitRightStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveColimitRightMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveColimitRightBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

omit hc in
theorem orbit_square_right
    (B : Obj.{max u v} ℂ H) {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s) (j : ℤ)
    (L : CellIndexSet (G := H) S (s := orbitFace H s i))
    (y : cellTarget.{u,v} H i L ⟶ sourceObject.{u,v} H B j) :
    orbitTopEquiv.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs) (sourceIso.{u,v} H B j)
        ((cellColimIso.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)
            (coefficient.{max u v,v} B j)).symm
          (AddCommGroup.DirectLimit.of
            (fun l => ((cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).obj l ⟶
              coefficient.{max u v,v} B j))
            ((cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).precompose
              (coefficient.{max u v,v} B j)) L
            (colimitCoefficient.{u,v} H E B hs i j L y))) =
      Top.stage L (orbitDegree.{u,v} H i (sourceObject.{u,v} H B j))
        (cellEquiv ℂ (faceStabilizer H (orbitFace H s i)) ((orbitFace H s i).card - 1)
          (sourceObject.{u,v} H B j)
          ((cellObjIso ℂ (faceStabilizer H (orbitFace H s i)) ((orbitFace H s i).card - 1)).hom ≫ y)) := by
  simp only [orbitTopEquiv,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,
    AddEquiv.ofBijective_apply]
  refine (cellTopHom_of.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs) (sourceIso.{u,v} H B j) L _).trans ?_
  exact congrArg (cellClass (faceStabilizer H (orbitFace H s i)) ((orbitFace H s i).card - 1)
      (sourceObject.{u,v} H B j) L)
    ((cellCoefficientEquiv.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs)
      (sourceIso.{u,v} H B j) L).apply_symm_apply _)

end Bost.Simplicial
