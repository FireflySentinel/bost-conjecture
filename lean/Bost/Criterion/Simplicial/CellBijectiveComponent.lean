module

public import Bost.Criterion.Simplicial.CellBijectiveSummand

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

local instance cellBijectiveComponentVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveComponentSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveComponentLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveComponentSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveComponentProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveComponentOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveComponentOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveComponentOpenSpace' (s : Finset V) :
    ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveComponentOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveComponentSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveComponentSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveComponentStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveComponentStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveComponentStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveComponentMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveComponentBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

section Component

variable {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s) (A : Obj.{max u v} ℂ H)
  {B : Obj.{max u v} ℂ H} {j : ℤ} (e : stab.obj A ≅ coefficient B j)

local notation "C" => faceStabilizer G s

local notation "Vi" => doubleCosetStabilizer H (faceStabilizer G s) i

local notation "Hi" => faceStabilizer H (orbitFace H s i)

local notation "n" => Finset.card s - 1

def componentOrbit :
    (system (E.restrict H) (S := S) (orbitType H s i)).Colim (coefficient B j) ≃+
      Top.space (G := (Hi).toSubgroup) S (orbitDegree.{u,v} H i A) :=
  orbitTopEquiv.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs) e

def componentTransport :
    Top.space (G := (Hi).toSubgroup) S (orbitDegree.{u,v} H i A) →+
      Top.space (G := Vi) S ((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i A)) :=
  topTransport.{max u v,v} (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i)
    (orbitDegree.{u,v} H i A)

def componentInduce :
    Top.space (G := Vi) S ((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i A)) →+
      Top.space (G := (C).toSubgroup) S
        (((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i A)).ind Vi) :=
  inducedTop.{u,v} (G := (C).toSubgroup) Vi Measure.haar
    ((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i A))

def componentAlpha :
    Top.space (G := (C).toSubgroup) S
        (((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i A)).ind Vi) →+
      Top.space (G := (C).toSubgroup) S
        (((doubleCosetInduction.{u,v} H C i).obj A).suspN (7*n)) :=
  Top.map (G := (C).toSubgroup) S (summandAlpha.{u,v} H E hs i A)

def orbitComponent :
    (system (E.restrict H) (S := S) (orbitType H s i)).Colim (coefficient B j) →+
      Top.space (G := (C).toSubgroup) S
        (((doubleCosetInduction.{u,v} H C i).obj A).suspN (7*n)) :=
  (componentAlpha H E hs i A).comp
    ((componentInduce H i A).comp
      ((componentTransport H i A).comp (componentOrbit H E hs i A e).toAddMonoidHom))

omit [Countable V] [ProperSMul G S] hc in
theorem componentTransport_bijective : Function.Bijective (componentTransport (S := S) H i A) :=
  topTransport_bijective.{max u v,v} (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i)
    (orbitDegree.{u,v} H i A)

omit [Countable V] [ProperSMul G S] hc in
theorem componentAlpha_bijective : Function.Bijective (componentAlpha (S := S) H E hs i A) := by
  have : IsIso (summandAlpha.{u,v} H E hs i A) := isIso_summandAlpha H E hs i A
  have : IsIso ((Top.functor (G := (C).toSubgroup) S).map (summandAlpha.{u,v} H E hs i A)) :=
    inferInstance
  exact (ConcreteCategory.isIso_iff_bijective
    ((Top.functor (G := (C).toSubgroup) S).map (summandAlpha.{u,v} H E hs i A))).mp this

theorem orbitComponent_bijective
    (h62 : ∀ D : Obj.{max u v} ℂ Vi,
      Function.Bijective (inducedTop (G := (C).toSubgroup) Vi Measure.haar D (S := S))) :
    Function.Bijective (orbitComponent (S := S) H E hs i A e) :=
  (componentAlpha_bijective (S := S) H E hs i A).comp
    ((h62 ((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i A))).comp
      ((componentTransport_bijective (S := S) H i A).comp (componentOrbit H E hs i A e).bijective))

theorem orbitComponent_inclusion
    (x : (system (E.restrict H) (S := S) (orbitType H s i)).Colim (coefficient B j)) :
    (Top.functor (G := (C).toSubgroup) S).map
        ((suspensionN.{max u v,v} (𝕜 := ℂ) (G := (C).toSubgroup) (7*n)).map
          (doubleCosetInclusion H C A i))
        (orbitComponent H E hs i A e x) =
      Top.map (G := (C).toSubgroup) S (summandMor.{u,v} H E hs i A)
        (inducedTop (G := (C).toSubgroup) Vi Measure.haar
          ((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i A))
          (topTransport (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i)
            (orbitDegree.{u,v} H i A)
            (orbitTopEquiv (E.restrict H) (S := S) (orbitFace_mem H E s i hs) e x))) :=
  (ConcreteCategory.congr_hom
    ((Top.functor (G := (C).toSubgroup) S).map_comp (summandAlpha.{u,v} H E hs i A)
      ((suspensionN.{max u v,v} (𝕜 := ℂ) (G := (C).toSubgroup) (7*n)).map
        (doubleCosetInclusion H C A i))) _).symm

end Component

end Bost.Simplicial
