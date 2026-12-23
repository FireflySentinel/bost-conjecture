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

theorem pull_word {P Q : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [LocallyCompactSpace P] [T2Space P] [SecondCountableTopology P] [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q]
    (q : P →* Q) (hq : Continuous q) (m : ℕ) {X : Obj.{max u v} ℂ P}
    {c Z D A : Obj.{max u v} ℂ Q} (T : EquivHom X (c.pullback q hq)) (β : EquivHom (c.suspN m) Z)
    (y : Z ⟶ A) (b : c ⟶ D) (δ : D.suspN m ⟶ A)
    (a : ofHom β ≫ y = (suspensionN.{max u v,v} m).map b ≫ δ) :
    ofHom ((T.suspN m).comp ((pullSuspNHom q hq m c).comp (β.pullback q hq))) ≫
        (KK.pullback q hq).map y =
      (suspensionN.{max u v,v} m).map (ofHom T ≫ (KK.pullback q hq).map b) ≫
        (pullSuspNApp q hq m D).hom ≫ (KK.pullback q hq).map δ := by
  have l : ofHom (β.pullback q hq) = (KK.pullback q hq).map (ofHom β) :=
    (pullback_map_ofHom _ _ _).symm
  have t : ofHom (T.suspN m) = (suspensionN.{max u v,v} m).map (ofHom T) :=
    (suspClassesN_ofHom m T).symm
  have nat : (suspensionN.{max u v,v} m).map ((KK.pullback q hq).map b) ≫
        (pullSuspNApp q hq m D).hom =
      (pullSuspNApp q hq m c).hom ≫ (KK.pullback q hq).map ((suspensionN.{max u v,v} m).map b) :=
    (pullSuspNIso q hq m).hom.naturality b
  have k : ofHom (pullSuspNHom q hq m c) = (pullSuspNApp q hq m c).hom := rfl
  have z : (KK.pullback q hq).map (ofHom β) ≫ (KK.pullback q hq).map y =
      (KK.pullback q hq).map ((suspensionN.{max u v,v} m).map b) ≫ (KK.pullback q hq).map δ :=
    ((KK.pullback q hq).map_comp _ _).symm.trans
      ((congrArg (KK.pullback q hq).map a).trans ((KK.pullback q hq).map_comp _ _))
  rw [ofHom_comp, ofHom_comp, l, t, k]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun w => _ ≫ _ ≫ w) z).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) ((suspensionN.{max u v,v} m).map_comp _ _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) nat.symm).trans (Category.assoc _ _ _))

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance cellBijectiveWordVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveWordSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveWordLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveWordSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveWordProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveWordOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveWordOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveWordOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveWordOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveWordSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveWordSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveWordStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveWordStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveWordStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveWordMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveWordBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

section Square

variable {s : Finset V} (i : orbitIndex H s) (A : Obj.{max u v} ℂ H)
  (L : CellIndexSet (G := H) S (s := orbitFace H s i))

local notation "C" => faceStabilizer G s

local notation "Vi" => doubleCosetStabilizer H (faceStabilizer G s) i

local notation "Hi" => faceStabilizer H (orbitFace H s i)

local notation "n" => Finset.card s - 1

local notation "m" => Finset.card (orbitFace H s i) - 1

omit [Countable V] [ProperSMul G S] hc in
theorem coordinate_word (y : cellTarget.{u,v} H i L ⟶ A) :
    ofHom (coordinateHom H i L) ≫
        (KK.pullback (doubleCosetConjugation H C i)
          (continuous_doubleCosetConjugation H C i)).map y =
      (suspensionN.{max u v,v} m).map
          ((transportIso (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i) L).hom ≫
            (orbitPair H s i).functor.map
              (compressionEquiv (Hi) m (c0Obj ℂ (H := (Hi).toSubgroup) L) A y)) ≫
        (orbitWordIso.{u,v} H i A).hom := by
  have a : ofHom (baseInclude (Hi) ((c0Obj ℂ (H := (Hi).toSubgroup) L).suspN m)) ≫
        (KK.res (Hi).toSubgroup).map y =
      (suspensionN.{max u v,v} m).map
          (compressionEquiv (Hi) m (c0Obj ℂ (H := (Hi).toSubgroup) L) A y) ≫
        (desuspensionIso m).hom.app (A.res (Hi).toSubgroup) := by
    change KK.Orbit.adjunction (Hi) ((c0Obj ℂ (H := (Hi).toSubgroup) L).suspN m) A y =
      desuspensionEquiv m (c0Obj ℂ (H := (Hi).toSubgroup) L) _
        (compressionEquiv (Hi) m (c0Obj ℂ (H := (Hi).toSubgroup) L) A y)
    exact ((desuspensionEquiv m (c0Obj ℂ (H := (Hi).toSubgroup) L)
      (A.res (Hi).toSubgroup)).apply_symm_apply _).symm
  rw [pullback_conjugation_map.{u,v}]
  unfold coordinateHom
  exact pull_word.{u,v} _ _ _ _ _ _ _ _ a

end Square

end Bost.Simplicial
