module

public import Bost.Criterion.Simplicial.CellSquareData
public import Bost.Criterion.Simplicial.Induce
public import Bost.Criterion.Simplicial.OrbitTop
public import Bost.Criterion.Simplicial.InducedPiece

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement MeyerNest MeyerNest.ClosedInduction Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H] {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s)

local instance cellIdentityVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellIdentitySpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellIdentityLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellIdentitySecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellIdentityProper : ProperSMul H S := properSMul_of_map_closed H hH

local notation "C" => faceStabilizer G s

local notation "a" => doubleCosetRep H (faceStabilizer G s) i

local notation "Vi" => doubleCosetStabilizer H (faceStabilizer G s) i

local notation "Hi" => faceStabilizer H (orbitFace H s i)

local instance cellIdentityOpenLocallyCompact : LocallyCompactSpace (C).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellIdentityOpenSpace : ContinuousSMul (C).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellIdentityOpenProper : ProperSMul (C).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellIdentityStabilizerLocallyCompact : LocallyCompactSpace Vi :=
  (doubleCosetStabilizer_isClosed H C i).locallyCompactSpace

local instance cellIdentitySubLocallyCompact : LocallyCompactSpace (Hi).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellIdentityStabilizerSpace : ContinuousSMul Vi S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellIdentitySubSpace : ContinuousSMul (Hi) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

variable (L : CellIndexSet (G := H) S (s := orbitFace H s i))

def shiftedSpace : CocompactSubspace Vi S :=
  pullSubspace (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i) L

def cellTarget : KK.Obj.{max u v} ℂ H :=
  indObj (Hi) ((c0Obj ℂ (H := Hi) L).suspN ((orbitFace H s i).card - 1))

def coordinateHom :
    EquivHom ((spaceObj (G := Vi) ℂ (shiftedSpace H i L)).suspN ((orbitFace H s i).card - 1))
      ((cellTarget H i L).pullback
        (doubleCosetConjugation H C i) (continuous_doubleCosetConjugation H C i)) :=
  ((transportHom (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i) L).suspN ((orbitFace H s i).card - 1)).comp
    ((pullSuspNHom (orbitPair H s i).toHom (orbitPair H s i).continuous_toHom ((orbitFace H s i).card - 1)
      (c0Obj ℂ (H := Hi) L)).comp
    ((baseInclude (Hi) ((c0Obj ℂ (H := Hi) L).suspN ((orbitFace H s i).card - 1))).pullback (orbitPair H s i).toHom
      (orbitPair H s i).continuous_toHom))

omit [Countable V] hc in
omit [T2Space G] [ProperSMul G S] in
theorem coordinateHom_value
    (F : ((spaceObj (G := Vi) ℂ (shiftedSpace H i L)).suspN ((orbitFace H s i).card - 1)).alg.carrier)
    (j : Cosets (Hi)) (t : openCube ((orbitFace H s i).card - 1)) (l : L) :
    ((show C₀(Cosets (Hi),C₀(openCube ((orbitFace H s i).card - 1),C₀(L,ℂ))) from
        (coordinateHom H i L).toHom F) j t) l =
      if j = origin (Hi) then
        ((show C₀(openCube ((orbitFace H s i).card - 1),C₀(shiftedSpace H i L,ℂ)) from F) t)
          (transportMap (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i) L l)
      else 0 := by
  have key : (show C₀(Cosets (Hi),C₀(openCube ((orbitFace H s i).card - 1),C₀(L,ℂ))) from
      (coordinateHom H i L).toHom F) j =
      if j = origin (Hi) then
        (show C₀(openCube ((orbitFace H s i).card - 1),C₀(L,ℂ)) from
          (((transportHom (orbitPair H s i) (orbitShift H s i)
              (orbitShift_smul H s i) L).suspN ((orbitFace H s i).card - 1)).comp
            (pullSuspNHom (orbitPair H s i).toHom (orbitPair H s i).continuous_toHom
              ((orbitFace H s i).card - 1) (c0Obj ℂ (H := Hi) L))).toHom F)
      else 0 := rfl
  rw [key]
  by_cases h : j = origin (Hi)
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    rfl

variable (M : CellIndexSet (G := G) S (s := s))
  (hM : ∀ (c : (faceStabilizer G s).toSubgroup) (x : shiftedSpace H i L), c • (x : S) ∈ M)

variable [MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i)]
  [BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i)]
  (ν : Measure (doubleCosetStabilizer H (faceStabilizer G s) i)) [IsHaarMeasure ν]

omit [Countable V] [ProperSMul G S] hc in
theorem indCube_exists :
    ∃ h : EquivHom (((spaceObj (G := Vi) ℂ (shiftedSpace H i L)).suspN ((orbitFace H s i).card - 1)).ind Vi)
        (((spaceObj (G := Vi) ℂ (shiftedSpace H i L)).ind Vi).suspN ((orbitFace H s i).card - 1)),
      (indSuspNIso.{u,v} (G := (C).toSubgroup) Vi ν ((orbitFace H s i).card - 1)).hom.app
          (spaceObj (G := Vi) ℂ (shiftedSpace H i L)) = ofHom h ∧
      Function.Bijective h.toHom ∧
      ∀ b t g, ((show C₀(openCube ((orbitFace H s i).card - 1),
          ((spaceObj (G := Vi) ℂ (shiftedSpace H i L)).ind Vi).alg.carrier) from h.toHom b) t).val g =
        (show C₀(openCube ((orbitFace H s i).card - 1),(spaceObj (G := Vi) ℂ (shiftedSpace H i L)).alg.carrier) from
          b.val g) t := by
  have : IsClosed (Vi : Set (C).toSubgroup) := doubleCosetStabilizer_isClosed H C i
  exact indSuspNIso_app Vi ν (spaceObj (G := Vi) ℂ (shiftedSpace H i L)) ((orbitFace H s i).card - 1)

def swapHom : EquivHom ((c0Obj ℂ (H := (C).toSubgroup) M).suspN (s.card - 1))
    ((((spaceObj (G := Vi) ℂ (shiftedSpace H i L)).suspN ((orbitFace H s i).card - 1)).ind Vi)) :=
  have : IsClosed (Vi : Set (C).toSubgroup) := doubleCosetStabilizer_isClosed H C i
  have : CompactSpace Vi := isCompact_doubleCosetStabilizer H s i
  ((inducedPull (G := (C).toSubgroup) Vi (shiftedSpace H i L) M hM).suspN (s.card - 1)).comp
    ((cubeChangeHom (orbitCube H E s i hs) _).comp
      (KKCone.symmOfBijective (indCube_exists H i L ν).choose
        (indCube_exists H i L ν).choose_spec.2.1))

omit [Countable V] in
theorem swapHom_value (φ : ((c0Obj ℂ (H := (C).toSubgroup) M).suspN (s.card - 1)).alg.carrier)
    (c : (C).toSubgroup) (t : openCube ((orbitFace H s i).card - 1)) (x : shiftedSpace H i L) :
    ((show C₀(openCube ((orbitFace H s i).card - 1),C₀(shiftedSpace H i L,ℂ)) from
        ((swapHom H E hs i L M hM ν).toHom φ).val c) t) x =
      ((show C₀(openCube (s.card - 1),C₀(M,ℂ)) from φ) (orbitCube H E s i hs t))
        ⟨c • (x : S),hM c x⟩ := by
  have : IsClosed (Vi : Set (C).toSubgroup) := doubleCosetStabilizer_isClosed H C i
  have : CompactSpace Vi := isCompact_doubleCosetStabilizer H s i
  let w := (cubeChangeHom (orbitCube H E s i hs) _).toHom
    (((inducedPull (G := (C).toSubgroup) Vi (shiftedSpace H i L) M hM).suspN (s.card - 1)).toHom φ)
  let h := (indCube_exists H i L ν).choose
  have hb := (indCube_exists H i L ν).choose_spec.2.1
  have k : h.toHom ((KKCone.symmOfBijective h hb).toHom w) = w :=
    (StarAlgEquiv.ofBijective h.toHom hb).apply_symm_apply w
  let b := (KKCone.symmOfBijective h hb).toHom w
  have l := (indCube_exists H i L ν).choose_spec.2.2 b t c
  have l' : ((show C₀(openCube ((orbitFace H s i).card - 1),C₀(shiftedSpace H i L,ℂ)) from
        b.val c) t) =
      ((show C₀(openCube ((orbitFace H s i).card - 1),
        ((spaceObj (G := Vi) ℂ (shiftedSpace H i L)).ind Vi).alg.carrier) from w) t).val c :=
    l.symm.trans (congrArg (fun z : (((spaceObj (G := Vi) ℂ
      (shiftedSpace H i L)).ind Vi).suspN ((orbitFace H s i).card - 1)).alg.carrier =>
        ((show C₀(openCube ((orbitFace H s i).card - 1),
          ((spaceObj (G := Vi) ℂ (shiftedSpace H i L)).ind Vi).alg.carrier) from z) t).val c) k)
  change ((show C₀(openCube ((orbitFace H s i).card - 1),C₀(shiftedSpace H i L,ℂ)) from
    b.val c) t) x = _
  exact (congrArg (fun f : C₀(shiftedSpace H i L,ℂ) => f x) l').trans rfl

end Bost.Simplicial
