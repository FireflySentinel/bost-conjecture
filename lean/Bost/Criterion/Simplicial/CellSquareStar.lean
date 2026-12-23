module

public import Bost.Criterion.Simplicial.CellSquareIdentity
public import Bost.Criterion.Simplicial.CellIso
public import Bost.KK.Orbit.ClosedMackey

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise ENNReal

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

local instance cellStarVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellStarSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellStarLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellStarSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellStarProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellStarOpenLocallyCompact :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellStarOpenSpace : ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellStarOpenSpace' : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellStarSubLocallyCompact :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellStarSubSpace : ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellStarStabilizerLocallyCompact :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellStarStabilizerSpace :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

variable (L : CellIndexSet (G := H) S (s := orbitFace H s i))

def cellMuHom :
    EquivHom (cellObj (E.restrict H) S L)
      (cellTarget H i L) :=
  (cellStageHom (E.restrict H) (orbitFace_mem H E s i hs) L).comp
    ((inducedFunctions ℂ (faceStabilizer H (orbitFace H s i))).comp
      (KK.Orbit.indHom (faceStabilizer H (orbitFace H s i)) (cubeFunctions ℂ _)))

variable (M : CellIndexSet (G := G) S (s := s))

def cellNuSource :
    EquivHom (cellObj E S M)
      (indObj (faceStabilizer G s)
        ((c0Obj ℂ (H := faceStabilizer G s) M).suspN (s.card - 1))) :=
  (cellStageHom E hs M).comp
    ((inducedFunctions ℂ (faceStabilizer G s)).comp
      (KK.Orbit.indHom (faceStabilizer G s) (cubeFunctions ℂ _)))

omit [T2Space G] [ProperSMul G S] in
theorem cellNuSource_bijective : Function.Bijective (cellNuSource E hs M).toHom := by
  have h1 := cellStageHom_bijective E hs M
  have h2 := inducedFunctions_bijective ℂ (faceStabilizer G s)
    (Y := CubeProduct (s.card - 1) M)
  have h3 : Function.Bijective (KK.Orbit.indHom (faceStabilizer G s)
      (cubeFunctions ℂ (H := faceStabilizer G s) (Y := M) (s.card - 1))).toHom := by
    have hb := cubeFunctions_bijective ℂ (H := faceStabilizer G s) (Y := M) (s.card - 1)
    let g := KKCone.symmOfBijective (cubeFunctions ℂ (H := faceStabilizer G s) (Y := M)
      (s.card - 1)) hb
    refine Function.bijective_iff_has_inverse.mpr
      ⟨(KK.Orbit.indHom (faceStabilizer G s) g).toHom,fun f => ?_,fun f => ?_⟩
    · exact ZeroAtInftyContinuousMap.ext fun k =>
        (StarAlgEquiv.ofBijective _ hb).symm_apply_apply _
    · exact ZeroAtInftyContinuousMap.ext fun k =>
        (StarAlgEquiv.ofBijective _ hb).apply_symm_apply _
  refine ⟨fun x y h => ?_,fun y => ?_⟩
  · have a : (inducedFunctions ℂ (faceStabilizer G s)).toHom ((cellStageHom E hs M).toHom x) =
        (inducedFunctions ℂ (faceStabilizer G s)).toHom ((cellStageHom E hs M).toHom y) := by
      refine h3.1 ?_
      exact h
    exact h1.1 (h2.1 a)
  obtain ⟨y1,e1⟩ := h3.2 y
  obtain ⟨y2,e2⟩ := h2.2 y1
  obtain ⟨y3,e3⟩ := h1.2 y2
  refine ⟨y3,Eq.trans ?_ e1⟩
  exact congrArg (KK.Orbit.indHom (faceStabilizer G s)
    (cubeFunctions ℂ (H := faceStabilizer G s) (Y := M) (s.card - 1))).toHom
      ((congrArg (inducedFunctions ℂ (faceStabilizer G s)).toHom e3).trans e2)

def cellNuHom :
    EquivHom ((c0Obj ℂ (H := faceStabilizer G s) M).suspN (s.card - 1))
      ((cellObj E S M).res (faceStabilizer G s).toSubgroup) :=
  (baseInclude (faceStabilizer G s)
      ((c0Obj ℂ (H := faceStabilizer G s) M).suspN (s.card - 1))).comp
    ((KKCone.symmOfBijective (cellNuSource E hs M) (cellNuSource_bijective E hs M)).pullback
      (faceStabilizer G s).toSubgroup.subtype continuous_subtype_val)

omit [T2Space G] [ProperSMul G S] in
theorem cellNuHom_value (φ : ((c0Obj ℂ (H := faceStabilizer G s) M).suspN
      (s.card - 1)).alg.carrier)
    (k : Cosets (faceStabilizer G s)) (t : openCube (s.card - 1)) (x : M) :
    value (G := G) ((cellNuHom E hs M).toHom φ) (E.cellHomeo hs M (k,(t,x))) =
      if k = origin (faceStabilizer G s) then
        ((show C₀(openCube (s.card - 1),C₀(M,ℂ)) from φ) t) x else 0 := by
  have e : (cellNuSource E hs M).toHom ((cellNuHom E hs M).toHom φ) =
      (baseInclude (faceStabilizer G s)
        ((c0Obj ℂ (H := faceStabilizer G s) M).suspN (s.card - 1))).toHom φ :=
    (StarAlgEquiv.ofBijective (cellNuSource E hs M).toHom
      (cellNuSource_bijective E hs M)).apply_symm_apply _
  have l := congrArg (fun f : C₀(Cosets (faceStabilizer G s),
      C₀(openCube (s.card - 1),C₀(M,ℂ))) => ((f k) t) x) e
  refine l.trans ?_
  change (((if k = origin (faceStabilizer G s) then
    (show C₀(openCube (s.card - 1),C₀(M,ℂ)) from φ) else 0 :
      C₀(openCube (s.card - 1),C₀(M,ℂ)))) t) x = _
  by_cases h : k = origin (faceStabilizer G s)
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    rfl

end Bost.Simplicial
