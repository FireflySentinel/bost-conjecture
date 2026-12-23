module

public import Bost.Criterion.Simplicial.CellSquareStar
public import Bost.Criterion.Simplicial.InducedCells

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

local instance cellEqVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellEqSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellEqLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellEqSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellEqProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellEqOpenLocallyCompact :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellEqOpenSpace : ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellEqOpenSpace' : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellEqSubLocallyCompact :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellEqSubSpace : ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellEqStabilizerLocallyCompact (k : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) k) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) k).locallyCompactSpace

local instance cellEqStabilizerSpace :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

variable (L : CellIndexSet (G := H) S (s := orbitFace H s i))
  (M : CellIndexSet (G := G) S (s := s))
  (Xt : Total (G := H) (E.restrict H) (S := S)) (Y : Total (G := G) E (S := S))
  (hY : ∀ (g : G), ∀ y ∈ stageSet E H Xt, g • y ∈ Y)
  (hcell : ∀ z : piece E Y (coreType (G := G) (faceOrbit G s)), z.val.val ∈ E.cellSet s M)
  (hX : ∀ w : CellSpace (E.restrict H) L, w.val ∈ Xt)
  (hk : ∀ w : CellSpace (E.restrict H) L,
    support (E.restrict H) w.val.2 ∈
      (coreType (G := H) (faceOrbit H (orbitFace H s i))).set)

def cellRho :
    EquivHom (obj (E.restrict H) Xt (wholeType H s))
      (cellTarget H i L) :=
  (pieceRestriction H E s hs i Xt).comp
    ((toPieceMap (G := H) (E.restrict H) (orbitFace_mem H E s i hs) L Xt hX hk).comp
      (cellMuHom H E hs i L))

def cellBetaHom :
    EquivHom (cellObj E S M)
      ((cellTarget H i L).ind H) :=
  (toCellMap E Y M hcell).comp
    ((piecePull E H (wholeType H s) (coreType (G := G) (faceOrbit G s))
      (coreType_subgroup H (invariant_faceOrbit s)) Xt Y hY).comp
      (ClosedInduction.indHom H (cellRho H E hs i L Xt hX hk)))

variable (hM : ∀ (c : (faceStabilizer G s).toSubgroup) (x : shiftedSpace H i L),
  c • (x : S) ∈ M)

omit [LocallyCompactSpace G] [T2Space G] hH [Countable V] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [ProperSMul G S] hc in
theorem mem_shiftedSpace (l : L) :
    doubleCosetRep H (faceStabilizer G s) i • (l : S) ∈ shiftedSpace H i L := by
  change (doubleCosetRep H (faceStabilizer G s) i)⁻¹ •
    doubleCosetRep H (faceStabilizer G s) i • (l : S) ∈ L
  rw [inv_smul_smul]
  exact l.prop

theorem cellBeta_value
    (φ : ((c0Obj ℂ (H := faceStabilizer G s) M).suspN (s.card - 1)).alg.carrier)
    (g : G) (j : Cosets (faceStabilizer H (orbitFace H s i)))
    (t : openCube ((orbitFace H s i).card - 1)) (l : L) :
    ((show C₀(Cosets (faceStabilizer H (orbitFace H s i)),
        C₀(openCube ((orbitFace H s i).card - 1),C₀(L,ℂ))) from
      ((cellBetaHom H E hs i L M Xt Y hY hcell hX hk).toHom
        ((cellNuHom E hs M).toHom φ)).val g) j t) l =
      if h : g * ((representatives (faceStabilizer H (orbitFace H s i)) j : H) : G) *
          (doubleCosetRep H (faceStabilizer G s) i)⁻¹ ∈ faceStabilizer G s then
        ((show C₀(openCube (s.card - 1),C₀(M,ℂ)) from φ) (orbitCube H E s i hs t))
          ⟨(⟨_,h⟩ : (faceStabilizer G s).toSubgroup) •
            (doubleCosetRep H (faceStabilizer G s) i • (l : S)),
            hM ⟨_,h⟩ ⟨_,mem_shiftedSpace H i L l⟩⟩
      else 0 := by
  let r : G := ((representatives (faceStabilizer H (orbitFace H s i)) j : H) : G)
  let a : G := doubleCosetRep H (faceStabilizer G s) i
  let w : CellSpace (E.restrict H) L :=
    (E.restrict H).cellHomeo (orbitFace_mem H E s i hs) L (j,(t,l))
  have hsub : (orbitType H s i).set ⊆ (wholeType H s).set := orbitType_sub H E s hs i
  let p : piece (E.restrict H) Xt (wholeType H s) :=
    ⟨⟨w.val,hX w⟩,hsub (hk w)⟩
  let q : piece E Y (coreType (G := G) (faceOrbit G s)) :=
    translatePiece E H (wholeType H s) (coreType (G := G) (faceOrbit G s))
      (coreType_subgroup H (invariant_faceOrbit s)) Xt Y hY g p
  let z : CellSpace E M := ⟨q.val.val,hcell q⟩
  have k : ((show C₀(Cosets (faceStabilizer H (orbitFace H s i)),
        C₀(openCube ((orbitFace H s i).card - 1),C₀(L,ℂ))) from
      ((cellBetaHom H E hs i L M Xt Y hY hcell hX hk).toHom
        ((cellNuHom E hs M).toHom φ)).val g) j t) l =
      value (G := G) ((cellNuHom E hs M).toHom φ) z := rfl
  rw [k]
  let pH : E.Space := ambientPoint H E
    ((E.restrict H).openSimplexCube (orbitFace_mem H E s i hs) t).val
  have z1 : z.val.1 = g • r • (l : S) := rfl
  have z2 : z.val.2 = g • r • pH := rfl
  have pt : (E.openSimplexCube hs (orbitCube H E s i hs t)).val = a • pH :=
    orbitCube_point H E s i hs t
  split
  · next h =>
    let c : (faceStabilizer G s).toSubgroup := ⟨g * r * a⁻¹,h⟩
    have e : z = E.cellHomeo hs M (origin (faceStabilizer G s),
        (orbitCube H E s i hs t,
          ⟨c • (a • (l : S)),hM c ⟨_,mem_shiftedSpace H i L l⟩⟩)) := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change z.val.1 = representatives (faceStabilizer G s) (origin (faceStabilizer G s)) •
          ((g * r * a⁻¹) • (a • (l : S)))
        rw [representatives_origin,one_smul,z1,smul_smul,smul_smul,inv_mul_cancel_right]
      · change z.val.2 = representatives (faceStabilizer G s) (origin (faceStabilizer G s)) •
          (E.openSimplexCube hs (orbitCube H E s i hs t)).val
        rw [representatives_origin,one_smul,z2,← E.smul_openSimplex_eq h
          (E.openSimplexCube hs (orbitCube H E s i hs t)).prop,pt,smul_smul,smul_smul,
          inv_mul_cancel_right]
    rw [e,cellNuHom_value,ite_eq_left rfl]
  · next h =>
    let x := (E.cellHomeo hs M).symm z
    have e : z = E.cellHomeo hs M (x.1,(x.2.1,x.2.2)) :=
      ((E.cellHomeo hs M).apply_symm_apply z).symm
    rw [e,cellNuHom_value,ite_eq_right]
    intro hx
    refine h ?_
    have m1 : z.val.2 ∈ E.openSimplex s := by
      have n : z.val.2 = representatives (faceStabilizer G s) x.1 •
          (E.openSimplexCube hs x.2.1).val :=
        congrArg (fun y : CellSpace E M => y.val.2) e
      rw [n,hx,representatives_origin,one_smul]
      exact (E.openSimplexCube hs x.2.1).prop
    have m2 : z.val.2 ∈ E.openSimplex (s.image ((g * r * a⁻¹) • ·)) := by
      have n := E.smul_mem_openSimplex (g * r * a⁻¹)
        (E.openSimplexCube hs (orbitCube H E s i hs t)).prop
      rw [pt,smul_smul,inv_mul_cancel_right,← smul_smul] at n
      rwa [z2]
    have m3 := E.openSimplex_unique m2 m1
    exact E.fixes s hs _ m3

end Bost.Simplicial
