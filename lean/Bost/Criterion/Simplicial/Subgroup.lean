module

public import Bost.Criterion.Simplicial.Theory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
open scoped Classical ZeroAtInfty

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V]

def Ambient.restrict (E : Ambient G V) (H : Subgroup G) : Ambient H V where
  faces := E.faces
  nonempty_face := E.nonempty_face
  down := E.down
  smul_face g := E.smul_face (g : G)
  fixes s hs g := E.fixes s hs (g : G)
  finite_star := E.finite_star

def CellType.restrict (Φ : CellType G V) (H : Subgroup G) : CellType H V where
  set := Φ.set
  ordConnected := Φ.ordConnected
  invariant g s hs := Φ.invariant (g : G) s hs

theorem coreType_topCells_subgroup (K : Complex G V) (n : ℕ) (H : Subgroup G) :
    (coreType (G := H) (K.topCells n)).set = K.topCells n :=
  coreType_set (fun g s hs => topCells_invariant K n (g : G) s hs) n fun _ hs => hs.2

def Stratum.ofSubgroup (K : Complex G V) (n : ℕ) (H : Subgroup G) : Stratum H V where
  big := (faceType (K.skeleton (n+1))).restrict H
  small := (faceType (K.skeleton n)).restrict H
  top := coreType (G := H) (K.topCells n)
  small_sub := (Stratum.ofComplex K n).small_sub
  top_sub s hs := by
    rw [coreType_topCells_subgroup] at hs
    exact ⟨hs.1,hs.2.le⟩
  compl s hs := by
    have h := (Stratum.ofComplex K n).compl s hs
    change s ∈ (coreType (G := G) (K.topCells n)).set ↔ _ at h
    rw [coreType_topCells] at h
    rwa [coreType_topCells_subgroup]
  down := (Stratum.ofComplex K n).down

variable (E : Ambient G V) [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

local instance subgroupTheoryLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance subgroupTheorySecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance subgroupTheoryVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance subgroupTheorySpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable (B : Obj.{u} ℂ H) (hex : PairExcision.{u,v} H)

def subgroupTheory : SkeletalTheory.{v} G V where
  total K j := (system (E.restrict H) (S := S) ((faceType K).restrict H)).Colim (coefficient B j)
  cells P j := (system (E.restrict H) (S := S) (coreType (G := H) P)).Colim (coefficient B j)
  totalGroup _ _ := inferInstance
  cellsGroup _ _ := inferInstance
  incl K n j := (restriction (E.restrict H) (Stratum.ofSubgroup K n H).small_sub
    (quotient_closed (E.restrict H) (Stratum.ofSubgroup K n H))).colim (coefficient B j)
  res K n j := (extension (E.restrict H) (Stratum.ofSubgroup K n H).top_sub
    (cells_open (E.restrict H) (Stratum.ofSubgroup K n H))).colim (coefficient B j)
  bd K n j := boundaryMap (E.restrict H) B hex (Stratum.ofSubgroup K n H) j
  exact_incl K n j := boundary_exact (E.restrict H) B hex (Stratum.ofSubgroup K n H) j
  exact_res K n j := (skeletonTriangles (E.restrict H) (S := S) (Stratum.ofSubgroup K n H)
    hex).exact_second_first (coefficient B j)
  exact_bd K n j := restriction_exact (E.restrict H) B hex (Stratum.ofSubgroup K n H) j
  total_empty K j h := empty_zero (E.restrict H) B ((faceType K).restrict H) j h
  cells_empty j := empty_zero (E.restrict H) B (coreType (∅ : Set (Finset V))) j
    (eq_empty_of_forall_notMem fun _ hs => hs.1 (1 : H))
  split n P Q cP cQ hd hP hQ j := splitCells (E.restrict H) B n P Q cP cQ hd
    (fun g s hs => hP (g : G) s hs) (fun g s hs => hQ (g : G) s hs) j

end Bost.Simplicial
