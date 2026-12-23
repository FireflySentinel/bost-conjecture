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

local instance cellBijectiveSwapVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSwapSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSwapLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveSwapSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveSwapProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveSwapOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveSwapOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSwapOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveSwapOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveSwapSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveSwapSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveSwapStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveSwapStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveSwapStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveSwapMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveSwapBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

section Square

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
  (hM : ∀ (c : (faceStabilizer G s).toSubgroup) (x : shiftedSpace H i L),
    c • (x : S) ∈ M)

local notation "C" => faceStabilizer G s

local notation "Vi" => doubleCosetStabilizer H (faceStabilizer G s) i

local notation "Hi" => faceStabilizer H (orbitFace H s i)

local notation "n" => Finset.card s - 1

local notation "m" => Finset.card (orbitFace H s i) - 1

omit [Countable V] [MeasurableSpace H] [BorelSpace H] in
theorem swap_class :
    ofHom (swapHom H E hs i L M hM Measure.haar) =
      (suspensionN n).map (ofHom (inducedPull (G := (C).toSubgroup) Vi (shiftedSpace H i L) M hM)) ≫
        (cubeChange.{max u v,v} (G := (C).toSubgroup) (orbitCube H E s i hs)).hom.app
          ((spaceObj (G := Vi) ℂ (shiftedSpace H i L)).ind Vi) ≫
        (indSuspNIso.{u,v} (G := (C).toSubgroup) Vi Measure.haar m).inv.app
          (spaceObj (G := Vi) ℂ (shiftedSpace H i L)) := by
  have e := (indCube_exists H i L Measure.haar).choose_spec.1
  have b := (indCube_exists H i L Measure.haar).choose_spec.2.1
  have v : (indSuspNIso.{u,v} (G := (C).toSubgroup) Vi Measure.haar m).inv.app
        (spaceObj (G := Vi) ℂ (shiftedSpace H i L)) =
      ofHom (KKCone.symmOfBijective (indCube_exists H i L Measure.haar).choose b) := by
    refine (cancel_epi ((indSuspNIso.{u,v} (G := (C).toSubgroup) Vi Measure.haar m).hom.app
      (spaceObj (G := Vi) ℂ (shiftedSpace H i L)))).mp ?_
    refine ((indSuspNIso.{u,v} (G := (C).toSubgroup) Vi Measure.haar m).hom_inv_id_app _).trans ?_
    refine Eq.trans ?_ (congrArg (fun a => a ≫ ofHom (KKCone.symmOfBijective
      (indCube_exists H i L Measure.haar).choose b)) e).symm
    refine Eq.trans ?_ (ofHom_comp _ _)
    refine (ofHom_id _).symm.trans (congrArg ofHom (EquivHom.ext fun x => ?_))
    exact ((StarAlgEquiv.ofBijective _ b).symm_apply_apply x).symm
  rw [v]
  refine Eq.trans ?_ (congrArg (fun a => a ≫
    (cubeChange.{max u v,v} (G := (C).toSubgroup) (orbitCube H E s i hs)).hom.app
      ((spaceObj (G := Vi) ℂ (shiftedSpace H i L)).ind Vi) ≫
    ofHom (KKCone.symmOfBijective (indCube_exists H i L Measure.haar).choose b))
    (suspClassesN_ofHom (s.card - 1)
      (inducedPull (G := (C).toSubgroup) Vi (shiftedSpace H i L) M hM))).symm
  exact (ofHom_comp _ _).trans (congrArg _ (ofHom_comp _ _))

end Square

end Bost.Simplicial
