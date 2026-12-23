module

public import Bost.Criterion.Simplicial.CellBijectiveSquare
public import Bost.Criterion.Simplicial.CellBijectiveWord
public import Bost.Criterion.Simplicial.CellBijectiveSwap
public import Bost.Criterion.Simplicial.CellBijectiveAdjunctionLeft
public import Bost.Criterion.Simplicial.CellBijectiveAdjunctionRight
public import Bost.Criterion.Simplicial.CellBijectiveAdjunctionAbstract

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

local instance cellBijectiveAdjunctionVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveAdjunctionSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveAdjunctionLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveAdjunctionSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveAdjunctionProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveAdjunctionOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveAdjunctionOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveAdjunctionOpenSpace' (s : Finset V) : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveAdjunctionOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveAdjunctionSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveAdjunctionSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveAdjunctionStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveAdjunctionStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveAdjunctionStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveAdjunctionMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveAdjunctionBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

theorem desuspensionEquiv_comp_map {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K] (k : ℕ)
    {D D' B B' : Obj ℂ K} (x : D ⟶ D') (α : D' ⟶ B.suspN (7*k)) (g : B ⟶ B')
    (w : (suspensionN k).obj D' ⟶ B) (h : desuspensionEquiv k D' B α = w) :
    desuspensionEquiv k D B' (x ≫ α ≫ (suspensionN (7*k)).map g) = (suspensionN k).map x ≫ w ≫ g := by
  exact (congrArg (desuspensionEquiv k D B') (Category.assoc x α _).symm).trans
    ((desuspensionEquiv_right k (x ≫ α) g).trans
      ((congrArg (· ≫ g) ((desuspensionEquiv_left k x α).trans
        (congrArg ((suspensionN k).map x ≫ ·) h))).trans (Category.assoc _ _ _)))

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.KK.Orbit.indObj

theorem cell_square_adjunction
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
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
    (y : cellTarget.{u,v} H i L ⟶ A) :
    cellSquareLeft.{u,v} H E μ hs i A L M Xt Y hY hcell hX hk y =
      cellSquareRight.{u,v} H E hs i A L M hM y := by
  let F := ClosedInduction.indFunctor.{u,v} (G := ((faceStabilizer G s)).toSubgroup) (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar
  let e := (transportIso (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i) L).hom ≫
    (orbitPair H s i).functor.map
      (compressionEquiv ((faceStabilizer H (orbitFace H s i))) (Finset.card (orbitFace H s i) - 1) (c0Obj ℂ (H := ((faceStabilizer H (orbitFace H s i))).toSubgroup) L) A y)
  let iP := ofHom (inducedPull (G := ((faceStabilizer G s)).toSubgroup) (doubleCosetStabilizer H (faceStabilizer G s) i) (shiftedSpace H i L) M hM)
  let cc := cubeChange.{max u v,v} (G := ((faceStabilizer G s)).toSubgroup) (orbitCube H E s i hs)
  let isN := indSuspNIso.{u,v} (G := ((faceStabilizer G s)).toSubgroup) (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar (Finset.card (orbitFace H s i) - 1)
  let sp := spaceObj (G := (doubleCosetStabilizer H (faceStabilizer G s) i)) ℂ (shiftedSpace H i L)
  have source : ofHom (cellNuSource E hs M) =
      (cellStageIso E hs M).hom ≫ (cellObjIso ℂ (faceStabilizer G s) (Finset.card s - 1)).hom := by
    change _ = ofHom (cellStageHom E hs M) ≫ ofHom (inducedFunctions ℂ (faceStabilizer G s)) ≫
      indKKMap (faceStabilizer G s) (ofHom (cubeFunctions ℂ (Finset.card s - 1)))
    rw [indKKMap_ofHom]
    exact (ofHom_comp _ _).trans (congrArg _ (ofHom_comp _ _))
  have inverse : ofHom (KKCone.symmOfBijective (cellNuSource E hs M)
        (cellNuSource_bijective E hs M)) =
      (cellObjIso ℂ (faceStabilizer G s) (Finset.card s - 1)).inv ≫ (cellStageIso E hs M).inv := by
    refine (cancel_epi ((cellStageIso E hs M).hom ≫ (cellObjIso ℂ (faceStabilizer G s) (Finset.card s - 1)).hom)).mp ?_
    have l : ofHom (cellNuSource E hs M) ≫ ofHom (KKCone.symmOfBijective (cellNuSource E hs M)
        (cellNuSource_bijective E hs M)) = 𝟙 _ := by
      refine (ofHom_comp _ _).symm.trans ((congrArg ofHom (EquivHom.ext fun x => ?_)).trans
        (ofHom_id _))
      exact (StarAlgEquiv.ofBijective _ (cellNuSource_bijective E hs M)).symm_apply_apply x
    rw [source] at l
    rw [l,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id]
  have nu : ofHom (cellNuHom E hs M) =
      ofHom (baseInclude (faceStabilizer G s) ((c0Obj ℂ (H := ((faceStabilizer G s)).toSubgroup) M).suspN (Finset.card s - 1))) ≫
        (KK.res ((faceStabilizer G s)).toSubgroup).map
          ((cellObjIso ℂ (faceStabilizer G s) (Finset.card s - 1)).inv ≫ (cellStageIso E hs M).inv) := by
    have l : (KK.res ((faceStabilizer G s)).toSubgroup).map
          ((cellObjIso ℂ (faceStabilizer G s) (Finset.card s - 1)).inv ≫ (cellStageIso E hs M).inv) =
        ofHom ((KKCone.symmOfBijective (cellNuSource E hs M)
          (cellNuSource_bijective E hs M)).pullback ((faceStabilizer G s)).toSubgroup.subtype
            continuous_subtype_val) := by
      rw [← inverse]
      exact pullback_map_ofHom _ _ _
    rw [l]
    exact ofHom_comp _ _
  have adj : KK.Orbit.adjunction (faceStabilizer G s) ((c0Obj ℂ (H := ((faceStabilizer G s)).toSubgroup) M).suspN (Finset.card s - 1)) (A.ind H)
        ((cellObjIso ℂ (faceStabilizer G s) (Finset.card s - 1)).inv ≫ (cellStageIso E hs M).inv ≫
          ofHom (cellBetaHom H E hs i L M Xt Y hY hcell hX hk) ≫
          (ClosedInduction.indFunctor.{u,v} H μ).map y) =
      ofHom (cellNuHom E hs M) ≫
        (KK.res ((faceStabilizer G s)).toSubgroup).map (ofHom (cellBetaHom H E hs i L M Xt Y hY hcell hX hk)) ≫
        (KK.res ((faceStabilizer G s)).toSubgroup).map ((ClosedInduction.indFunctor.{u,v} H μ).map y) := by
    change ofHom (baseInclude (faceStabilizer G s) _) ≫ (KK.res ((faceStabilizer G s)).toSubgroup).map _ = _
    refine Eq.trans ?_ (congrArg (fun t => t ≫ (KK.res (faceStabilizer G s).toSubgroup).map
      (ofHom (cellBetaHom H E hs i L M Xt Y hY hcell hX hk)) ≫ (KK.res (faceStabilizer G s).toSubgroup).map
      ((ClosedInduction.indFunctor.{u,v} H μ).map y)) nu.symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    exact ((congrArg (KK.res (faceStabilizer G s).toSubgroup).map (Category.assoc _ _ _).symm).trans
      ((KK.res (faceStabilizer G s).toSubgroup).map_comp _ _)).trans
        (congrArg (_ ≫ ·) ((KK.res (faceStabilizer G s).toSubgroup).map_comp _ _))
  have nb := doubleCosetInclusion_natural H i μ (X := cellTarget.{u,v} H i L) (Y := A) y
  have block : (doubleCosetInduction.{u,v} H (faceStabilizer G s) i).map y =
      F.map ((KK.pullback (doubleCosetConjugation H (faceStabilizer G s) i)
        (continuous_doubleCosetConjugation H (faceStabilizer G s) i)).map y) := rfl
  have word : F.map (ofHom (coordinateHom H i L)) ≫ (doubleCosetInduction.{u,v} H (faceStabilizer G s) i).map y =
      F.map ((suspensionN (Finset.card (orbitFace H s i) - 1)).map e) ≫ F.map (orbitWordIso H i A).hom := by
    exact (congrArg (F.map (ofHom (coordinateHom H i L)) ≫ ·) block).trans
      ((F.map_comp _ _).symm.trans ((congrArg F.map (coordinate_word H i A L y)).trans
        (F.map_comp _ _)))
  have inat : (suspensionN (Finset.card (orbitFace H s i) - 1)).map (F.map e) ≫ isN.inv.app
        ((orbitPair H s i).functor.obj (orbitDegree H i A)) =
      isN.inv.app sp ≫ F.map ((suspensionN (Finset.card (orbitFace H s i) - 1)).map e) :=
    isN.inv.naturality e
  have cnat : (suspensionN (Finset.card s - 1)).map (F.map e) ≫ cc.hom.app
        (F.obj ((orbitPair H s i).functor.obj (orbitDegree H i A))) =
      cc.hom.app (F.obj sp) ≫ (suspensionN (Finset.card (orbitFace H s i) - 1)).map (F.map e) :=
    cc.hom.naturality (F.map e)
  have cube : (cubeWordIso.{u,v} H E hs i A).hom =
      cc.hom.app (F.obj ((orbitPair H s i).functor.obj (orbitDegree H i A))) ≫
        isN.inv.app ((orbitPair H s i).functor.obj (orbitDegree H i A)) ≫
        F.map (orbitWordIso H i A).hom := rfl
  have sw : ofHom (swapHom H E hs i L M hM Measure.haar) =
      (suspensionN (Finset.card s - 1)).map iP ≫ cc.hom.app (F.obj sp) ≫ isN.inv.app sp :=
    swap_class H E hs i L M hM
  have first : ofHom (cellNuHom E hs M) ≫
        (KK.res ((faceStabilizer G s)).toSubgroup).map (ofHom (cellBetaHom H E hs i L M Xt Y hY hcell hX hk)) =
      ofHom (swapHom H E hs i L M hM Measure.haar) ≫ F.map (ofHom (coordinateHom H i L)) ≫
        doubleCosetInclusion.{u,v} H (faceStabilizer G s) (cellTarget.{u,v} H i L) i :=
    cellNu_beta H E hs i L M Xt Y hY hcell hX hk hM
  unfold cellSquareLeft cellSquareRight
  exact adj.trans ((Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ (KK.res (faceStabilizer G s).toSubgroup).map ((ClosedInduction.indFunctor.{u,v} H μ).map y))
    first).trans (square_assemble _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      sw nb.symm word inat cnat cube ((suspensionN _).map_comp _ _))))

theorem cell_square_class
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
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
    (y : cellTarget.{u,v} H i L ⟶ A) :
    cellEquiv ℂ (faceStabilizer G s) (Finset.card s - 1) (A.ind H)
        ((cellStageIso E hs M).inv ≫ ofHom (cellBetaHom H E hs i L M Xt Y hY hcell hX hk) ≫
          (ClosedInduction.indFunctor.{u,v} H μ).map y) =
      (ofHom (inducedPull (G := ((faceStabilizer G s)).toSubgroup) (doubleCosetStabilizer H (faceStabilizer G s) i) (shiftedSpace H i L) M hM) ≫
        (ClosedInduction.indFunctor.{u,v} (G := ((faceStabilizer G s)).toSubgroup) (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar).map
          ((transportIso (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i) L).hom ≫
            (orbitPair H s i).functor.map
              (cellEquiv ℂ ((faceStabilizer H (orbitFace H s i))) (Finset.card (orbitFace H s i) - 1) A ((cellObjIso ℂ ((faceStabilizer H (orbitFace H s i))) (Finset.card (orbitFace H s i) - 1)).hom ≫ y)))) ≫
        summandMor H E hs i A := by
  have b : cellEquiv ℂ ((faceStabilizer H (orbitFace H s i))) (Finset.card (orbitFace H s i) - 1) A ((cellObjIso ℂ ((faceStabilizer H (orbitFace H s i))) (Finset.card (orbitFace H s i) - 1) (Y := L)).hom ≫ y) =
      compressionEquiv ((faceStabilizer H (orbitFace H s i))) (Finset.card (orbitFace H s i) - 1) (c0Obj ℂ (H := ((faceStabilizer H (orbitFace H s i))).toSubgroup) L) A y :=
    congrArg (compressionEquiv ((faceStabilizer H (orbitFace H s i))) (Finset.card (orbitFace H s i) - 1) (c0Obj ℂ (H := ((faceStabilizer H (orbitFace H s i))).toSubgroup) L) A)
      ((cellObjIso ℂ ((faceStabilizer H (orbitFace H s i))) (Finset.card (orbitFace H s i) - 1) (Y := L)).inv_hom_id_assoc y)
  rw [b]
  apply (desuspensionEquiv (Finset.card s - 1) (c0Obj ℂ (H := ((faceStabilizer G s)).toSubgroup) M)
    ((A.ind H).res ((faceStabilizer G s)).toSubgroup)).injective
  refine Eq.trans ((desuspensionEquiv (Finset.card s - 1) (c0Obj ℂ (H := ((faceStabilizer G s)).toSubgroup) M)
    ((A.ind H).res ((faceStabilizer G s)).toSubgroup)).apply_symm_apply _) ?_
  refine (cell_square_adjunction H E μ hs i A L M Xt Y hY hcell hX hk hM y).trans ?_
  unfold cellSquareRight summandMor
  exact (desuspensionEquiv_comp_map (Finset.card s - 1) _ (summandAlpha H E hs i A)
    (doubleCosetInclusion.{u,v} H (faceStabilizer G s) A i) (cubeWordIso.{u,v} H E hs i A).hom
    (desuspension_summandAlpha H E hs i A)).symm

end Bost.Simplicial
