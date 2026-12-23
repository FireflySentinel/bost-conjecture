module

public import Bost.Criterion.Simplicial.CellBijectiveColimitDefs
public import Bost.Criterion.Simplicial.CellBijectiveAdjunction

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise DirectSum

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction
  Criterion.Haar

universe u v

attribute [local instance] Top.group

theorem stage_word {K L : Type*} [Category K] [Category L] (σ : K ⥤ L) {a b c d e f : K}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (u : e ⟶ f) {T : L} (τ : σ.obj f ⟶ T) :
    σ.map p ≫ σ.map q ≫ σ.map (r ≫ s ≫ u) ≫ τ = σ.map ((p ≫ q ≫ r ≫ s) ≫ u) ≫ τ := by
  simp only [Functor.map_comp,Category.assoc]

theorem stage_induced {L M : Type*} [Category L] [Category M] (I : L ⥤ M) {a b c : L}
    (z : a ⟶ c) (u : a ⟶ b) (s : b ⟶ c) (hz : z = u ≫ s) (m : I.obj a ⟶ I.obj b)
    (hm : I.map u = m) {x y : M} (p : x ⟶ I.obj a) (k : I.obj c ⟶ y) :
    (p ≫ I.map z) ≫ k = (p ≫ m ≫ I.map s) ≫ k := by
  subst hz hm
  rw [I.map_comp]

theorem stage_beta {K L : Type*} [Category K] [Category L] (F : K ⥤ L) {a b : L} {x y z : K}
    (t : a ⟶ b) (p : b ⟶ F.obj x) (Q ρ : x ⟶ y) (u : y ⟶ z) (β : a ⟶ F.obj y)
    (hb : β = t ≫ p ≫ F.map ρ) (hq : Q = ρ) : β ≫ F.map u = t ≫ p ≫ F.map (Q ≫ u) := by
  subst hb hq
  simp only [Functor.map_comp,Category.assoc]

theorem stage_close {K L : Type*} [Category K] [Category L] (σ : K ⥤ L) {a b c d : K}
    (t : a ⟶ b) (p : b ⟶ c) (z : c ⟶ d) (β : a ⟶ d) (hβ : β = t ≫ p ≫ z) {T U : L}
    (s : σ.obj d ⟶ T) (k : T ⟶ U) (w : σ.obj b ⟶ U) (hw : w = (σ.map p ≫ σ.map z ≫ s) ≫ k) :
    σ.map t ≫ w = σ.map β ≫ s ≫ k := by
  subst hβ hw
  simp only [Functor.map_comp,Category.assoc]

theorem stage_three {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
    {a b c d : KK.Obj.{max u v} ℂ Γ} (f : EquivHom a b) (g : EquivHom b c) (h : EquivHom c d)
    (k : c ⟶ d) (hk : k = ofHom h) :
    ofHom (f.comp (g.comp h)) = ofHom f ≫ ofHom g ≫ k := by
  rw [hk,ofHom_comp,ofHom_comp]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance cellBijectiveStageVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveStageSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveStageLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance cellBijectiveStageSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveStageProper : ProperSMul H S := properSMul_of_map_closed H hH

local instance cellBijectiveStageOpenLocallyCompact (s : Finset V) :
    LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
  (faceStabilizer G s).isOpen.locallyCompactSpace

local instance cellBijectiveStageOpenSpace (s : Finset V) :
    ContinuousSMul (faceStabilizer G s).toSubgroup S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveStageOpenSpace' (s : Finset V) :
    ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveStageOpenProper (s : Finset V) :
    ProperSMul (faceStabilizer G s).toSubgroup S :=
  properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed

local instance cellBijectiveStageSubLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (faceStabilizer H (orbitFace H s i)).toSubgroup :=
  (faceStabilizer H (orbitFace H s i)).isOpen.locallyCompactSpace

local instance cellBijectiveStageSubSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (faceStabilizer H (orbitFace H s i)) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveStageStabilizerLocallyCompact (s : Finset V) (i : orbitIndex H s) :
    LocallyCompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  (doubleCosetStabilizer_isClosed H (faceStabilizer G s) i).locallyCompactSpace

local instance cellBijectiveStageStabilizerSpace (s : Finset V) (i : orbitIndex H s) :
    ContinuousSMul (doubleCosetStabilizer H (faceStabilizer G s) i) S :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
    continuous_snd⟩

local instance cellBijectiveStageStabilizerCompact (s : Finset V) (i : orbitIndex H s) :
    CompactSpace (doubleCosetStabilizer H (faceStabilizer G s) i) :=
  isCompact_doubleCosetStabilizer H s i

local instance cellBijectiveStageMeasurable (s : Finset V) (i : orbitIndex H s) :
    MeasurableSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := borel _

local instance cellBijectiveStageBorel (s : Finset V) (i : orbitIndex H s) :
    BorelSpace (doubleCosetStabilizer H (faceStabilizer G s) i) := ⟨rfl⟩

theorem orbit_square_stage [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
    (B : Obj.{max u v} ℂ H) {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s) (j : ℤ)
    (L : CellIndexSet (G := H) S (s := orbitFace H s i))
    (y : cellTarget.{u,v} H i L ⟶ sourceObject.{u,v} H B j) :
    orbitTopEquiv.{max u v,v} E (S := S) hs (targetIso.{u,v} H μ B j)
      (AddCommGroup.DirectLimit.of
        (fun l => ((system.{max u v,v} E (S := S) (coreType (G := G) (faceOrbit G s))).obj l ⟶
          coefficient.{max u v,v} (B.ind.{u,v} H) j))
        ((system.{max u v,v} E (S := S) (coreType (G := G) (faceOrbit G s))).precompose _)
        (colimitSaturation.{u,v} H E hs i L)
        (colimitElement.{u,v} H E μ B hs i j L (colimitCoefficient.{u,v} H E B hs i j L y))) =
      Top.map (G := (faceStabilizer G s).toSubgroup) S
        (summandMor.{u,v} H E hs i (sourceObject.{u,v} H B j))
        (inducedTop.{u,v} (G := (faceStabilizer G s).toSubgroup)
          (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar
          ((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i (sourceObject.{u,v} H B j)))
          (topTransport (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i)
            (orbitDegree.{u,v} H i (sourceObject.{u,v} H B j))
            (Top.stage L (orbitDegree.{u,v} H i (sourceObject.{u,v} H B j))
              (cellEquiv ℂ (faceStabilizer H (orbitFace H s i)) ((orbitFace H s i).card - 1)
                (sourceObject.{u,v} H B j)
                ((cellObjIso ℂ (faceStabilizer H (orbitFace H s i))
                  ((orbitFace H s i).card - 1)).hom ≫ y))))) := by
  let X := colimitTotal.{u,v} H E hs i L
  let Y := colimitSaturation.{u,v} H E hs i L
  have hX : ∀ w : CellSpace (E.restrict H) L, w.val ∈ X := colimitTotal_mem.{u,v} H E hs i L
  have hk : ∀ w : CellSpace (E.restrict H) L, support (E.restrict H) w.val.2 ∈
      (coreType (G := H) (faceOrbit H (orbitFace H s i))).set :=
    colimitTotal_support.{u,v} H E hs i L
  have hY : ∀ (g : G), ∀ a ∈ stageSet E H X, g • a ∈ Y := saturation_spec.{u,v} H E X
  let M₀ : CellIndexSet (G := G) S (s := s) := cellIndexOf.{max u v,v} E hs Y
  let M₁ := (exists_orbitStage (G := (faceStabilizer G s).toSubgroup)
    (doubleCosetStabilizer H (faceStabilizer G s) i) (shiftedSpace H i L)).choose
  have h₁ := (exists_orbitStage (G := (faceStabilizer G s).toSubgroup)
    (doubleCosetStabilizer H (faceStabilizer G s) i) (shiftedSpace H i L)).choose_spec
  let M : CellIndexSet (G := G) S (s := s) := M₀ ⊔ M₁
  have hM (c : (faceStabilizer G s).toSubgroup) (x : shiftedSpace H i L) : c • (x : S) ∈ M :=
    (show M₁ ≤ M from le_sup_right) (h₁ c x)
  have hcell (z : piece E Y (coreType (G := G) (faceOrbit G s))) : z.val.val ∈ E.cellSet s M :=
    ((exists_toCell E hs Y).choose_spec z).imp fun _ k =>
      ⟨k.1,(show M₀ ≤ M from le_sup_left) k.2⟩
  refine Eq.trans ?_ ((congrArg (Top.map (G := (faceStabilizer G s).toSubgroup) S
      (summandMor.{u,v} H E hs i (sourceObject.{u,v} H B j)))
    ((congrArg (inducedTop.{u,v} (G := (faceStabilizer G s).toSubgroup)
        (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar
        ((orbitPair H s i).functor.obj (orbitDegree.{u,v} H i (sourceObject.{u,v} H B j))))
      (topTransport_stage (orbitPair H s i) (orbitShift H s i) (orbitShift_smul H s i)
        (orbitDegree.{u,v} H i (sourceObject.{u,v} H B j)) L
        (cellEquiv ℂ (faceStabilizer H (orbitFace H s i)) ((orbitFace H s i).card - 1)
          (sourceObject.{u,v} H B j)
          ((cellObjIso ℂ (faceStabilizer H (orbitFace H s i))
            ((orbitFace H s i).card - 1)).hom ≫ y)))).trans
      (inducedTop_stage (G := (faceStabilizer G s).toSubgroup)
        (doubleCosetStabilizer H (faceStabilizer G s) i) Measure.haar _ (shiftedSpace H i L) M hM
        _))).trans (Top.map_stage _ _ _)).symm
  let w := colimitCoefficient.{u,v} H E B hs i j L y
  let t := colimitElement.{u,v} H E μ B hs i j L w
  change cellTopHom E (S := S) hs (targetIso.{u,v} H μ B j)
    (toCellColim E hs (coefficient.{max u v,v} (B.ind.{u,v} H) j)
      (AddCommGroup.DirectLimit.of _ _ Y t)) = _
  refine (congrArg (cellTopHom E (S := S) hs (targetIso.{u,v} H μ B j))
    ((toCellColim_of E hs (coefficient.{max u v,v} (B.ind.{u,v} H) j) Y t).trans
      (AddCommGroup.DirectLimit.of_f
        (G := fun l => ((cellSystem E (S := S) hs).obj l ⟶
          coefficient.{max u v,v} (B.ind.{u,v} H) j))
        (f := (cellSystem E (S := S) hs).precompose (coefficient.{max u v,v} (B.ind.{u,v} H) j))
        (show M₀ ≤ M from le_sup_left) _).symm)).trans
    ((cellTopHom_of E hs (targetIso.{u,v} H μ B j) M _).trans ?_)
  change cellClass (faceStabilizer G s) (s.card - 1) ((sourceObject.{u,v} H B j).ind.{u,v} H) M
    (cellCoefficientEquiv E hs (targetIso.{u,v} H μ B j) M _) = Top.stage M _ _
  refine congrArg (Top.stage M _) ?_
  refine Eq.trans ?_ (cell_square_class.{u,v} H E μ hs i (sourceObject.{u,v} H B j) L M X Y hY
    hcell hX hk hM y)
  refine congrArg (cellEquiv ℂ (faceStabilizer G s) (s.card - 1)
    ((sourceObject.{u,v} H B j).ind.{u,v} H)) ?_
  apply (cellCoefficientEquiv E hs (targetIso.{u,v} H μ B j) M).symm.injective
  refine ((cellCoefficientEquiv E hs (targetIso.{u,v} H μ B j) M).symm_apply_apply _).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => stab.map z ≫ (targetIso.{u,v} H μ B j).hom)
    ((cellStageIso E hs M).hom_inv_id_assoc _)).symm
  let F := ClosedInduction.indFunctor.{u,v} H μ
  let Q := ofHom (pieceRestriction H E s hs i X) ≫
    ofHom (toPieceMap (E.restrict H) (orbitFace_mem H E s i hs) L X hX hk) ≫
    (cellStageIso (E.restrict H) (orbitFace_mem H E s i hs) L).hom ≫
    (cellObjIso ℂ (faceStabilizer H (orbitFace H s i)) ((orbitFace H s i).card - 1)).hom
  have q : Q = ofHom (cellRho H E hs i L X hX hk) := by
    have mu : (cellStageIso (E.restrict H) (orbitFace_mem H E s i hs) L).hom ≫
          (cellObjIso ℂ (faceStabilizer H (orbitFace H s i)) ((orbitFace H s i).card - 1)).hom =
        ofHom (cellMuHom H E hs i L) := by
      change ofHom (cellStageHom (E.restrict H) (orbitFace_mem H E s i hs) L) ≫
          ofHom (inducedFunctions ℂ (faceStabilizer H (orbitFace H s i))) ≫
          indKKMap (faceStabilizer H (orbitFace H s i))
            (ofHom (cubeFunctions ℂ ((orbitFace H s i).card - 1))) = _
      rw [indKKMap_ofHom]
      exact ((ofHom_comp _ _).trans (congrArg _ (ofHom_comp _ _))).symm
    refine (congrArg (fun a => ofHom (pieceRestriction H E s hs i X) ≫
      ofHom (toPieceMap (E.restrict H) (orbitFace_mem H E s i hs) L X hX hk) ≫ a) mu).trans ?_
    exact ((ofHom_comp _ _).trans (congrArg _ (ofHom_comp _ _))).symm
  have v : stab.map (ofHom (pieceRestriction H E s hs i X)) ≫
        stab.map (ofHom (toPieceMap (E.restrict H) (orbitFace_mem H E s i hs) L X hX hk)) ≫ w =
      stab.map (Q ≫ y) ≫ (sourceIso.{u,v} H B j).hom :=
    stage_word stab _ _ _ _ y (sourceIso.{u,v} H B j).hom
  have p : (indStab.{u,v} H μ).map (stab.map (Q ≫ y)) = stab.map (F.map (Q ≫ y)) :=
    Stable.map_incl F (indSuspNatIso H μ) 0 (Q ≫ y)
  have t' : t = (stab.map (ofHom (piecePull E H (wholeType H s)
        (coreType (G := G) (faceOrbit G s)) (coreType_subgroup H (invariant_faceOrbit s)) X Y
        hY)) ≫ stab.map (F.map (Q ≫ y)) ≫ (indStab.{u,v} H μ).map (sourceIso.{u,v} H B j).hom) ≫
      (indCoefficient.{u,v} H μ B j).hom :=
    (show t = satHom.{u,v} H E μ (coreType_subgroup H (invariant_faceOrbit s))
        (coefficient.{max u v,v} B j) X
        (stab.map (ofHom (pieceRestriction.{max u v,v} H E s hs i X)) ≫
          stab.map (ofHom (toPieceMap.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs) L X
            hX hk)) ≫ w) ≫ (indCoefficient.{u,v} H μ B j).hom from rfl).trans
    ((congrArg (· ≫ (indCoefficient.{u,v} H μ B j).hom)
      (satHom_apply.{u,v} H E μ (coreType_subgroup H (invariant_faceOrbit s))
        (coefficient.{max u v,v} B j) X _)).trans
    (stage_induced (indStab.{u,v} H μ) _ (stab.map (Q ≫ y)) (sourceIso.{u,v} H B j).hom v _ p
      _ (indCoefficient.{u,v} H μ B j).hom))
  have beta : ofHom (cellBetaHom.{u,v} H E hs i L M X Y hY hcell hX hk) =
      ofHom (toCellMap E Y M hcell) ≫
        ofHom (piecePull E H (wholeType H s) (coreType (G := G) (faceOrbit G s))
          (coreType_subgroup H (invariant_faceOrbit s)) X Y hY) ≫
        F.map (ofHom (cellRho H E hs i L X hX hk)) :=
    stage_three (toCellMap E Y M hcell)
      (piecePull E H (wholeType H s) (coreType (G := G) (faceOrbit G s))
        (coreType_subgroup H (invariant_faceOrbit s)) X Y hY)
      (ClosedInduction.indHom H (cellRho H E hs i L X hX hk)) _
      (ClosedInduction.indFunctor_ofHom H μ (cellRho H E hs i L X hX hk))
  have r : (cellSystem E (S := S) hs).precompose (coefficient.{max u v,v} (B.ind.{u,v} H) j) M₀ M
        (show M₀ ≤ M from le_sup_left)
        (stab.map (ofHom (toCellMap E Y M₀ (exists_toCell E hs Y).choose_spec)) ≫ t) =
      stab.map (ofHom (toCellMap E Y M hcell)) ≫ t := by
    have l : ofHom (cellRestriction E hs (show M₀ ≤ M from le_sup_left)) ≫
          ofHom (toCellMap E Y M₀ (exists_toCell E hs Y).choose_spec) =
        ofHom (toCellMap E Y M hcell) :=
      (ofHom_comp _ _).symm.trans (congrArg ofHom (EquivHom.ext fun _ =>
        value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t)
      (((stab.map_comp _ _).symm.trans (congrArg stab.map l))))
  exact r.trans (stage_close stab _ _ (F.map (Q ≫ y)) _
    (stage_beta F _ _ Q _ y _ beta q) _ _ t t')

end Bost.Simplicial
