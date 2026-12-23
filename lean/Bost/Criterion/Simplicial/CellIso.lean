module

public import Bost.Criterion.Simplicial.CellColimit

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
open scoped Classical ZeroAtInfty

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {s : Finset V} (hs : s ∈ E.faces) (M : Stabilized.{u,v} (G := G))

local notation "Φ" => coreType (G := G) (faceOrbit G s)

local notation "A" => system E (S := S) (coreType (G := G) (faceOrbit G s))

local notation "B" => cellSystem E (S := S) hs

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace V] [DiscreteTopology V] [Countable V] [ContinuousSMul G V]
  [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [ContinuousSMul G S] in
theorem properSMul_of_map_closed (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ProperSMul H S := by
  have := hH
  infer_instance

include hs in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Countable V]
  [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [ContinuousSMul G S] in
theorem exists_toCell (X : Total E (S := S)) :
    ∃ L : CellIndexSet (G := G) S (s := s), ∀ z : piece E X Φ, z.val.val ∈ E.cellSet s L := by
  have : IsClosed ((faceStabilizer G s).toSubgroup : Set G) := (faceStabilizer G s).isClosed
  have : ProperSMul (faceStabilizer G s) S :=
    properSMul_of_map_closed (faceStabilizer G s).toSubgroup this
  obtain ⟨L,hL⟩ := E.exists_cellSet_superset hs X
  refine ⟨L,fun z => hL z.val.val z.val.prop ?_⟩
  obtain ⟨g,hg⟩ := piece_support E hs z
  have hg' : support E z.val.val.2 = s.image (g • ·) := hg.symm
  refine ⟨g,fun v => ?_⟩
  rw [← hg',mem_support]
  exact ⟨ne_of_gt,fun k => lt_of_le_of_ne (z.val.val.2.prop.1 v) (Ne.symm k)⟩

include hs in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Countable V]
  [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S] in
theorem exists_toPiece (L : CellIndexSet (G := G) S (s := s)) :
    ∃ X : Total E (S := S), (∀ w : CellSpace E L, w.val ∈ X) ∧
      ∀ w : CellSpace E L, support E w.val.2 ∈ (coreType (G := G) (faceOrbit G s)).set := by
  obtain ⟨X,hX⟩ := E.exists_cocompact_superset L
  refine ⟨X,fun w => hX w.prop,fun w => ?_⟩
  rw [core_faceOrbit E hs]
  exact cellSet_support E L w.prop

instance cellIndexSet_nonempty : Nonempty (CellIndexSet (G := G) S (s := s)) :=
  ⟨⟨∅,fun _ _ h => h,isClosed_empty,⟨∅,isCompact_empty,empty_subset _⟩⟩⟩

def cellIndexOf (X : Total E (S := S)) : CellIndexSet (G := G) S (s := s) :=
  (exists_toCell E hs X).choose

def totalIndexOf (L : CellIndexSet (G := G) S (s := s)) : Total E (S := S) :=
  (exists_toPiece E hs L).choose

def toCellMap (X : Total E (S := S)) (L : CellIndexSet (G := G) S (s := s))
    (h : ∀ z : piece E X Φ, z.val.val ∈ E.cellSet s L) :
    EquivHom (cellObj E S L) (obj E X Φ) :=
  closedRestrict (G := G) ⟨fun z => (⟨z.val.val,h z⟩ : CellSpace E L),
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    (fun _ _ => Subtype.ext rfl) (toCell_closed E h)

def toPieceMap (L : CellIndexSet (G := G) S (s := s)) (X : Total E (S := S))
    (h : ∀ w : CellSpace E L, w.val ∈ X)
    (k : ∀ w : CellSpace E L, support E w.val.2 ∈ (coreType (G := G) (faceOrbit G s)).set) :
    EquivHom (obj E X Φ) (cellObj E S L) :=
  closedRestrict (G := G) (Y := piece E X Φ) (Y' := CellSpace E L)
    ⟨fun w => ⟨⟨w.val,h w⟩,k w⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    (fun _ _ => Subtype.ext (Subtype.ext rfl)) (toPiece_closed E hs h k)

theorem of_eq_of_level {J : Type u} [Preorder J] (F : InverseSystem J
    (Stabilized.{u,v} (G := G))) {i j k : J} (hi : i ≤ k) (hj : j ≤ k) (x : F.obj i ⟶ M)
    (y : F.obj j ⟶ M) (h : F.map i k hi ≫ x = F.map j k hj ≫ y) :
    AddCommGroup.DirectLimit.of (fun l => (F.obj l ⟶ M)) (F.precompose M) i x =
      AddCommGroup.DirectLimit.of (fun l => (F.obj l ⟶ M)) (F.precompose M) j y := by
  refine (AddCommGroup.DirectLimit.of_f (G := fun l => (F.obj l ⟶ M)) hi x).symm.trans (Eq.trans ?_
    (AddCommGroup.DirectLimit.of_f (G := fun l => (F.obj l ⟶ M)) hj y))
  exact congrArg _ h

theorem chain_eq {C : Type*} [Category C] {a b c d e f : C} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d)
    (k : a ⟶ e) (l : e ⟶ d) (x : d ⟶ f) (h : (p ≫ q) ≫ r = k ≫ l) :
    p ≫ q ≫ r ≫ x = k ≫ l ≫ x := by
  have h' := congrArg (· ≫ x) h
  simpa only [Category.assoc] using h'

theorem chain_eq_one {C : Type*} [Category C] {a b c d f : C} (p : a ⟶ b) (q : b ⟶ c)
    (r : c ⟶ d) (k : a ⟶ d) (x : d ⟶ f) (h : (p ≫ q) ≫ r = k) : p ≫ q ≫ r ≫ x = k ≫ x := by
  rw [← h,Category.assoc,Category.assoc]

def toCellColim : (A).Colim M →+ (B).Colim M :=
  AddCommGroup.DirectLimit.lift _ _ _
    (fun X => (AddCommGroup.DirectLimit.of (fun L => (B).obj L ⟶ M) ((B).precompose M)
      (cellIndexOf E hs X)).comp
        (AddMonoidHom.mk' (fun x : (A).obj X ⟶ M =>
          stab.map (ofHom (toCellMap E X _ (exists_toCell E hs X).choose_spec)) ≫ x)
          fun _ _ => Preadditive.comp_add _ _ _ _ _ _))
    (fun X X' k x => by
      refine of_eq_of_level M (B) (le_sup_right : cellIndexOf E hs X' ≤
          cellIndexOf E hs X ⊔ cellIndexOf E hs X') (le_sup_left) _ _ ?_
      change (B).map _ _ _ ≫ (stab.map (ofHom (toCellMap E X' (cellIndexOf E hs X')
            (exists_toCell E hs X').choose_spec)) ≫ (A).map X X' k ≫ x) =
        (B).map _ _ _ ≫ (stab.map (ofHom (toCellMap E X (cellIndexOf E hs X)
            (exists_toCell E hs X).choose_spec)) ≫ x)
      refine chain_eq _ _ _ _ _ x ?_
      simp only [system,cellSystem,← Functor.map_comp,← ofHom_comp]
      exact congrArg (fun f => stab.map (ofHom f)) (EquivHom.ext fun _ =>
        value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)))

def fromCellColim : (B).Colim M →+ (A).Colim M :=
  AddCommGroup.DirectLimit.lift _ _ _
    (fun L => (AddCommGroup.DirectLimit.of (fun X => (A).obj X ⟶ M) ((A).precompose M)
      (totalIndexOf E hs L)).comp
        (AddMonoidHom.mk' (fun x : (B).obj L ⟶ M =>
          stab.map (ofHom (toPieceMap E hs L _ (exists_toPiece E hs L).choose_spec.1
            (exists_toPiece E hs L).choose_spec.2)) ≫ x)
          fun _ _ => Preadditive.comp_add _ _ _ _ _ _))
    (fun L L' k x => by
      refine of_eq_of_level M (A) (le_sup_right : totalIndexOf E hs L' ≤
          totalIndexOf E hs L ⊔ totalIndexOf E hs L') (le_sup_left) _ _ ?_
      change (A).map _ _ _ ≫ (stab.map (ofHom (toPieceMap E hs L' (totalIndexOf E hs L')
            (exists_toPiece E hs L').choose_spec.1 (exists_toPiece E hs L').choose_spec.2)) ≫
              (B).map L L' k ≫ x) =
        (A).map _ _ _ ≫ (stab.map (ofHom (toPieceMap E hs L (totalIndexOf E hs L)
            (exists_toPiece E hs L).choose_spec.1 (exists_toPiece E hs L).choose_spec.2)) ≫ x)
      refine chain_eq _ _ _ _ _ x ?_
      simp only [system,cellSystem,← Functor.map_comp,← ofHom_comp]
      exact congrArg (fun f => stab.map (ofHom f)) (EquivHom.ext fun _ =>
        value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)))

theorem toCellColim_of (X : Total E (S := S)) (x : (A).obj X ⟶ M) :
    toCellColim E hs M (AddCommGroup.DirectLimit.of (fun l => ((A).obj l ⟶ M))
      ((A).precompose M) X x) =
    AddCommGroup.DirectLimit.of (fun l => ((B).obj l ⟶ M)) ((B).precompose M)
      (cellIndexOf E hs X)
      (stab.map (ofHom (toCellMap E X _ (exists_toCell E hs X).choose_spec)) ≫ x) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

theorem fromCellColim_of (L : CellIndexSet (G := G) S (s := s)) (x : (B).obj L ⟶ M) :
    fromCellColim E hs M (AddCommGroup.DirectLimit.of (fun l => ((B).obj l ⟶ M))
      ((B).precompose M) L x) =
    AddCommGroup.DirectLimit.of (fun l => ((A).obj l ⟶ M)) ((A).precompose M)
      (totalIndexOf E hs L)
      (stab.map (ofHom (toPieceMap E hs L _ (exists_toPiece E hs L).choose_spec.1
        (exists_toPiece E hs L).choose_spec.2)) ≫ x) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

theorem from_toCellColim (x : (A).Colim M) :
    fromCellColim E hs M (toCellColim E hs M x) = x := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih X x =>
    rw [toCellColim_of,fromCellColim_of]
    refine of_eq_of_level M (A) (le_sup_left : totalIndexOf E hs (cellIndexOf E hs X) ≤
      totalIndexOf E hs (cellIndexOf E hs X) ⊔ X) (le_sup_right) _ _ ?_
    refine chain_eq_one _ _ _ _ x ?_
    simp only [system,← Functor.map_comp,← ofHom_comp]
    exact congrArg (fun f => stab.map (ofHom f)) (EquivHom.ext fun _ =>
      value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))

theorem to_fromCellColim (x : (B).Colim M) :
    toCellColim E hs M (fromCellColim E hs M x) = x := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih L x =>
    rw [fromCellColim_of,toCellColim_of]
    refine of_eq_of_level M (B) (le_sup_left : cellIndexOf E hs (totalIndexOf E hs L) ≤
      cellIndexOf E hs (totalIndexOf E hs L) ⊔ L) (le_sup_right) _ _ ?_
    refine chain_eq_one _ _ _ _ x ?_
    simp only [cellSystem,← Functor.map_comp,← ofHom_comp]
    exact congrArg (fun f => stab.map (ofHom f)) (EquivHom.ext fun _ =>
      value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))

def cellColimIso : (A).Colim M ≃+ (B).Colim M where
  toFun := toCellColim E hs M
  invFun := fromCellColim E hs M
  left_inv := from_toCellColim E hs M
  right_inv := to_fromCellColim E hs M
  map_add' := map_add _

end Bost.Simplicial
