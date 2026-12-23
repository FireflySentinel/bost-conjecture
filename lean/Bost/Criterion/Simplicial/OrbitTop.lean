module

public import Bost.Criterion.Simplicial.CellIso
public import Bost.Criterion.Simplicial.CellStage
public import Bost.Criterion.Simplicial.Orbit

@[expose] public noncomputable section

open CategoryTheory Set Topology
open scoped Classical ZeroAtInfty

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement LocallyCompact MeyerNest Criterion.Haar

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {s : Finset V} (hs : s ∈ E.faces) {M M' : Stabilized.{u,v} (G := G)} {C C' : Obj.{u} ℂ G}
  (e : stab.obj C ≅ M) (e' : stab.obj C' ≅ M')

local notation "U" => faceStabilizer G s

local instance orbitTopContinuousSMul : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local notation "B" => cellSystem E (S := S) hs

attribute [local instance] Top.group

def cellCoefficientEquiv (L : CellIndexSet (G := G) S (s := s)) :
    (stab.obj (cellObj E S L) ⟶ M) ≃+
      (c0Obj ℂ (H := G) (Induce U (CubeProduct (s.card - 1) L)) ⟶ C) :=
  AddEquiv.symm
    (AddEquiv.ofBijective
      (AddMonoidHom.mk' (fun y => stab.map ((cellStageIso E hs L).hom ≫ y) ≫ e.hom)
        fun a b => by
          rw [Preadditive.comp_add,Functor.map_add,Preadditive.add_comp])
      ⟨fun a b h => (cancel_epi (cellStageIso E hs L).hom).mp
          (stab.map_injective ((cancel_mono e.hom).mp h)),
        fun x => ⟨(cellStageIso E hs L).inv ≫ stab.preimage (x ≫ e.inv),by
          change stab.map ((cellStageIso E hs L).hom ≫ (cellStageIso E hs L).inv ≫
            stab.preimage (x ≫ e.inv)) ≫ e.hom = x
          rw [Iso.hom_inv_id_assoc,Functor.map_preimage,Category.assoc,e.inv_hom_id,
            Category.comp_id]⟩⟩)

omit [ProperSMul G S] in
theorem cellCoefficientEquiv_symm (L : CellIndexSet (G := G) S (s := s))
    (y : c0Obj ℂ (H := G) (Induce U (CubeProduct (s.card - 1) L)) ⟶ C) :
    (cellCoefficientEquiv E hs e L).symm y =
      stab.map ((cellStageIso E hs L).hom ≫ y) ≫ e.hom := rfl

omit [ProperSMul G S] in
theorem cellCoefficientEquiv_restrict {L L' : CellIndexSet (G := G) S (s := s)} (h : L ≤ L')
    (x : stab.obj (cellObj E S L) ⟶ M) :
    cellCoefficientEquiv E hs e L' (stab.map (ofHom (cellRestriction E hs h)) ≫ x) =
      ofHom (cellRestrict U (s.card - 1) h) ≫ cellCoefficientEquiv E hs e L x := by
  obtain ⟨y,rfl⟩ := (cellCoefficientEquiv E hs e L).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  refine (cellCoefficientEquiv E hs e L').symm.injective ?_
  rw [AddEquiv.symm_apply_apply,cellCoefficientEquiv_symm,cellCoefficientEquiv_symm,
    ← Category.assoc,← Functor.map_comp,← Category.assoc,← Category.assoc,
    cellStageIso_natural E hs L h]
  rfl

def cellTopStage (L : CellIndexSet (G := G) S (s := s)) :
    (stab.obj (cellObj E S L) ⟶ M) →+
      Top.space (G := U) S ((C.res (faceStabilizer G s).toSubgroup).suspN (7*(s.card - 1))) :=
  (cellClass U (s.card - 1) C L).comp (cellCoefficientEquiv E hs e L).toAddMonoidHom

omit [ProperSMul G S] in
theorem cellTopStage_restrict {L L' : CellIndexSet (G := G) S (s := s)} (h : L ≤ L')
    (x : stab.obj (cellObj E S L) ⟶ M) :
    cellTopStage E hs e L' ((B).precompose M L L' h x) = cellTopStage E hs e L x := by
  change cellClass U (s.card - 1) C L'
      (cellCoefficientEquiv E hs e L' (stab.map (ofHom (cellRestriction E hs h)) ≫ x)) =
    cellClass U (s.card - 1) C L (cellCoefficientEquiv E hs e L x)
  rw [cellCoefficientEquiv_restrict]
  exact cellClass_restrict U (s.card - 1) C h _

def cellTopHom : (B).Colim M →+
    Top.space (G := U) S ((C.res (faceStabilizer G s).toSubgroup).suspN (7*(s.card - 1))) :=
  AddCommGroup.DirectLimit.lift _ _ _ (cellTopStage E hs e)
    (fun _ _ h x => cellTopStage_restrict E hs e h x)

omit [ProperSMul G S] in
theorem cellTopHom_of (L : CellIndexSet (G := G) S (s := s))
    (x : stab.obj (cellObj E S L) ⟶ M) :
    cellTopHom E hs e (AddCommGroup.DirectLimit.of (fun l => ((B).obj l ⟶ M))
        ((B).precompose M) L x) = cellTopStage E hs e L x :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

omit [ProperSMul G S] in
theorem cellTopHom_bijective : Function.Bijective (cellTopHom E (S := S) hs e) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x => ?_,fun z => ?_⟩
  · induction x using AddCommGroup.DirectLimit.induction_on with
    | ih L x =>
      intro h
      replace h : cellTopStage E hs e L x = 0 := (cellTopHom_of E hs e L x).symm.trans h
      obtain ⟨L',k,hz⟩ := cellClass_eq_zero U (s.card - 1) C L
        (cellCoefficientEquiv E hs e L x) h
      have hr : (B).precompose M L L' k x = 0 := by
        exact (cellCoefficientEquiv E hs e L').injective
          (((cellCoefficientEquiv_restrict E hs e k x).trans hz).trans (map_zero _).symm)
      rw [← AddCommGroup.DirectLimit.of_f (G := fun l => ((B).obj l ⟶ M))
        (f := (B).precompose M) k x,hr,map_zero]
  · obtain ⟨L,y,hy⟩ := cellClass_surjective U (s.card - 1) C z
    refine ⟨AddCommGroup.DirectLimit.of (fun l => ((B).obj l ⟶ M)) ((B).precompose M) L
      ((cellCoefficientEquiv E hs e L).symm y),(cellTopHom_of E hs e L _).trans ?_⟩
    change cellClass U (s.card - 1) C L
      (cellCoefficientEquiv E hs e L ((cellCoefficientEquiv E hs e L).symm y)) = z
    rw [AddEquiv.apply_symm_apply,hy]

def orbitTopEquiv :
    (system E (S := S) (coreType (G := G) (faceOrbit G s))).Colim M ≃+
      Top.space (G := U) S ((C.res (faceStabilizer G s).toSubgroup).suspN (7*(s.card - 1))) :=
  (cellColimIso E hs M).trans
    (AddEquiv.ofBijective (cellTopHom E (S := S) hs e) (cellTopHom_bijective E hs e))

omit [ProperSMul G S] in
include e' in
theorem cellTopHom_coefficient (f : M ⟶ M') (g : C ⟶ C') (h : stab.map g ≫ e'.hom = e.hom ≫ f)
    (z : (B).Colim M) :
    cellTopHom E hs e' ((B).post f z) =
      Top.map (G := U) S
        ((suspensionN (7*(s.card - 1))).map
          ((KK.res (faceStabilizer G s).toSubgroup).map g))
        (cellTopHom E hs e z) := by
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih L x =>
    have k : cellCoefficientEquiv E hs e' L (x ≫ f) =
        cellCoefficientEquiv E hs e L x ≫ g := by
      obtain ⟨y,rfl⟩ := (cellCoefficientEquiv E hs e L).symm.surjective x
      rw [AddEquiv.apply_symm_apply]
      refine (cellCoefficientEquiv E hs e' L).symm.injective ?_
      rw [AddEquiv.symm_apply_apply,cellCoefficientEquiv_symm,cellCoefficientEquiv_symm,
        Category.assoc,← h,← Category.assoc,← Functor.map_comp,Category.assoc]
    rw [InverseSystem.post_of]
    refine (cellTopHom_of E hs e' L (x ≫ f)).trans
      (Eq.trans ?_ (congrArg _ (cellTopHom_of E hs e L x)).symm)
    exact (congrArg (cellClass U (s.card - 1) C' L) k).trans
      (cellClass_coeff U (s.card - 1) g L _)

end Bost.Simplicial
