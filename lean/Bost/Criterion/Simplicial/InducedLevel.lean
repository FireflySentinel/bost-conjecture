module

public import Bost.Criterion.Simplicial.InducedPiece
public import Bost.Criterion.Simplicial.InducedStab
public import Bost.Criterion.Simplicial.Subgroup

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

local instance inducedLevelLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedLevelSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance inducedLevelVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedLevelSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

def saturation (X : Total (G := H) (E.restrict H) (S := S)) : Total (G := G) E (S := S) :=
  (exists_saturation E H X).choose

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Countable V]
  [LocallyCompactSpace S] [SecondCountableTopology S] hH [MeasurableSpace H] [BorelSpace H] in
theorem saturation_spec (X : Total (G := H) (E.restrict H) (S := S)) :
    ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ saturation H E X :=
  (exists_saturation E H X).choose_spec

section Level

variable {Φ : CellType H V} {Ψ : CellType G V} (hs : ∀ s, s ∈ Φ.set ↔ s ∈ Ψ.set)
  (M : Stabilized.{max u v,v} (G := H))

def levelHom (X : Total (G := H) (E.restrict H) (S := S)) (Z : Total (G := G) E (S := S))
    (h : ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ Z) :
    ((system (E.restrict H) (S := S) Φ).obj X ⟶ M) →+
      ((system E (S := S) Ψ).obj Z ⟶ (indStab.{u,v} H μ).obj M) :=
  AddMonoidHom.mk' (fun x => stab.map (ofHom (piecePull E H Φ Ψ hs X Z h)) ≫
      (indStab.{u,v} H μ).map x) fun a b => by
    rw [Functor.map_add]
    exact Preadditive.comp_add _ _ _ _ _ _

theorem level_independent (X : Total (G := H) (E.restrict H) (S := S))
    (Z Z' : Total (G := G) E (S := S)) (h : ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ Z)
    (h' : ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ Z')
    (x : (system (E.restrict H) (S := S) Φ).obj X ⟶ M) :
    AddCommGroup.DirectLimit.of (fun l => ((system E (S := S) Ψ).obj l ⟶
        (indStab.{u,v} H μ).obj M)) ((system E Ψ).precompose _) Z
        (levelHom H E μ hs M X Z h x) =
      AddCommGroup.DirectLimit.of (fun l => ((system E (S := S) Ψ).obj l ⟶
        (indStab.{u,v} H μ).obj M)) ((system E Ψ).precompose _) Z'
        (levelHom H E μ hs M X Z' h' x) := by
  have key (A B : Total (G := G) E (S := S)) (k : A ≤ B)
      (a : ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ A)
      (b : ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ B) :
      AddCommGroup.DirectLimit.of (fun l => ((system E (S := S) Ψ).obj l ⟶
          (indStab.{u,v} H μ).obj M)) ((system E Ψ).precompose _) A
          (levelHom H E μ hs M X A a x) =
        AddCommGroup.DirectLimit.of (fun l => ((system E (S := S) Ψ).obj l ⟶
          (indStab.{u,v} H μ).obj M)) ((system E Ψ).precompose _) B
          (levelHom H E μ hs M X B b x) := by
    refine (AddCommGroup.DirectLimit.of_f (G := fun l => ((system E (S := S) Ψ).obj l ⟶
      (indStab.{u,v} H μ).obj M)) (f := (system E Ψ).precompose _) k _).symm.trans
      (congrArg _ ?_)
    have w : stab.map (ofHom (restrictMap E Ψ k)) ≫
        stab.map (ofHom (piecePull E H Φ Ψ hs X A a)) =
        stab.map (ofHom (piecePull E H Φ Ψ hs X B b)) :=
      (stab.map_comp _ _).symm.trans (congrArg stab.map ((ofHom_comp _ _).symm.trans
        (congrArg ofHom (piecePull_stage E H Φ Ψ hs X A a B k b))))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (indStab.{u,v} H μ).map x) w)
  have j : ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ Z ⊔ Z' :=
    fun g y hy => (show Z ≤ Z ⊔ Z' from le_sup_left) (h g y hy)
  exact (key Z (Z ⊔ Z') le_sup_left h j).trans
    (key Z' (Z ⊔ Z') le_sup_right h' j).symm

def satHom (X : Total (G := H) (E.restrict H) (S := S)) :
    ((system (E.restrict H) (S := S) Φ).obj X ⟶ M) →+
      ((system E (S := S) Ψ).obj (saturation H E X) ⟶ (indStab.{u,v} H μ).obj M) :=
  levelHom H E μ hs M X (saturation H E X) (saturation_spec H E X)

theorem satHom_apply (X : Total (G := H) (E.restrict H) (S := S))
    (x : (system (E.restrict H) (S := S) Φ).obj X ⟶ M) :
    satHom H E μ hs M X x =
      stab.map (ofHom (piecePull E H Φ Ψ hs X _ (saturation_spec H E X))) ≫
        (indStab.{u,v} H μ).map x := rfl

def levelStage (X : Total (G := H) (E.restrict H) (S := S)) :
    ((system (E.restrict H) (S := S) Φ).obj X ⟶ M) →+
      (system E (S := S) Ψ).Colim ((indStab.{u,v} H μ).obj M) :=
  (AddCommGroup.DirectLimit.of (fun l => ((system E (S := S) Ψ).obj l ⟶
    (indStab.{u,v} H μ).obj M)) ((system E Ψ).precompose _) (saturation H E X)).comp
    (levelHom H E μ hs M X _ (saturation_spec H E X))

theorem levelStage_eq (X : Total (G := H) (E.restrict H) (S := S))
    (Z : Total (G := G) E (S := S)) (h : ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ Z)
    (x : (system (E.restrict H) (S := S) Φ).obj X ⟶ M) :
    levelStage H E μ hs M X x =
      AddCommGroup.DirectLimit.of (fun l => ((system E (S := S) Ψ).obj l ⟶
        (indStab.{u,v} H μ).obj M)) ((system E Ψ).precompose _) Z
        (levelHom H E μ hs M X Z h x) :=
  level_independent H E μ hs M X _ Z (saturation_spec H E X) h x

theorem levelStage_restrict (X X' : Total (G := H) (E.restrict H) (S := S)) (k : X ≤ X')
    (x : (system (E.restrict H) (S := S) Φ).obj X ⟶ M) :
    levelStage H E μ hs M X' ((system (E.restrict H) Φ).precompose M X X' k x) =
      levelStage H E μ hs M X x := by
  have h (g : G) (y) (hy : y ∈ stageSet E H X) : g • y ∈ saturation H E X' :=
    saturation_spec H E X' g y (k hy)
  refine Eq.trans ?_ (levelStage_eq H E μ hs M X _ h x).symm
  refine congrArg (AddCommGroup.DirectLimit.of (fun l => ((system E (S := S) Ψ).obj l ⟶
    (indStab.{u,v} H μ).obj M)) ((system E Ψ).precompose _) (saturation H E X')) ?_
  change stab.map (ofHom (piecePull E H Φ Ψ hs X' _ (saturation_spec H E X'))) ≫
      (indStab.{u,v} H μ).map (stab.map (ofHom (restrictMap (E.restrict H) Φ k)) ≫ x) =
    stab.map (ofHom (piecePull E H Φ Ψ hs X _ h)) ≫ (indStab.{u,v} H μ).map x
  have w : stab.map (ofHom (piecePull E H Φ Ψ hs X' _ (saturation_spec H E X'))) ≫
      stab.map (ofHom (indHom H (restrictMap (E.restrict H) Φ k))) =
      stab.map (ofHom (piecePull E H Φ Ψ hs X _ h)) :=
    (stab.map_comp _ _).symm.trans (congrArg stab.map ((ofHom_comp _ _).symm.trans
      (congrArg ofHom (piecePull_source E H Φ Ψ hs X _ h k (saturation_spec H E X')))))
  refine (congrArg (stab.map (ofHom (piecePull E H Φ Ψ hs X' _ (saturation_spec H E X'))) ≫ ·)
    (((indStab.{u,v} H μ).map_comp _ _).trans
      (congrArg (· ≫ (indStab.{u,v} H μ).map x) (indStab_ofHom H μ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (indStab.{u,v} H μ).map x) w)

def levelMap : (system (E.restrict H) (S := S) Φ).Colim M →+
    (system E (S := S) Ψ).Colim ((indStab.{u,v} H μ).obj M) :=
  AddCommGroup.DirectLimit.lift _ _ _ (levelStage H E μ hs M)
    (fun X X' k x => levelStage_restrict H E μ hs M X X' k x)

theorem levelMap_of (X : Total (G := H) (E.restrict H) (S := S))
    (x : (system (E.restrict H) (S := S) Φ).obj X ⟶ M) :
    levelMap H E μ hs M (AddCommGroup.DirectLimit.of
        (fun l => ((system (E.restrict H) (S := S) Φ).obj l ⟶ M))
        ((system (E.restrict H) Φ).precompose M) X x) =
      AddCommGroup.DirectLimit.of (fun l => ((system E (S := S) Ψ).obj l ⟶
        (indStab.{u,v} H μ).obj M)) ((system E Ψ).precompose _) (saturation H E X)
        (satHom H E μ hs M X x) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

end Level


end Bost.Simplicial
