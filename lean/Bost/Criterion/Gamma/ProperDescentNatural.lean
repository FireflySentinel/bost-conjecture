module

public import Bost.Criterion.Gamma.ProperDescentMap
public import Bost.Criterion.Gamma.ProperDescentGlue

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.Criterion.Haar Bost.Criterion.Haar.Top

universe u v

attribute [local instance] Top.group
attribute [local irreducible] HomotopyGroup.commGroup reducedLift reducedFamily
  OAI.WeakPureInfiniteness.spatialAmbientCStar

section PieceHom

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] {D D' : Obj.{max u v} ℂ G}
  {X : Type (max u v)} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (θ : CentralAction D X) (θ' : CentralAction D' X) (f : EquivHom D D')
  (hf : ∀ (g : C₀(X,ℂ)) (d : D.alg.carrier),
    f.toHom ((θ.hom g).fst d) = (θ'.hom g).fst (f.toHom d))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] in
include hf in
theorem mapsTo_supportStage (C : Compacts X) :
    MapsTo f.toHom (θ.supportStage (pieceOpen (G := G) C)).algebra
      (θ'.supportStage (pieceOpen (G := G) C)).algebra := by
  have hl : MapsTo f.toHom (θ.localSupport (pieceOpen (G := G) C))
      (θ'.localSupport (pieceOpen (G := G) C)) := by
    intro a ha
    change a ∈ Submodule.span ℂ (θ.supportSet (pieceOpen (G := G) C)) at ha
    change f.toHom a ∈ Submodule.span ℂ (θ'.supportSet (pieceOpen (G := G) C))
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, e, rfl⟩ := hx
      rw [hf]
      exact Submodule.subset_span ⟨g, hg, _, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  exact hl.closure (AddMonoidHomClass.continuous_of_bound f.toHom 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le f.toHom x).trans_eq (one_mul _).symm)

def pieceHom (C : Compacts X) :
    EquivHom (pieceObj (G := G) θ C) (pieceObj (G := G) θ' C) where
  toHom :=
    { toFun := fun a => ⟨f.toHom a.1, mapsTo_supportStage θ θ' f hf C a.2⟩
      map_zero' := Subtype.ext (map_zero f.toHom)
      map_add' := fun a b => Subtype.ext (map_add f.toHom a.1 b.1)
      map_mul' := fun a b => Subtype.ext (map_mul f.toHom a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul f.toHom c a.1)
      map_star' := fun a => Subtype.ext (map_star f.toHom a.1) }
  equivariant g a := Subtype.ext (f.equivariant g a.1)

theorem ofHom_pieceHom (C : Compacts X) :
    ofHom (pieceHom θ θ' f hf C) ≫ ofHom (pieceIncl (G := G) θ' C) =
      ofHom (pieceIncl (G := G) θ C) ≫ ofHom f := by
  have he : (pieceHom θ θ' f hf C).comp (pieceIncl (G := G) θ' C) =
      (pieceIncl (G := G) θ C).comp f := by
    refine EquivHom.ext fun x => ?_
    obtain ⟨x, hx⟩ := x
    rfl
  exact (ofHom_comp _ _).symm.trans ((congrArg ofHom he).trans (ofHom_comp _ _))

end PieceHom

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  {D D' : Obj.{max u v} ℂ G}
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {X : Type (max u v)} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
  (θ : CentralAction D X) (θ' : CentralAction D' X) (φ : C(X,S))
  (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
  (f : EquivHom D D')
  (hf : ∀ (g : C₀(X,ℂ)) (d : D.alg.carrier),
    f.toHom ((θ.hom g).fst d) = (θ'.hom g).fst (f.toHom d))

omit [SecondCountableTopology G] [T2Space G] in
theorem pieceHom_action (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) (a : C₀(L,ℂ)) (e : (pieceObj (G := G) θ C).alg.carrier) :
    (pieceHom θ θ' f hf C).toHom (((pieceAction θ φ hφ C L hL).hom a).fst e) =
      ((pieceAction θ' φ hφ C L hL).hom a).fst ((pieceHom θ θ' f hf C).toHom e) :=
  Subtype.ext ((congrArg f.toHom (pieceAction_coe θ φ hφ C L hL a e)).trans
    ((hf (pieceLift φ hφ C L hL a) e.1).trans
      (pieceAction_coe θ' φ hφ C L hL a ((pieceHom θ θ' f hf C).toHom e)).symm))

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  (α : ∀ (E : Obj.{max u v} ℂ G) (L : CocompactSubspace G S), CentralAction E L →
    ((reducedLift.{max u v,v} μ 0).obj E →+ (spaceObj.{max u v,v} ℂ L ⟶ E)))
  (hnat : ∀ (E E' : Obj.{max u v} ℂ G) (L : CocompactSubspace G S) (σ : CentralAction E L)
    (σ' : CentralAction E' L) (f : EquivHom E E'),
    (∀ (h : C₀(L,ℂ)) (e : E.alg.carrier), f.toHom ((σ.hom h).fst e) = (σ'.hom h).fst (f.toHom e)) →
      ∀ z : (reducedLift.{max u v,v} μ 0).obj E,
        α E' L σ' ((reducedLift.{max u v,v} μ 0).map (ofHom f) z) = α E L σ z ≫ ofHom f)

include hnat in
theorem stageValue_natural (C : Compacts X)
    (y : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C)) :
    stageValue θ' φ hφ μ α C
        ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceHom θ θ' f hf C)) y) =
      Top.map S (ofHom f) (stageValue θ φ hφ μ α C y) := by
  let L := pieceTarget (G := G) φ C
  have h1 := hnat _ _ L (pieceAction θ φ hφ C L (pieceTarget_mem φ C))
    (pieceAction θ' φ hφ C L (pieceTarget_mem φ C)) (pieceHom θ θ' f hf C)
    (pieceHom_action θ θ' φ hφ f hf C L (pieceTarget_mem φ C)) y
  have h4 : stageValue θ' φ hφ μ α C
        ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceHom θ θ' f hf C)) y) =
      Top.stage L D' (α (pieceObj (G := G) θ' C) L (pieceAction θ' φ hφ C L (pieceTarget_mem φ C))
        ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceHom θ θ' f hf C)) y) ≫
          ofHom (pieceIncl (G := G) θ' C)) := rfl
  have h5 : Top.map S (ofHom f) (stageValue θ φ hφ μ α C y) =
      Top.stage L D' ((α (pieceObj (G := G) θ C) L (pieceAction θ φ hφ C L (pieceTarget_mem φ C)) y ≫
        ofHom (pieceIncl (G := G) θ C)) ≫ ofHom f) := rfl
  rw [h4, h5, h1, Category.assoc, Category.assoc, ofHom_pieceHom]

variable
  (hres : ∀ (E : Obj.{max u v} ℂ G) (L M : CocompactSubspace G S) (h : L ≤ M)
    (σ : CentralAction E L) (σ' : CentralAction E M),
    (∀ a : C₀(M,ℂ), σ'.hom a = σ.hom ((restrict (𝕜 := ℂ) h).toHom a)) →
      ∀ z : (reducedLift.{max u v,v} μ 0).obj E,
        α E M σ' z = ofHom (restrict (𝕜 := ℂ) h) ≫ α E L σ z)

include hf in
theorem properDescentMap_natural (z : (reducedLift.{max u v,v} μ 0).obj D) :
    properDescentMap θ' φ hφ μ α hnat hres ((reducedLift.{max u v,v} μ 0).map (ofHom f) z) =
      Top.map S (ofHom f) (properDescentMap θ φ hφ μ α hnat hres z) := by
  refine glue_natural (I := Compacts X)
    (incl := fun C y => (reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C)) y)
    (val := fun C y => stageValue θ φ hφ μ α C y)
    (incl' := fun C y => (reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ' C)) y)
    (val' := fun C y => stageValue θ' φ hφ μ α C y)
    (g := fun w => properDescentMap θ φ hφ μ α hnat hres w)
    (g' := fun w => properDescentMap θ' φ hφ μ α hnat hres w)
    (fun C y => properDescentMap_map θ φ hφ μ α hnat hres C y)
    (fun C y => properDescentMap_map θ' φ hφ μ α hnat hres C y)
    (fun w => exists_piece θ μ w)
    (fun w => (reducedLift.{max u v,v} μ 0).map (ofHom f) w)
    (fun w => Top.map S (ofHom f) w)
    (fun C y => (reducedLift.{max u v,v} μ 0).map (ofHom (pieceHom θ θ' f hf C)) y)
    (fun C y => ?_)
    (fun C y => stageValue_natural θ θ' φ hφ f hf μ α hnat C y) z
  dsimp only
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ofHom_pieceHom]

end Bost.Criterion.Gamma
