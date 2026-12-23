module

public import Bost.Criterion.Gamma.ProperDescentMap

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.Criterion.Haar Bost.Criterion.Haar.Top

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  {D E : Obj.{max u v} ℂ G}
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {X : Type (max u v)} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
  (θ : CentralAction D X) (φ : C(X,S))
  (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  (α : ∀ (E : Obj.{max u v} ℂ G) (L : CocompactSubspace G S), CentralAction E L →
    ((reducedLift.{max u v,v} μ 0).obj E →+ (spaceObj.{max u v,v} ℂ L ⟶ E)))
  (hnat : ∀ (E E' : Obj.{max u v} ℂ G) (L : CocompactSubspace G S) (σ : CentralAction E L)
    (σ' : CentralAction E' L) (f : EquivHom E E'),
    (∀ (h : C₀(L,ℂ)) (e : E.alg.carrier), f.toHom ((σ.hom h).fst e) = (σ'.hom h).fst (f.toHom e)) →
      ∀ z : (reducedLift.{max u v,v} μ 0).obj E,
        α E' L σ' ((reducedLift.{max u v,v} μ 0).map (ofHom f) z) = α E L σ z ≫ ofHom f)
  (hres : ∀ (E : Obj.{max u v} ℂ G) (L M : CocompactSubspace G S) (h : L ≤ M)
    (σ : CentralAction E L) (σ' : CentralAction E M),
    (∀ a : C₀(M,ℂ), σ'.hom a = σ.hom ((restrict (𝕜 := ℂ) h).toHom a)) →
      ∀ z : (reducedLift.{max u v,v} μ 0).obj E,
        α E M σ' z = ofHom (restrict (𝕜 := ℂ) h) ≫ α E L σ z)

attribute [local instance] Top.group
attribute [local irreducible] HomotopyGroup.commGroup reducedLift reducedFamily
  OAI.WeakPureInfiniteness.spatialAmbientCStar

def properFactorHom (C : Compacts X) (j : EquivHom E D)
    (hmem : ∀ e : E.alg.carrier, j.toHom e ∈ (θ.supportStage (pieceOpen (G := G) C)).algebra) :
    EquivHom E (pieceObj (G := G) θ C) :=
  { toHom :=
      { toFun := fun a => ⟨j.toHom a, hmem a⟩
        map_zero' := Subtype.ext (map_zero j.toHom)
        map_add' := fun a b => Subtype.ext (map_add j.toHom a b)
        map_mul' := fun a b => Subtype.ext (map_mul j.toHom a b)
        map_smul' := fun c a => Subtype.ext (map_smul j.toHom c a)
        map_star' := fun a => Subtype.ext (map_star j.toHom a) }
    equivariant := fun g a => Subtype.ext (j.equivariant g a) }

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X] [MeasurableSpace G]
  [BorelSpace G] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
theorem ofHom_properFactorHom (C : Compacts X) (j : EquivHom E D)
    (hmem : ∀ e : E.alg.carrier, j.toHom e ∈ (θ.supportStage (pieceOpen (G := G) C)).algebra) :
    ofHom (properFactorHom θ C j hmem) ≫ ofHom (pieceIncl (G := G) θ C) = ofHom j := by
  have he : (properFactorHom θ C j hmem).comp (pieceIncl (G := G) θ C) = j :=
    EquivHom.ext fun _ => rfl
  exact (ofHom_comp _ _).symm.trans (congrArg ofHom he)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X] in
theorem reducedLift_map_properFactorHom (C : Compacts X) (j : EquivHom E D)
    (hmem : ∀ e : E.alg.carrier, j.toHom e ∈ (θ.supportStage (pieceOpen (G := G) C)).algebra)
    (y : (reducedLift.{max u v,v} μ 0).obj E) :
    (reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C))
        ((reducedLift.{max u v,v} μ 0).map (ofHom (properFactorHom θ C j hmem)) y) =
      (reducedLift.{max u v,v} μ 0).map (ofHom j) y := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ofHom_properFactorHom]

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [BottData ℂ]
  [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
theorem properFactorHom_intertwine (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) (σ : CentralAction E L) (j : EquivHom E D)
    (hmem : ∀ e : E.alg.carrier, j.toHom e ∈ (θ.supportStage (pieceOpen (G := G) C)).algebra)
    (hint : ∀ (h : C₀(L,ℂ)) (e : E.alg.carrier), ∃ g : C₀(X,ℂ),
      (∀ t ∈ (univ : Set G) • (C : Set X), ∀ ht : φ t ∈ L, g t = h ⟨φ t, ht⟩) ∧
        j.toHom ((σ.hom h).fst e) = (θ.hom g).fst (j.toHom e))
    (h : C₀(L,ℂ)) (e : E.alg.carrier) :
    (properFactorHom θ C j hmem).toHom ((σ.hom h).fst e) =
      ((pieceAction θ φ hφ C L hL).hom h).fst ((properFactorHom θ C j hmem).toHom e) := by
  obtain ⟨g, hg, he⟩ := hint h e
  have hl : (θ.hom g).fst (j.toHom e) = (θ.hom (pieceLift φ hφ C L hL h)).fst (j.toHom e) := by
    refine piece_apply_congr θ C _ _ (fun t ht => ?_) _ (hmem e)
    rw [hg t ht (piece_mem_target φ hφ C L hL t ht), pieceLift_apply φ hφ C L hL h t ht]
  exact Subtype.ext (he.trans (hl.trans
    (pieceAction_coe θ φ hφ C L hL h ((properFactorHom θ C j hmem).toHom e)).symm))

theorem properDescentMap_factor (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) (σ : CentralAction E L) (j : EquivHom E D)
    (hmem : ∀ e : E.alg.carrier, j.toHom e ∈ (θ.supportStage (pieceOpen (G := G) C)).algebra)
    (hint : ∀ (h : C₀(L,ℂ)) (e : E.alg.carrier), ∃ g : C₀(X,ℂ),
      (∀ t ∈ (univ : Set G) • (C : Set X), ∀ ht : φ t ∈ L, g t = h ⟨φ t, ht⟩) ∧
        j.toHom ((σ.hom h).fst e) = (θ.hom g).fst (j.toHom e))
    (y : (reducedLift.{max u v,v} μ 0).obj E) :
    properDescentMap θ φ hφ μ α hnat hres ((reducedLift.{max u v,v} μ 0).map (ofHom j) y) =
      Top.stage L D (α E L σ y ≫ ofHom j) :=
  (congrArg (properDescentMap θ φ hφ μ α hnat hres)
      (reducedLift_map_properFactorHom θ μ C j hmem y)).symm.trans
    ((properDescentMap_map θ φ hφ μ α hnat hres C
        ((reducedLift.{max u v,v} μ 0).map (ofHom (properFactorHom θ C j hmem)) y)).trans
      ((stageOf_eq θ φ hφ μ α hres C L hL _).symm.trans
        ((stageOf_apply θ φ hφ μ α C L hL _).trans
          (congrArg (Top.stage L D)
            ((congrArg (· ≫ ofHom (pieceIncl (G := G) θ C))
                (hnat _ _ L σ (pieceAction θ φ hφ C L hL) (properFactorHom θ C j hmem)
                  (properFactorHom_intertwine θ φ hφ C L hL σ j hmem hint) y)).trans
              ((Category.assoc _ _ _).trans
                (congrArg (α E L σ y ≫ ·) (ofHom_properFactorHom θ C j hmem))))))))

end Bost.Criterion.Gamma
