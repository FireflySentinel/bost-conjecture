module

public import Bost.Criterion.Gamma.ProperDescentStage
public import Bost.Criterion.Gamma.ProperDescentGlue

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.Criterion.Haar Bost.Criterion.Haar.Top

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  {D : Obj.{max u v} ℂ G}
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

def properDescentMap : (reducedLift.{max u v,v} μ 0).obj D →+ Top.space S D :=
  glue (I := Compacts X)
    (A := fun C => (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C))
    (fun C => ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C))).hom)
    (fun C => stageValue θ φ hφ μ α C)
    (fun _ _ h => ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceTransition θ h))).hom)
    (fun _ _ h y => map_pieceIncl_transition θ μ h y)
    (fun _ _ h y => stageValue_transition θ φ hφ μ α hnat hres h y)
    (exists_piece θ μ)
    (fun C C' y y' h => stageValue_unique θ φ hφ μ α hnat hres C C' y y' h)

theorem properDescentMap_map (C : Compacts X)
    (y : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C)) :
    properDescentMap θ φ hφ μ α hnat hres
        ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C)) y) =
      stageValue θ φ hφ μ α C y := by
  unfold properDescentMap
  exact glue_incl (I := Compacts X)
    (A := fun C => (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C))
    (fun C => ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C))).hom)
    (fun C => stageValue θ φ hφ μ α C) _ _ _ _ _ C y

end Bost.Criterion.Gamma
