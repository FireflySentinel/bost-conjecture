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
  {D D' E : Obj.{max u v} ℂ G}
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {X : Type (max u v)} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
  (θ : CentralAction D X) (θ' : CentralAction D' X) (φ : C(X,S))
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

theorem assemble_properDescentMap
    (hsec : ∀ (E : Obj.{max u v} ℂ G) (L : CocompactSubspace G S) (σ : CentralAction E L)
      (z : (reducedLift.{max u v,v} μ 0).obj E),
      (reducedFamily.{u,v} μ S).assemble E (Top.stage L E (α E L σ z)) = z)
    (z : (reducedLift.{max u v,v} μ 0).obj D) :
    (reducedFamily.{u,v} μ S).assemble D (properDescentMap θ φ hφ μ α hnat hres z) = z :=
  Exists.elim (exists_piece θ μ z) fun C h => Exists.elim h fun y hz =>
    (congrArg (fun w => (reducedFamily.{u,v} μ S).assemble D (properDescentMap θ φ hφ μ α hnat hres w)) hz).symm.trans
      ((congrArg ((reducedFamily.{u,v} μ S).assemble D)
          (properDescentMap_map θ φ hφ μ α hnat hres C y)).trans
        (((reducedFamily.{u,v} μ S).naturality (ofHom (pieceIncl (G := G) θ C))
            (Top.stage (pieceTarget (G := G) φ C) (pieceObj (G := G) θ C)
              (α _ (pieceTarget (G := G) φ C)
                (pieceAction θ φ hφ C (pieceTarget (G := G) φ C) (pieceTarget_mem φ C)) y))).trans
          ((congrArg ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C)))
              (hsec (pieceObj (G := G) θ C) (pieceTarget (G := G) φ C)
                (pieceAction θ φ hφ C (pieceTarget (G := G) φ C) (pieceTarget_mem φ C)) y)).trans hz)))

end Bost.Criterion.Gamma
