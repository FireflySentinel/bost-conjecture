module

public import Bost.Criterion.Gamma.ProperDescentNatural
public import Definitions.BottInst

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.Criterion.Haar Bost.Criterion.Haar.Top

universe u v

attribute [local instance] Top.group

set_option allowUnsafeReducibility true
attribute [local irreducible] HomotopyGroup.commGroup reducedLift reducedFamily
  OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

theorem properDescentMap_natural_hom {D D' : Obj.{max u v} ℂ G} {X : Type (max u v)} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MulAction G X]
    [ContinuousSMul G X] [ProperSMul G X] (θ : CentralAction D X) (θ' : CentralAction D' X)
    (φ : C(X,S)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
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
    (f : EquivHom D D')
    (hf : ∀ (g : C₀(X,ℂ)) (d : D.alg.carrier), f.toHom ((θ.hom g).fst d) = (θ'.hom g).fst (f.toHom d))
    (m : D ⟶ D') (hm : m = ofHom f) (z : (reducedLift.{max u v,v} μ 0).obj D) :
    properDescentMap.{u,v} θ' φ hφ μ α hnat hres ((reducedLift.{max u v,v} μ 0).map m z) =
      Top.map S m (properDescentMap.{u,v} θ φ hφ μ α hnat hres z) := by
  subst hm
  exact properDescentMap_natural.{u,v} θ θ' φ hφ f hf μ α hnat hres z

end Bost.Criterion.Gamma
