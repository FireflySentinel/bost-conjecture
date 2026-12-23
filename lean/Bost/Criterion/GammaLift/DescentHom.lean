module

public import Bost.Criterion.Gamma.Descent
public import Bost.Criterion.Gamma.DescentNatural

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped ZeroAtInfty Pointwise

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement LocallyCompact Haar TopSide Criterion.Haar
  Criterion.Haar.Top Criterion.Gamma Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

set_option allowUnsafeReducibility true

attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.Analytic.NonUnitalK Bost.Analytic.BanachAlgebraObject.kFunctor
  Bost.Criterion.Gamma.descentInverse

def descentHom (E : Obj.{max u v} ℂ G) (L : CocompactSubspace G S) (σ : CentralAction E L) :
    (reducedLift.{max u v,v} μ 0).obj E →+ (spaceObj.{max u v,v} ℂ L ⟶ E) :=
  AddMonoidHom.mk' (descentInverse.{u,v} μ E L σ) (descentAdditive.{u,v} μ E L σ)

theorem descentHom_natural (E E' : Obj.{max u v} ℂ G) (L : CocompactSubspace G S)
    (σ : CentralAction E L) (σ' : CentralAction E' L) (f : EquivHom E E')
    (hf : ∀ (h : C₀(L, ℂ)) (e : E.alg.carrier),
      f.toHom ((σ.hom h).fst e) = (σ'.hom h).fst (f.toHom e))
    (z : (reducedLift.{max u v,v} μ 0).obj E) :
    descentHom μ E' L σ' ((reducedLift.{max u v,v} μ 0).map (ofHom f) z) =
      descentHom μ E L σ z ≫ ofHom f :=
  descentNatural.{u,v} μ E E' L σ σ' f hf z

theorem descentHom_restrict (E : Obj.{max u v} ℂ G) (L M : CocompactSubspace G S) (h : L ≤ M)
    (σ : CentralAction E L) (σ' : CentralAction E M)
    (hσ : ∀ a : C₀(M, ℂ), σ'.hom a = σ.hom ((Criterion.Haar.restrict.{max u v,v} (𝕜 := ℂ) h).toHom a))
    (z : (reducedLift.{max u v,v} μ 0).obj E) :
    descentHom μ E M σ' z = ofHom (Criterion.Haar.restrict.{max u v,v} (𝕜 := ℂ) h) ≫ descentHom μ E L σ z :=
  descentRestrict.{u,v} μ E L M h σ σ' hσ z

end Bost.Criterion.GammaLift
