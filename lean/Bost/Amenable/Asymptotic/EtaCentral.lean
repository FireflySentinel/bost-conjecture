module

public import Bost.Amenable.Asymptotic.EtaModule
public import Bost.Amenable.Asymptotic.EtaGeneric

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace HilbertObj

variable {B : Obj.{u} ℂ G} (E : HilbertObj B)

theorem exists_centralAsymptoticMorphism [IsTopologicalGroup G] [LocallyCompactSpace G]
    {A : Type*} [NonUnitalCStarAlgebra A] (s : A → E.module.hilbert.adjointable)
    (hsc : ∀ a, Continuous fun g : G => multiplierAction E.module g (s a))
    (hmul : ∀ a b, s (a * b) - s a * s b ∈ range E.compactsInclusion)
    (hadd : ∀ a b, s (a + b) - (s a + s b) ∈ range E.compactsInclusion)
    (hsmul : ∀ (c : ℂ) a, s (c • a) - c • s a ∈ range E.compactsInclusion)
    (hstar : ∀ a, s (star a) - star (s a) ∈ range E.compactsInclusion)
    (αA : IsometricAction ℂ G A)
    (hsg : ∀ g a, multiplierAction E.module g (s a) - s (αA g a) ∈ range E.compactsInclusion)
    (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion (range s)) :
    ∃ φ : AsymptoticMorphism (suspensionAction αA 1) E.compacts.alg.action,
      ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
        E.compactsInclusion (φ.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) * s a)
        atTop (𝓝 0) :=
  exists_centralAsymptoticMorphism_adjointable E.module.hilbert E.compacts.alg
    (multiplierAction E.module) E.compactsInclusion E.compactsInclusion_injective
    E.exists_compactsInclusion_mul E.compactsInclusion_equivariant s hsc hmul hadd hsmul hstar αA
    hsg w

end HilbertObj

end Bost.Asymptotic
