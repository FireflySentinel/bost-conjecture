module

public import Bost.Amenable.Asymptotic.QuasicentralExistence
public import Bost.Amenable.Asymptotic.Extension
public import Bost.Analytic.HilbertModuleComplete
public import Definitions.Statement.Algebra
public import Bost.KK.Object

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {C : Type*} [NonUnitalCStarAlgebra C] (N : HilbertModule ℂ C)
  (B : GAlgebra.{u} ℂ G) [B.action.StronglyContinuous]
  (αM : IsometricAction ℂ G N.adjointable) [αM.PreservesStar]
  (ι : B.carrier →⋆ₙₐ[ℂ] N.adjointable)

theorem exists_quasicentralUnit_adjointable [T2Space G] [SecondCountableTopology G]
    [SeparableSpace B.carrier] (hι : Function.Injective ι)
    (hideal : ∀ (m : N.adjointable) (k : B.carrier), ∃ k' : B.carrier, ι k' = m * ι k)
    (hιg : ∀ g k, ι (B.action g k) = αM g (ι k)) (S : Set N.adjointable) (hS : IsSeparable S)
    (hSc : ∀ m ∈ S, Continuous fun g : G => αM g m) :
    Nonempty (QuasicentralUnit B.action ι S) :=
  exists_quasicentralUnit B.action αM ι hι hideal hιg S hS hSc

theorem exists_centralAsymptoticMorphism_adjointable {A : Type*} [NonUnitalCStarAlgebra A]
    (hι : Function.Injective ι)
    (hideal : ∀ (m : N.adjointable) (k : B.carrier), ∃ k' : B.carrier, ι k' = m * ι k)
    (hιg : ∀ g k, ι (B.action g k) = αM g (ι k)) (s : A → N.adjointable)
    (hsc : ∀ a, Continuous fun g : G => αM g (s a))
    (hmul : ∀ a b, s (a * b) - s a * s b ∈ range ι)
    (hadd : ∀ a b, s (a + b) - (s a + s b) ∈ range ι)
    (hsmul : ∀ (c : ℂ) a, s (c • a) - c • s a ∈ range ι)
    (hstar : ∀ a, s (star a) - star (s a) ∈ range ι) (αA : IsometricAction ℂ G A)
    (hsg : ∀ g a, αM g (s a) - s (αA g a) ∈ range ι)
    (w : QuasicentralUnit B.action ι (range s)) :
    ∃ φ : AsymptoticMorphism (suspensionAction αA 1) B.action,
      ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
        ι (φ.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (ι (w.unit t)) * s a) atTop (𝓝 0) :=
  exists_centralAsymptoticMorphism B.action αM ι hι hideal hιg s hsc hmul hadd hsmul hstar αA hsg w

end Bost.Asymptotic
