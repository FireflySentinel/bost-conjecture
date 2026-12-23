module

public import Bost.Amenable.Asymptotic.UnitHomotopy
public import Bost.Analytic.HilbertModuleComplete
public import Definitions.Statement.Algebra
public import Bost.KK.Object

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {C : Type*} [NonUnitalCStarAlgebra C] (N : HilbertModule ℂ C)
  (B : GAlgebra.{u} ℂ G) [B.action.StronglyContinuous]
  (αM : IsometricAction ℂ G N.adjointable) [αM.PreservesStar]
  (ι : B.carrier →⋆ₙₐ[ℂ] N.adjointable)

theorem eqvGen_homotopy_adjointable {A : Type*} [NonUnitalCStarAlgebra A]
    (hι : Function.Injective ι)
    (hideal : ∀ (m : N.adjointable) (k : B.carrier), ∃ k' : B.carrier, ι k' = m * ι k)
    (hιg : ∀ g k, ι (B.action g k) = αM g (ι k)) (s : A → N.adjointable)
    (hsc : ∀ a, Continuous fun g : G => αM g (s a))
    (hmul : ∀ a b, s (a * b) - s a * s b ∈ range ι)
    (hadd : ∀ a b, s (a + b) - (s a + s b) ∈ range ι)
    (hsmul : ∀ (c : ℂ) a, s (c • a) - c • s a ∈ range ι)
    (hstar : ∀ a, s (star a) - star (s a) ∈ range ι) (αA : IsometricAction ℂ G A)
    (hsg : ∀ g a, αM g (s a) - s (αA g a) ∈ range ι) {S : Set N.adjointable}
    (hS : range s ⊆ S) (u u' : QuasicentralUnit B.action ι S)
    (φ φ' : AsymptoticMorphism (suspensionAction αA 1) B.action)
    (h : ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
      ι (φ.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f) (ι (u.unit t)) * s a) atTop (𝓝 0))
    (h' : ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
      ι (φ'.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f) (ι (u'.unit t)) * s a) atTop (𝓝 0)) :
    Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ φ' :=
  eqvGen_homotopy_of_centralUnits B.action αM ι hι hideal hιg s hsc hmul hadd hsmul hstar αA hsg
    hS u u' φ φ' h h'

end Bost.Asymptotic
