module

public import Bost.Amenable.Asymptotic.EvenEta
public import Bost.Analytic.HilbertModuleComplete
public import Bost.KK.Object

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {C : Type*} [NonUnitalCStarAlgebra C] (N : HilbertModule ℂ C)
  (B : GAlgebra.{u} ℂ G) [B.action.StronglyContinuous] [SeparableSpace B.carrier]
  (αM : IsometricAction ℂ G N.adjointable) [αM.PreservesStar]
  (ι : B.carrier →⋆ₙₐ[ℂ] N.adjointable)

theorem exists_evenAsymptoticMorphism_adjointable {A : Type*} [NonUnitalCStarAlgebra A]
    [SeparableSpace A] (hι : Function.Injective ι)
    (hideal : ∀ (m : N.adjointable) (k : B.carrier), ∃ k' : B.carrier, ι k' = m * ι k)
    (hιg : ∀ g k, ι (B.action g k) = αM g (ι k)) (αA : IsometricAction ℂ G A)
    [αA.StronglyContinuous] [αA.PreservesStar] (π : A →⋆ₙₐ[ℂ] N.adjointable)
    (hπg : ∀ g a, αM g (π a) = π (αA g a)) (F : N.adjointable)
    (hiso : ∀ a, π a * (star F * F - 1) ∈ range ι)
    (hcoiso : ∀ a, π a * (F * star F - 1) ∈ range ι)
    (htr : ∀ g a, π a * (αM g F - F) ∈ range ι) (hcomm : ∀ a, π a * F - F * π a ∈ range ι)
    (hcont : ∀ a, Continuous fun g : G => π a * (αM g F - F)) :
    ∃ (s : Susp 1 A → N.adjointable) (w : QuasicentralUnit B.action ι (range π ∪ range s))
      (φ : AsymptoticMorphism (suspensionAction (suspensionAction αA 1) 1) B.action),
      (∀ x y, s (x * y) - s x * s y ∈ range ι) ∧
      (∀ x y, s (x + y) - (s x + s y) ∈ range ι) ∧
      (∀ (c : ℂ) x, s (c • x) - c • s x ∈ range ι) ∧
      (∀ x, s (star x) - star (s x) ∈ range ι) ∧
      (∀ a, s (scalarCoefficientSection circleGenerator a) - (F - 1) * π a ∈ range ι) ∧
      ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 A), Tendsto (fun t =>
        ι (φ.map t (scalarCoefficientSection f x)) -
          cfc (extendZero cubeCoordinate f) (ι (w.unit t)) * s x) atTop (𝓝 0) :=
  exists_evenAsymptoticMorphism B.action αM ι hι hideal hιg αA π hπg F hiso hcoiso htr hcomm
    hcont

end Bost.Asymptotic
