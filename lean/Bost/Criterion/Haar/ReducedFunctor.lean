module

public import Bost.Criterion.Haar.ReducedComparison
public import Bost.Criterion.Haar.Homotopy
public import Bost.LocallyCompact.HaarReducedKHomotopy

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
  Bost.Analytic.BanachAlgebraObject.kFunctor

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open Analytic Statement LocallyCompact KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {X Y Z : Obj.{u} ℂ G}

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

theorem reducedHomotopyInvariant (j : ℤ) : HomotopyInvariant (reducedFunctor.{u,v} μ j) := by
  intro X Y H hH he
  let : PartialOrder (X : Obj.{u} ℂ G).alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (X : Obj.{u} ℂ G).alg.carrier := CStarAlgebra.spectralOrderedRing _
  let p (t : Set.Icc (0 : ℝ) 1) : EquivHom (X : Obj.{u} ℂ G) Y := ⟨H t, he t⟩
  have hp : Continuous fun z : Set.Icc (0 : ℝ) 1 × reducedCarrier μ X =>
      reducedCrossed μ (p z.1) z.2 :=
    continuous_reducedHaarFamilyAt μ H he hH
  have h := path_eq (X := reducedAlgebra μ X) (Y := reducedAlgebra μ Y) j
    (fun t => reducedAlgebraMap μ (p t)) hp
  exact h

end Bost.Criterion.Haar
