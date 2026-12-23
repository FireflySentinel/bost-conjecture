module

public import Bost.Criterion.Haar.LocalizingBijective
public import Bost.Criterion.Haar.TopExact
public import Bost.Criterion.Haar.Assembly

@[expose] public noncomputable section
attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  (S : Type (max u v)) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local instance] Top.group

theorem reducedAssembly_bijective_of_compactInducedLocalizing
    (hCI : ∀ (L : Subgroup G) (hL : IsCompact (L : Set G)) (B : Obj.{max u v} ℂ L),
      letI := hL.isClosed
      Function.Bijective
        (((family μ S).transform (reducedComparisonNat μ 0)).assemble (B.ind L)))
    (hsum : ∀ (I : Type) [Countable I] (X : I → Obj.{max u v} ℂ G),
      PreservesColimit (Discrete.functor X) (Top.functor S))
    (P : Obj.{max u v} ℂ G)
    (hP : compactInducedComplexLocalizing.{u,v} (Stable.mk KK.suspension P 0)) :
    Function.Bijective (((family μ S).transform (reducedComparisonNat μ 0)).assemble P) := by
  have hW : ConeExact (reducedLift.{max u v,v} (G := G) μ 0) := by
    intro A B g
    exact reducedLift_cone_exact μ 0 g
  have hV : ConeExact (Top.functor S :
      Obj.{max u v} ℂ G ⥤ AddCommGrpCat.{max (max u v + 1) v}) := by
    intro A B g
    exact Top.coneExact S g
  exact bijective_of_compactInducedLocalizing.{u,v,max u v,max (u+1) (v+1)}
    (V := Top.functor S) (W := reducedLift.{max u v,v} μ 0)
    (fun A => ((family μ S).transform (reducedComparisonNat.{max u v,v} μ 0)).assemble A)
    (fun f x => ((family μ S).transform (reducedComparisonNat.{max u v,v} μ 0)).naturality f x)
    @hV @hW hsum (fun I _ X => reducedLift_preserves.{max u v,v} μ 0 X) hCI P hP

end Bost.Criterion.Haar
