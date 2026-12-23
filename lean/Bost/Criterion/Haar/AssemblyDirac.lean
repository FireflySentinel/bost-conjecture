module

public import Bost.Criterion.Haar.AssemblyWeak
public import Bost.Criterion.Haar.LocalizingComparison
public import Bost.Criterion.Haar.RealLocalizingComparison
public import Bost.Criterion.Haar.RealReducedLift
public import Bost.KK.Orbit.ProperSourceDirac
public import Bost.KK.Orbit.ProperSourceOrthogonal

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.TopK.map Bost.Analytic.scalarQuotient HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK KK.Orbit Statement Analytic MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  (S : Type (max u v)) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {P A D : Obj.{max u v} ℂ G}

attribute [local instance] Top.group

theorem assembly_of_dirac_replacement
    (h : WeakVanishingAt.{max u v,v} ℂ μ)
    (d₁ : D ⟶ Obj.unit) (hd₁ : WeakMap d₁)
    (hD : compactInducedComplexLocalizing.{u,v} (Stable.mk KK.suspension D 0))
    (d : P ⟶ A) (hd : WeakMap d)
    (hP : compactInducedComplexLocalizing.{u,v} (Stable.mk KK.suspension P 0))
    (hr : Function.Bijective (((family μ S).transform (reducedComparisonNat μ 0)).assemble P)) :
    Function.Bijective (assembly μ S A) := by
  let i := reducedComparisonNat.{max u v,v} μ 0
  have hi : IsIso (i.app P) := reducedComparison_isIso_of_compactInducedLocalizing.{u,v} μ P hP 0
  have hc := (ConcreteCategory.isIso_iff_bijective (i.app P)).mp hi
  have he : (i.app P ∘ (family μ S).assemble P) =
      ((family μ S).transform i).assemble P :=
    funext fun x => (family μ S).factor_apply i x
  have q := (liftValue_bijective μ P).comp
    ((Function.Bijective.of_comp_iff' hc _).mp
      (show Function.Bijective (i.app P ∘ (family μ S).assemble P) by rw [he]; exact hr))
  have hp : Function.Bijective (assembly μ S P) := by
    unfold assembly
    exact q
  exact assembly_of_weak_map μ S h d hd
    (top_map_bijective_of_compactInduced_dirac S hd d₁ hd₁ hD) hp

omit [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] in
theorem real_assembly_of_dirac_replacement
    [NeZero (BottData.d ℝ)] [NeZero (BottData.c ℝ)]
    {P A : Obj.{max u v} ℝ G}
    (h : WeakVanishingAt.{max u v,v} ℝ μ)
    (hl : ∀ Y : CocompactSubspace G S, Orthogonal (spaceObj ℝ Y))
    (d : P ⟶ A) (hd : WeakMap d)
    (hP : Complexify.compactInducedRealLocalizing.{u,v} (Stable.mk KK.suspension P 0))
    (hr : Function.Bijective (((family μ S).assembly ≫ realReducedComparisonNat μ 0).app P)) :
    Function.Bijective (assembly μ S A) := by
  let i := (realReducedComparisonNat μ 0).app P
  have hc : Function.Bijective i :=
    realReducedComparisonApp_bijective μ 0 P (real_comparison_of_CI.{u,v} μ P hP 0)
  have hcomp : Function.Bijective (i ∘ (family μ S).assembly.app P) := hr
  have hp := (Function.Bijective.of_comp_iff' hc _).mp hcomp
  have he : Function.Bijective (Equiv.ulift.symm ∘ (family μ S).assemble P) := hp
  have q := (liftValue_bijective μ P).comp
    ((Function.Bijective.of_comp_iff' Equiv.ulift.symm.bijective _).mp he)
  have hq : Function.Bijective (assembly μ S P) := by
    unfold assembly
    exact q
  exact assembly_of_weak_map μ S h d hd
    (Top.map_bijective_of_weak S hd hl (fun Y => orthogonal_susp (hl Y))) hq

end Bost.Criterion.Haar
