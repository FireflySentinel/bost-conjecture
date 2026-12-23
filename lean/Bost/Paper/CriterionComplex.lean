module

public import Bost.Paper.Criterion
public import Bost.Criterion.Haar.AssemblyDirac
public import Bost.Criterion.Haar.AssemblyLocalizing
public import Bost.MeyerNest.AlmostConnectedDirac
public import Bost.MeyerNest.AmenableLocalizing

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Paper

open KK Statement Analytic LocallyCompact MeyerNest Criterion.Haar Amenable.HigsonKasparov

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.TopK.K Bost.Analytic.NonUnitalK HomotopyGroup.commGroup Bost.TopK.map
  Bost.Analytic.nonUnitalKComparisonMap

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]

attribute [local instance] Top.group

theorem separableAssemblyAt_complex
    (h : WeakVanishingAt.{max u v,v} ℂ μ)
    (hHK : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H], InvariantRUCMean H →
      ∃ P : ProperSupportedObject.{0,0} H,
        ∃ b : (Obj.unit : Obj.{0} ℂ H) ⟶ P.obj.susp,
          ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _)
    (hCI : ∀ (S : Type (max u v)) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
      [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S],
      IsEGModel G S → ∀ (L : Subgroup G) (hL : IsCompact (L : Set G)) (B : Obj.{max u v} ℂ L),
        letI := hL.isClosed
        Function.Bijective
          (((family μ S).transform (reducedComparisonNat μ 0)).assemble (B.ind L)))
    (hsum : ∀ (S : Type (max u v)) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
      [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S],
      IsEGModel G S → ∀ (I : Type) [Countable I] (X : I → Obj.{max u v} ℂ G),
        PreservesColimit (Discrete.functor X) (Top.functor S)) :
    SeparableAssemblyAt.{max u v,v} ℂ μ := by
  have hAmenable := amenable_compactInducedLocalizing hHK
  intro S _ _ _ _ _ _ _ hS Y
  refine (exists_complexDiracMap_of_amenable.{u,v} hAmenable
    (Obj.unit : Obj.{max u v} ℂ G)).elim fun D h₁ => h₁.elim fun d₁ h₁ => ?_
  refine (exists_complexDiracMap_of_amenable.{u,v} hAmenable Y).elim fun P h₂ =>
    h₂.elim fun d h₂ => ?_
  exact assembly_of_dirac_replacement μ S h d₁ h₁.2 h₁.1 d h₂.2 h₂.1
    (reducedAssembly_bijective_of_compactInducedLocalizing μ S (hCI S hS) (hsum S hS) P h₂.1)

theorem bostAt_complex_of_weakVanishing
    (h : WeakVanishing.{max u v,v} μ)
    (hHK : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H], InvariantRUCMean H →
      ∃ P : ProperSupportedObject.{0,0} H,
        ∃ b : (Obj.unit : Obj.{0} ℂ H) ⟶ P.obj.susp,
          ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _)
    (hCI : ∀ (S : Type (max u v)) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
      [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S],
      IsEGModel G S → ∀ (L : Subgroup G) (hL : IsCompact (L : Set G)) (B : Obj.{max u v} ℂ L),
        letI := hL.isClosed
        Function.Bijective
          (((family μ S).transform (reducedComparisonNat μ 0)).assemble (B.ind L)))
    (hsum : ∀ (S : Type (max u v)) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
      [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S],
      IsEGModel G S → ∀ (I : Type) [Countable I] (X : I → Obj.{max u v} ℂ G),
        PreservesColimit (Discrete.functor X) (Top.functor S)) :
    BostAt.{max u v,v} ℂ μ :=
  bost_at_of_separable.{max u v,v} ℂ μ
    (separableAssemblyAt_complex.{u,v} μ ((weakVanishing_iff μ).mp h) hHK hCI hsum)

end Bost.Paper
