module

public import Bost.Paper.Vanishing
public import Bost.Criterion.Haar.AssemblySeparable
public import Bost.TopSide.Statement

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.NonUnitalK Bost.Analytic.RelativeK Bost.TopK.K Bost.TopK.map

open MeasureTheory MeasureTheory.Measure

namespace Bost.Paper

open KK Statement Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

def Criterion : Prop :=
  WeakVanishing.{u,v} μ → EGModelExists.{u} G ∧ BostAt.{u,v} ℝ μ ∧ BostAt.{u,v} ℂ μ

def Almost : Prop :=
  ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G)],
    WeakVanishing.{u,v} μ

theorem almost_iff : Almost.{u,v} ↔ AlmostVanishing.{u,v} := by
  constructor
  · intro h H _ _ _ _ _ _ _ _ ν _ _
    exact (weakVanishing_iff ν).mp (h ν)
  · intro h H _ _ _ _ _ _ _ _ ν _ _
    exact (weakVanishing_iff ν).mpr (h ν)


theorem bost_of_pointwise (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    (h : ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ], BostAt.{u,v} 𝕜 μ) :
    BostTheorem.{u,v} 𝕜 := by
  intro H _ _ _ _ _ _ _ _
  refine ⟨TopSide.egModelExists H, ?_⟩
  intro ν _
  have r := h ν
  exact r

theorem bost_of_vanishing (ho : OpenTheorem.{v,u}) (ha : Almost.{u,v})
    (hc : ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ], Criterion.{u,v} μ) :
    BostTheorem.{u,v} ℝ ∧ BostTheorem.{u,v} ℂ := by
  have h {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] :=
    hc μ ((weakVanishing_iff μ).mpr (complex_weak_vanishing ho (almost_iff.mp ha) μ))
  exact ⟨bost_of_pointwise ℝ (fun ν _ => (h ν).2.1),
    bost_of_pointwise ℂ (fun ν _ => (h ν).2.2)⟩

end Bost.Paper
