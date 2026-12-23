module

public import Bost.KK.Graded.TensorPerturbation
public import Bost.KK.Graded.FiberLeft
public import Bost.KK.Graded.FiberProduct
public import Bost.KK.Graded.PathExtend
public import Bost.Analytic.SeparablePathCoefficients

@[expose] public noncomputable section

open scoped unitInterval

namespace Bost.KK.Graded

open Bost.Analytic Bost.Statement MeasureTheory MeasureTheory.Measure TopologicalSpace

universe w

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
    [SeparableSpace A] [SeparableSpace B] [SeparableSpace C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
    [β.PreservesStar] [γ.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]

local instance productHomotopyBReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ _
local instance productHomotopyCReal : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ ℂ _
local instance productHomotopyBSeparability : SeparableSpace C(I,B) := separableSpace_pathCoefficients
local instance productHomotopyCSeparability : SeparableSpace C(I,C) := separableSpace_pathCoefficients
local instance productHomotopyBCStar : Fact (IsCStar ℂ C(I,B)) :=
  ⟨Bost.KK.RealCStar.isCStar_continuousMap I Fact.out⟩
local instance productHomotopyCCStar : Fact (IsCStar ℂ C(I,C)) :=
  ⟨Bost.KK.RealCStar.isCStar_continuousMap I Fact.out⟩
local instance productHomotopyCOrder : PartialOrder C(I,C) := CStarAlgebra.spectralOrder _
local instance productHomotopyCStarOrder : StarOrderedRing C(I,C) := CStarAlgebra.spectralOrderedRing _

include μ in
theorem exists_gradedProducts_homotopic_right
    (d : GradedKasparovCycle.{w,_,_,_} (CoefficientGrading.trivial α) κB)
    (hd : star d.operator=d.operator)
    {c₀ c₁ : GradedKasparovCycle.{w,_,_,_} κB κC} (h : GradedKasparovHomotopy c₀ c₁)
    (h₀S : star c₀.operator=c₀.operator) (h₁S : star c₁.operator=c₁.operator) :
    ∃ e₀ e₁ : GradedKasparovCycle.{w,_,_,_} (CoefficientGrading.trivial α) κC,
      (∃ T, GradedCycleProductWith κB d c₀ e₀ T) ∧ (∃ T, GradedCycleProductWith κB d c₁ e₁ T) ∧
      star e₀.operator=e₀.operator ∧ star e₁.operator=e₁.operator ∧
      Continuous (fun g : G => e₀.E.translate g e₀.operator) ∧
      Continuous (fun g : G => e₁.E.translate g e₁.operator) ∧ GradedHomotopic e₀ e₁ := by
  let P := h.pathCycle.gradedSymmetricCycle
  obtain ⟨eI,hES,hEC,T,hT⟩ := P.exists_generalGradedProduct d μ h.pathCycle.gradedSymmetricCycle_isSelfAdjoint hd
  have h₀ := gradedFiberProductRight (GradedKasparovCycle.gradedSymmetricEvaluation h.start) hT
  have h₁ := gradedFiberProductRight (GradedKasparovCycle.gradedSymmetricEvaluation h.finish) hT
  rw [c₀.gradedSymmetricCycle_eq h₀S] at h₀
  rw [c₁.gradedSymmetricCycle_eq h₁S] at h₁
  exact ⟨eI.gradedFiberCycle 0,eI.gradedFiberCycle 1,
    h₀,h₁,
    eI.gradedFiberCycle_selfAdjoint 0 hES,eI.gradedFiberCycle_selfAdjoint 1 hES,
    eI.gradedFiberCycle_orbit 0 hEC,eI.gradedFiberCycle_orbit 1 hEC,
    ⟨⟨eI,eI.gradedFiberEvaluation 0,eI.gradedFiberEvaluation 1⟩⟩⟩

include μ in
theorem exists_gradedProducts_homotopic_left
    {d₀ d₁ : GradedKasparovCycle.{w,_,_,_} (CoefficientGrading.trivial α) κB}
    (h : GradedKasparovHomotopy d₀ d₁)
    (h₀S : star d₀.operator=d₀.operator) (h₁S : star d₁.operator=d₁.operator)
    (c : GradedKasparovCycle.{w,_,_,_} κB κC)
    (hc : star c.operator=c.operator) :
    ∃ e₀ e₁ : GradedKasparovCycle.{w,_,_,_} (CoefficientGrading.trivial α) κC,
      (∃ T, GradedCycleProductWith κB d₀ c e₀ T) ∧ (∃ T, GradedCycleProductWith κB d₁ c e₁ T) ∧
      star e₀.operator=e₀.operator ∧ star e₁.operator=e₁.operator ∧
      Continuous (fun g : G => e₀.E.translate g e₀.operator) ∧
      Continuous (fun g : G => e₁.E.translate g e₁.operator) ∧ GradedHomotopic e₀ e₁ := by
  let P := h.pathCycle.gradedSymmetricCycle
  obtain ⟨eI,hES,hEC,T,hT⟩ := (gradedPathExtend c).exists_generalGradedProduct P μ
    (gradedPathExtendSA c hc) h.pathCycle.gradedSymmetricCycle_isSelfAdjoint
  obtain ⟨T₀,hT₀⟩ := gradedFiberProductRight (gradedPathExtendEvaluation c 0) hT
  obtain ⟨T₁,hT₁⟩ := gradedFiberProductRight (gradedPathExtendEvaluation c 1) hT
  have h₀ := gradedFiberProductLeft (GradedKasparovCycle.gradedSymmetricEvaluation h.start) hT₀
  have h₁ := gradedFiberProductLeft (GradedKasparovCycle.gradedSymmetricEvaluation h.finish) hT₁
  rw [d₀.gradedSymmetricCycle_eq h₀S] at h₀
  rw [d₁.gradedSymmetricCycle_eq h₁S] at h₁
  exact ⟨eI.gradedFiberCycle 0,eI.gradedFiberCycle 1,h₀,h₁,
    eI.gradedFiberCycle_selfAdjoint 0 hES,eI.gradedFiberCycle_selfAdjoint 1 hES,
    eI.gradedFiberCycle_orbit 0 hEC,eI.gradedFiberCycle_orbit 1 hEC,
    ⟨⟨eI,eI.gradedFiberEvaluation 0,eI.gradedFiberEvaluation 1⟩⟩⟩

end Bost.KK.Graded
