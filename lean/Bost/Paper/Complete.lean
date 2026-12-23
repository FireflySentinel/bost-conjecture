module

public import Bost.Graph.Open
public import Bost.Index.TransferTypeZero
public import Bost.Paper.CriterionComplex
public import Bost.Paper.AssemblyIso
public import Bost.Almost.GradedChartGamma
public import Bost.Almost.UniverseGroupK
public import Bost.Almost.UniverseCoefficient
public import Bost.Amenable.AbstractSuspension
public import Bost.LieQuotient.Restrict
public import Bost.MeyerNest.UniverseProper
public import Bost.Criterion.Simplicial.FaceSum
public import Bost.Criterion.Simplicial.CompactInducedAssembly
public import Bost.Criterion.Haar.SchickTriangle
public import Bost.RealComplex.ScalarComparison
public import Bost.TopSide.Statement
public import Bost.Criterion.Haar.AssemblyUniverse
public import Bost.Paper.CompleteAmenable

@[expose] public noncomputable section
set_option allowUnsafeReducibility true
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.NonUnitalK
  Bost.Analytic.RelativeK Bost.TopK.K Bost.TopK.map

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Paper

open KK Statement Analytic LocallyCompact MeyerNest Criterion.Haar Criterion.Gamma
  Amenable.HigsonKasparov

universe u v

attribute [local instance] Top.group

theorem almost_of_dirac
    (hHK : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H], InvariantRUCMean H →
      ∃ P : ProperSupportedObject.{0,0} H,
        ∃ b : (Obj.unit : Obj.{0} ℂ H) ⟶ P.obj.susp,
          ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _) :
    Almost.{u,v} := by
  refine almost_of_smallCoefficient.{u,v} (almost_of_smallGroup.{v} ?_)
  intro G _ _ _ _ _ _ _ _ μ _ hG N hN
  obtain ⟨M⟩ := LieQuotient.nonempty_symmetricModel G hG
  refine M.chartHaarVanishing_of_stabilizer_zero μ N ?_
  have : LocallyCompactSpace M.Ktilde := M.isClosed_Ktilde.locallyCompactSpace
  obtain ⟨P,b,d,h⟩ := hHK M.Ktilde M.nonempty_invariantMean_Ktilde.some
  exact Amenable.weaklyContractible_isZero_of_suspendedProperFactor.{0,0} P _ b d h
    (LieQuotient.weaklyContractible_res ((weaklyContractible_iff N).mp hN) M.Ktilde)

theorem bostTheorem_of_smallGroup
    (hdesc : ∀ (U : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
      [LocallyCompactSpace U] [T2Space U] [SecondCountableTopology U] [MeasurableSpace U]
      [BorelSpace U] (μ : Measure U) [IsHaarMeasure μ] [InnerRegular μ]
      (T : Type u) [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
      [SecondCountableTopology T] [MulAction U T] [ContinuousSMul U T] [ProperSMul U T],
      IsEGModel U T → ∀ γ : GammaElement.{u,0} U, Nonempty (ProperDescent μ T γ.eta)) :
    BostTheorem.{u,0} ℝ ∧ BostTheorem.{u,0} ℂ := by
  have hHK := exists_retract_of_invariantMean
  refine bost_of_vanishing.{u,0} (Graph.open_of_transfer Index.transfer)
    (almost_of_dirac.{u,0} hHK) ?_
  intro G _ _ _ _ _ _ _ _ μ _ hw
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have hsum (S : Type u) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
      [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
      (hS : IsEGModel G S) (I : Type) [Countable I] (X : I → Obj.{u} ℂ G) :
      PreservesColimit (Discrete.functor X) (Top.functor (G := G) S) :=
    Simplicial.top_preserves_coproduct_of_descent.{u,0}
      (exists_universe_retract.{u,0} hHK) hdesc S hS I X
  have hc : SeparableAssemblyAt.{u,0} ℂ μ :=
    separableAssemblyAt_complex.{u,0} μ ((weakVanishing_iff μ).mp hw) hHK
      (fun S _ _ _ _ _ _ _ hS L hL B =>
        Simplicial.compactInducedAssembly_bijective_of_descent.{u,0} μ
          (exists_universe_retract.{u,0} hHK) hdesc S hS L hL B) hsum
  exact ⟨TopSide.egModelExists G,
    bost_at_of_separable.{u,0} ℝ μ
      (separableAssemblyAt_real_of_complex.{u,0} μ schickTriangle hc),
    bost_at_of_separable.{u,0} ℂ μ hc⟩

theorem bostTheorem_of_remaining (h : BostTheorem.{u,0} ℝ ∧ BostTheorem.{u,0} ℂ) :
    BostTheorem.{u,v} ℝ ∧ BostTheorem.{u,v} ℂ :=
  ⟨bostTheorem_of_typeZero.{u,v} h.1,bostTheorem_of_typeZero.{u,v} h.2⟩

theorem assemblyIso_of_remaining (h : BostTheorem.{u,v} ℝ ∧ BostTheorem.{u,v} ℂ) :
    AssemblyIso.{u,v} ℝ ∧ AssemblyIso.{u,v} ℂ :=
  ⟨assemblyIso_of_bost h.1,assemblyIso_of_bost h.2⟩

end Bost.Paper
