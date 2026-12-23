module

public import Bost.Almost.DeRhamPathHomotopy
public import Bost.Almost.GammaVanishing
public import Bost.Criterion.Haar.WeakCondition
public import Bost.Criterion.Haar.Objects

@[expose] public noncomputable section

open Bost.Analytic Bost.KK Bost.Lafforgue Bost.Lafforgue.Dirac Bost.Almost Bost.Statement Bost.LocallyCompact
open MeasureTheory MeasureTheory.Measure

namespace Bost.Lafforgue.Chart

local instance chartGammaAbstractUnit : ContractiveApproxUnit ℂ :=
  ContractiveApproxUnit.of_isCStar (Criterion.Haar.scalar_isCStar ℂ)

theorem haarVanishing_of_gammaProduct_zero
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q]
    [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (φ : H →* Q) (hφ : Continuous φ) (N : Obj.{0} ℂ H) (μ : Measure H) [IsHaarMeasure μ]
    (hproper : IsProperMap (fun g : Q => g • (0 : V)))
    (hzero : ∃ s : ℝ, ∃ hs : C.region s 2,
      gammaProduct φ hφ N (C.deRhamOrdinaryPhaseCycle hs) = 0) :
    Bost.Criterion.Haar.vanishingK μ N.alg.action :=
  Exists.elim hzero fun _ h => Exists.elim h fun hs hz j =>
    haarK_zero_of_gamma φ hφ C.orbitLength N (C.deRhamOrdinaryPhaseCycle hs) μ hz
      (fun i => C.deRhamDividedOrdinaryPhase_unit i hs hproper) j

end Bost.Lafforgue.Chart
