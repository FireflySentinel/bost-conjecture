module

public import Bost.Almost.GradedCliffordPullback
public import Bost.Almost.GradedExteriorCycle
public import Bost.KK.External.GeneralCycle

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External Bost.KK.External.GradedExterior TopologicalSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q]
    [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q)
    {s : ℝ} (hs : C.region s 2)
    {G : Type*} [Group G] [TopologicalSpace G] (φ : G →* Q) (hφ : Continuous φ)
    {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

local notation "αH" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance : (αH).PreservesStar := ⟨fun _ _ => rfl⟩
local notation "κCl" => C.cliffordPullbackGrading φ
local notation "K" => leftCoefficientGrading ν (κ := κCl)
local notation "κN" => CoefficientGrading.trivial (minimalAction (αH) ν)

def cliffordEtaExterior : GradedKasparovCycle (κN) (K) :=
  (exterior (C.cliffordEtaPullback φ hφ) ν).regrade
    (leftCoefficientGrading_trivial ν (αH)) rfl

def cliffordDiracExterior : GradedKasparovCycle (K) (κN) :=
  (exterior (C.cliffordDiracPullback hs φ hφ) ν).regrade rfl
    (leftCoefficientGrading_trivial ν (αH))

def deRhamOrdinaryExterior : ContinuousKasparovCycle (minimalAction (αH) ν) (minimalAction (αH) ν) :=
  (C.deRhamPhasePullback hs φ hφ).exterior ν

end Bost.Lafforgue.Chart
