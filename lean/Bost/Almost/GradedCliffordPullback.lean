module

public import Bost.Almost.CliffordSections
public import Bost.Almost.GradedPullback

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External TopologicalSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q]
    [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q)
    {s : ℝ} (hs : C.region s 2)
    {G : Type*} [Group G] [TopologicalSpace G] (φ : G →* Q) (hφ : Continuous φ)

local notation "αH" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local notation "β" => C.cliffSecAction.pullbackGroup φ
local instance : (αH).PreservesStar := ⟨fun _ _ => rfl⟩

instance cliffSecPullbackPreserves : (C.cliffSecAction.pullbackGroup φ).PreservesStar :=
  ⟨fun g a => IsometricAction.PreservesStar.map_star (α := C.cliffSecAction) (φ g) a⟩

abbrev cliffordPullbackGrading : CoefficientGrading (β) :=
  C.cliffSecGrading.pullbackAs φ (β) fun _ _ => rfl

local notation "κCl" => C.cliffordPullbackGrading φ

abbrev cliffordDiracPullback : GradedKasparovCycle (κCl) (CoefficientGrading.trivial (αH)) :=
  (C.cliffSecDirac hs).pullbackAs φ hφ (β) (fun _ _ => rfl) (αH) fun _ _ => rfl

abbrev cliffordEtaPullback : GradedKasparovCycle (CoefficientGrading.trivial (αH)) (κCl) :=
  C.cliffSecEta.pullbackAs φ hφ (αH) (fun _ _ => rfl) (β) fun _ _ => rfl

abbrev deRhamPhasePullback : ContinuousKasparovCycle (αH) (αH) :=
  (C.deRhamOrdinaryPhaseCycle hs).pullbackGroupAs φ hφ (αH) fun _ _ => rfl

end Bost.Lafforgue.Chart
