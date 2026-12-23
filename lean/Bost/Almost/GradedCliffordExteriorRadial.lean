module

public import Bost.Almost.GradedCliffordExteriorScalarPositive
public import Bost.Almost.ExteriorProductData

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness
open Bost.KK.External.GradedExterior
open Bost.KK.External.TensorModel
open MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q) :
    InnerProductSpace ℂ (Lp (Lam V) 2 C.vol) := MeasureTheory.L2.innerProductSpace
local instance {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q) :
    CompleteSpace (Lp (Lam V) 2 C.vol) := MeasureTheory.Lp.instCompleteSpace
local instance {G : Type*} [Group G] [TopologicalSpace G] :
    (IsometricAction.trivial : IsometricAction ℂ G ℂ).PreservesStar := ⟨fun _ _ => rfl⟩

theorem deRhamCliffordExterior_amp_radial {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    (a : (C.cliffordDiracExterior hs φ hφ ν).E.hilbert.V) :
    (amp (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)
      (C.cliffSecRadial hs)).val a =
    (amp (Linking.operatorEmbedding (N := N) (C.deRhamPhasePullback hs φ hφ).E.hilbert)
      (C.cliffSecRadial hs)).val a := by
  rfl

theorem deRhamCliffordExterior_radial {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    (hPos : PositiveAnticommutator (C.radialCliffordMultiplier) (C.deRhamHilbertPhase hs)) :
    ∃ P : (C.deRhamOrdinaryExterior hs φ hφ ν).E.hilbert.adjointable,
      (∀ (e : (C.cliffordEtaExterior φ hφ ν).E.hilbert.V) (η : (C.cliffordDiracExterior hs φ hφ ν).E.hilbert.V),
        P.val (creationOn (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
    C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
    (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert) e η) =
          creationOn (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
    C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
    (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)
            ((C.cliffordEtaExterior φ hφ ν).operator.val e) η) ∧
      ∀ a, ∃ k ∈ (C.deRhamOrdinaryExterior hs φ hφ ν).E.hilbert.compactOperators,
        KasparovCycle.IsPositiveOperator (M := (C.deRhamOrdinaryExterior hs φ hφ ν).E.hilbert)
          ((C.deRhamOrdinaryExterior hs φ hφ ν).representation a *
            (P.val * (C.deRhamOrdinaryExterior hs φ hφ ν).operator.val +
              (C.deRhamOrdinaryExterior hs φ hφ ν).operator.val * P.val) *
            (C.deRhamOrdinaryExterior hs φ hφ ν).representation (star a) + k) :=
  ⟨amp (Linking.operatorEmbedding (N := N) (C.deRhamPhasePullback hs φ hφ).E.hilbert)
      (C.cliffSecRadial hs),
    fun x y => (C.deRhamCliffordExterior_amp_radial hs φ hφ ν (creationOn (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
    C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
    (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert) x y)).symm.trans
      (creationOn_radial (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
        C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
        (Linking.operatorEmbedding (N := N) (C.cliffordEtaPullback φ hφ).E.hilbert)
        (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)
        (C.cliffSecRadial hs) (C.cliffSecRadial_creation hs) x y),
    C.deRhamExterior_positive (N := N) hs φ hφ hPos⟩

end Bost.Lafforgue.Chart
