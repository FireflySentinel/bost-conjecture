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

theorem mem_connection_of_eq {B X : Type*} [NonUnitalCStarAlgebra B] {M K : HilbertModule ℂ B}
    (T : X → (M.V →L[ℂ] K.V)) (D : M.V →L[ℂ] M.V) (F : K.V →L[ℂ] K.V) (x gx : X)
    {T₁ T₂ : M.V →L[ℂ] K.V} {D' : M.V →L[ℂ] M.V} {F' : K.V →L[ℂ] K.V}
    (h₁ : T x = T₁) (h₂ : T gx = T₂) (hD : D = D') (hF : F = F')
    (h : T₁.comp D' - F'.comp T₂ ∈ M.mixedCompactOperators K) :
    (T x).comp D - F.comp (T gx) ∈ M.mixedCompactOperators K := by
  rw [h₁,h₂,hD,hF]
  exact h

def cliffordExteriorCreationCore {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous] :
    (C.cliffordEtaExterior φ hφ ν).E.hilbert.V →L[ℂ]
      ((C.cliffordDiracExterior hs φ hφ ν).E.hilbert.V →L[ℂ]
        (C.deRhamOrdinaryExterior hs φ hφ ν).E.hilbert.V) :=
  creationOn (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
    C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
    (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)

theorem t_grade {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    (x : (C.cliffordEtaExterior φ hφ ν).E.hilbert.V) :
    (C.cliffordEtaExterior φ hφ ν).grading x =
      vectorGradingOn (C.cliffordEtaPullback φ hφ).moduleGrading
        (gradingEmbedding (C.cliffordEtaPullback φ hφ).moduleGrading) x := rfl

theorem t_dirac {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous] :
    (C.cliffordDiracExterior hs φ hφ ν).operator =
      amp (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)
        (C.cliffordDiracPullback hs φ hφ).operator := rfl

theorem t_gamma {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous] :
    (C.deRhamOrdinaryExterior hs φ hφ ν).operator =
      amp (Linking.operatorEmbedding (N := N) (C.deRhamPhasePullback hs φ hφ).E.hilbert)
        (C.deRhamPhasePullback hs φ hφ).operator := rfl

def deRhamPhaseOnDirac {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous] :
    (C.cliffordDiracPullback hs φ hφ).E.hilbert.adjointable :=
  C.cliffSecPhase hs

theorem t_input {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    (hPos : PositiveAnticommutator (C.radialCliffordMultiplier) (C.deRhamHilbertPhase hs))
    (b : CliffSec V) :
    (Embedded.repAdjHom (C.cliffordDiracPullback hs φ hφ) b *
          (C.cliffordDiracPullback hs φ hφ).operator -
        C.deRhamPhaseOnDirac hs φ hφ ν *
          Embedded.repAdjHom (C.cliffordDiracPullback hs φ hφ)
            ((C.cliffordPullbackGrading φ).grade b)).val ∈
      (C.cliffordDiracPullback hs φ hφ).E.hilbert.compactOperators :=
  C.cliffSecDirac_connection hs hPos b

theorem t_abs {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    (hPos : PositiveAnticommutator (C.radialCliffordMultiplier) (C.deRhamHilbertPhase hs))
    (x : (hilb (Linking.embedding (N := N) (C.cliffordEtaPullback φ hφ).E.hilbert)).V) :
    (creationOn (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
      C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
      (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert) x).comp
          (amp (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert) (C.cliffordDiracPullback hs φ hφ).operator).val -
      (amp (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert) (C.deRhamPhaseOnDirac hs φ hφ ν)).val.comp
        (creationOn (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
      C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
      (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)
          (vectorGradingOn (C.cliffordEtaPullback φ hφ).moduleGrading
            (gradingEmbedding (C.cliffordEtaPullback φ hφ).moduleGrading) x)) ∈
      (hilb (Linking.embedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)).mixedCompactOperators (hilb (Linking.embedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)) :=
  creationOn_connection (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
    C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
    (gradingEmbedding (C.cliffordEtaPullback φ hφ).moduleGrading)
    (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)
    C.cliffSecEtaSection_grade
    (C.deRhamPhaseOnDirac hs φ hφ ν) (C.t_input hs φ hφ ν hPos) x

theorem cliffordExteriorProduct_connection {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    (hPos : PositiveAnticommutator (C.radialCliffordMultiplier) (C.deRhamHilbertPhase hs))
    (x : (C.cliffordEtaExterior φ hφ ν).E.hilbert.V) :
    (C.cliffordExteriorCreationCore hs φ hφ ν x).comp
          (C.cliffordDiracExterior hs φ hφ ν).operator.val -
      (C.deRhamOrdinaryExterior hs φ hφ ν).operator.val.comp
        (C.cliffordExteriorCreationCore hs φ hφ ν ((C.cliffordEtaExterior φ hφ ν).grading x)) ∈
      (C.cliffordDiracExterior hs φ hφ ν).E.hilbert.mixedCompactOperators
        (C.deRhamOrdinaryExterior hs φ hφ ν).E.hilbert := by
  refine mem_connection_of_eq (C.cliffordExteriorCreationCore hs φ hφ ν) _ _ _ _ ?_ ?_ ?_ ?_
    (C.t_abs hs φ hφ ν hPos x)
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

def deRhamRadialOnDirac {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous] :
    (C.cliffordDiracPullback hs φ hφ).E.hilbert.adjointable :=
  C.cliffSecRadial hs

theorem t_radial {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q]
    [TopologicalSpace Q] [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2) {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* Q) (hφ : Continuous φ) {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
    (x : (hilb (Linking.embedding (N := N) (C.cliffordEtaPullback φ hφ).E.hilbert)).V)
    (y : (hilb (Linking.embedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)).V) :
    (amp (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert) (C.deRhamRadialOnDirac hs φ hφ ν)).val (creationOn (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
      C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
      (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert) x y) =
      creationOn (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
      C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
      (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)
        ((amp (Linking.operatorEmbedding (N := N) (C.cliffordEtaPullback φ hφ).E.hilbert) (C.cliffordEtaPullback φ hφ).operator).val x) y :=
  creationOn_radial (C.cliffordEtaPullback φ hφ) (C.cliffordDiracPullback hs φ hφ)
    C.cliffSecEtaSection C.cliffSecEtaSection_surjective C.cliffSecEtaSection_inner
    (Linking.operatorEmbedding (N := N) (C.cliffordEtaPullback φ hφ).E.hilbert)
    (Linking.operatorEmbedding (N := N) (C.cliffordDiracPullback hs φ hφ).E.hilbert)
    (C.deRhamRadialOnDirac hs φ hφ ν) (C.cliffSecRadial_creation hs) x y

end Bost.Lafforgue.Chart
