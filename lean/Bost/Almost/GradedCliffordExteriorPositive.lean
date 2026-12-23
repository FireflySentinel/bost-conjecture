module

public import Bost.Almost.GradedCliffordExteriorCycles
public import Bost.Almost.ExteriorProductData
public import Bost.Almost.GradedCliffordExteriorScalarPositive

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness
open Bost.KK.External.GradedExterior
open Bost.KK.External.TensorModel
open MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped ENNReal InnerProductSpace

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

namespace Bost.KK.External.GradedExterior

section Ordinary

universe v

variable {G : Type v} [Group G] [TopologicalSpace G] {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
  (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  {α : IsometricAction ℂ G ℂ} [α.PreservesStar] (Γ : ContinuousKasparovCycle.{v,0,0,0,0} α α)

theorem ordinaryExterior_selfAdjoint (h : star Γ.operator = Γ.operator) :
    star (Γ.exterior ν).operator = (Γ.exterior ν).operator :=
  (map_star (amp (Linking.operatorEmbedding (N := N) Γ.E.hilbert)) Γ.operator).symm.trans
    (congrArg (amp (Linking.operatorEmbedding (N := N) Γ.E.hilbert)) h)

theorem ordinaryExterior_orbit (hone : Γ.representation 1 = 1) :
    Continuous fun g : G => (Γ.exterior ν).E.translate g (Γ.exterior ν).operator :=
  have hc : Continuous fun g : G => Γ.E.translateMap g Γ.operator.val - Γ.operator.val := by
    have hd := Γ.continuous_equivariance_defect (1 : ℂ)
    rw [hone] at hd
    simpa only [mul_one] using hd
  have h : Continuous fun g : G => Γ.E.translate g Γ.operator :=
    ((hc.add continuous_const).congr fun g => sub_add_cancel _ _).subtype_mk _
  (((ampCLM (Linking.operatorEmbedding (N := N) Γ.E.hilbert)).continuous.comp h).congr fun g =>
    (TensorModel.exterior_translateMap_amp Γ (Linking.operatorEmbedding (N := N) Γ.E.hilbert) ν
      (Linking.equivariantEmbedding (N := N) Γ.E) g Γ.operator).symm).subtype_mk _

end Ordinary

section Grading

variable {G : Type*} [Group G] [TopologicalSpace G] {B N : Type} [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra N] {β : IsometricAction ℂ G B} [β.PreservesStar] {κ : CoefficientGrading β}
  {E : EquivariantHilbertModule.{0} β} (j : GradedModuleData κ E)

omit [TopologicalSpace G] [β.PreservesStar] in
theorem amp_eq_vectorGrading (T : E.hilbert.adjointable) (hT : ∀ v, T.val v = j.grading v)
    (x : (hilb (Linking.embedding (N := N) E.hilbert)).V) :
    (amp (Linking.operatorEmbedding (N := N) E.hilbert) T).val x = vectorGrading (N := N) j x :=
  have h : (amp (Linking.operatorEmbedding (N := N) E.hilbert) T).val =
      (vectorGrading (N := N) j).toContinuousLinearMap :=
    ext_tmul (Linking.embedding (N := N) E.hilbert) fun u n =>
      (amp_tmul (Linking.operatorEmbedding (N := N) E.hilbert) T u n).trans
        ((congrArg (fun v => tmul (Linking.embedding (N := N) E.hilbert) v n) (hT u)).trans
          (vectorGrading_tmul (N := N) j u n).symm)
  DFunLike.congr_fun h x

end Grading

end Bost.KK.External.GradedExterior

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q]
    [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q)
    {s : ℝ} (hs : C.region s 2)
    {G : Type*} [Group G] [TopologicalSpace G] (φ : G →* Q) (hφ : Continuous φ)
    {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

local notation "L2" => Lp (Lam V) 2 C.vol
local instance exteriorPositiveExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance exteriorPositiveInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance exteriorPositiveComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local notation "αH" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance exteriorPositiveTrivialStar : (αH).PreservesStar := ⟨fun _ _ => rfl⟩
local notation "d" => C.cliffordDiracExterior hs φ hφ ν
local notation "γ" => C.deRhamOrdinaryExterior hs φ hφ ν
local notation "o" => Linking.operatorEmbedding (N := N)
  (EquivariantHilbertModule.hilbert (KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle (C.deRhamPhasePullback hs φ hφ))))
local notation "e" => Linking.embedding (N := N)
  (EquivariantHilbertModule.hilbert (GradedKasparovCycle.E (C.cliffordDiracPullback hs φ hφ)))
local notation "hD" => C.cliffordDiracPullback hs φ hφ
local notation "hΓ" => C.deRhamPhasePullback hs φ hφ

theorem deRhamCliffordExterior_grading (y : (C.cliffordDiracExterior hs φ hφ ν).E.hilbert.V) :
    (γ).grading.val y = (C.cliffordDiracExterior hs φ hφ ν).grading y :=
  GradedExterior.amp_eq_vectorGrading (N := N) (C.cliffordDiracPullback hs φ hφ).moduleGrading
    (C.cliffSecParity hs) (C.cliffSecParity_apply hs) y

theorem cliffordDiracExterior_selfAdjoint : star (d).operator = (d).operator :=
  GradedExterior.exterior_operator_selfAdjoint (hD) ν (C.cliffSecDirac_operator_selfAdjoint hs)

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordEtaExterior_selfAdjoint :
    star (C.cliffordEtaExterior φ hφ ν).operator = (C.cliffordEtaExterior φ hφ ν).operator :=
  GradedExterior.exterior_operator_selfAdjoint (C.cliffordEtaPullback φ hφ) ν C.cliffSecEta_operator_selfAdjoint

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordEtaExterior_orbit :
    Continuous fun g : G => (C.cliffordEtaExterior φ hφ ν).E.translate g (C.cliffordEtaExterior φ hφ ν).operator := by
  apply GradedExterior.exterior_operator_orbit (C.cliffordEtaPullback φ hφ) ν
  have hc := (C.cliffordEtaPullback φ hφ).continuous_equivariance_defect (1 : ℂ)
  rw [show (C.cliffordEtaPullback φ hφ).representation 1 = 1 from C.cliffSecEta_representation_one] at hc
  simp only [mul_one] at hc
  exact ((hc.add continuous_const).congr fun g => sub_add_cancel _ _).subtype_mk _

omit [LocallyCompactSpace Q] in
theorem deRhamOrdinaryExterior_selfAdjoint : star (γ).operator = (γ).operator :=
  GradedExterior.ordinaryExterior_selfAdjoint ν (hΓ)
    (Subtype.ext ((scalarAdjointableOperator_star _).trans (C.deRhamHilbertPhase_selfAdjoint hs).star_eq))

omit [LocallyCompactSpace Q] in
theorem deRhamOrdinaryExterior_orbit : Continuous fun g : G => (γ).E.translate g (γ).operator :=
  GradedExterior.ordinaryExterior_orbit ν (hΓ) (ContinuousLinearMap.ext fun x => one_smul ℂ x)

end Bost.Lafforgue.Chart
