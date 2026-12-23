module

public import Bost.Almost.GradedCliffordExteriorRadial
public import Bost.Almost.ExteriorProductData

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness
open Bost.KK.External.GradedExterior
open Bost.KK.External.TensorModel
open MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Bost.KK.External.GradedExterior

local instance : TopologicalSpace GradingGroup := ⊥

theorem amp_val_eq_vectorGradingOn {G : Type*} [Group G] [TopologicalSpace G] {N B : Type}
    [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra B] {α : IsometricAction ℂ G ℂ} [α.PreservesStar]
    {β : IsometricAction ℂ G B} [β.PreservesStar] {κ : CoefficientGrading β}
    (D : GradedKasparovCycle.{0} κ (CoefficientGrading.trivial α))
    {L₁ : Type} [NonUnitalCStarAlgebra L₁] {e : ModuleEmbedding (N := N) (L₀ := L₁) D.E.hilbert}
    (o : OperatorEmbedding e) {γ₁ : IsometricAction ℂ GradingGroup L₁} [γ₁.PreservesStar]
    (gr₁ : EquivariantEmbedding (E := D.moduleGrading.groupModule) e γ₁)
    (g : D.E.hilbert.adjointable) (hg : ∀ v, g.val v = D.moduleGrading.grading v) :
    (amp o g).val = (vectorGradingOn D.moduleGrading gr₁).toContinuousLinearMap :=
  ext_tmul e fun u n => by
    change (amp o g).val (tmul e u n) = vectorGradingOn D.moduleGrading gr₁ (tmul e u n)
    rw [amp_tmul,vectorGradingOn_tmul D.moduleGrading gr₁,hg]

theorem connection_mem_of_heq {B : Type*} [NonUnitalCStarAlgebra B] {M V W : HilbertModule ℂ B}
    (hV : V = M) (hW : W = M) (T T' : V.V →L[ℂ] W.V) (Y : V.V →L[ℂ] V.V) (Z : W.V →L[ℂ] W.V)
    (T₀ T₀' Y₀ Z₀ : M.V →L[ℂ] M.V) (hT : HEq T T₀) (hT' : HEq T' T₀') (hY : HEq Y Y₀) (hZ : HEq Z Z₀)
    (h : T₀.comp Y₀ - Z₀.comp T₀' ∈ M.mixedCompactOperators M) :
    T.comp Y - Z.comp T' ∈ V.mixedCompactOperators W := by
  subst hV
  subst hW
  cases hT
  cases hT'
  cases hY
  cases hZ
  exact h

end Bost.KK.External.GradedExterior

namespace Bost.Lafforgue.Chart

open Dirac

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q]
    [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q)
    {s : ℝ} (hs : C.region s 2)
    {G : Type*} [Group G] [TopologicalSpace G] (φ : G →* Q) (hφ : Continuous φ)
    {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

local notation "L2" => Lp (Lam V) 2 C.vol
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local notation "αH" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance : (αH).PreservesStar := ⟨fun _ _ => rfl⟩
local notation "κCl" => C.cliffordPullbackGrading φ
local notation "K" => leftCoefficientGrading ν (κ := κCl)
local notation "η" => C.cliffordEtaExterior φ hφ ν
local notation "d" => C.cliffordDiracExterior hs φ hφ ν
local notation "γ" => C.deRhamOrdinaryExterior hs φ hφ ν
local notation "ηp" => C.cliffordEtaPullback φ hφ
local notation "hD" => C.cliffordDiracPullback hs φ hφ
local notation "emb₀" => Linking.embedding (N := N)
  (EquivariantHilbertModule.hilbert (GradedKasparovCycle.E (C.cliffordEtaPullback φ hφ)))
local notation "o₀" => Linking.operatorEmbedding (N := N)
  (EquivariantHilbertModule.hilbert (GradedKasparovCycle.E (C.cliffordEtaPullback φ hφ)))
local notation "emb" => Linking.embedding (N := N)
  (EquivariantHilbertModule.hilbert (GradedKasparovCycle.E (C.cliffordDiracPullback hs φ hφ)))
local notation "o" => Linking.operatorEmbedding (N := N)
  (EquivariantHilbertModule.hilbert (GradedKasparovCycle.E (C.cliffordDiracPullback hs φ hφ)))
local notation "oΓ" => Linking.operatorEmbedding (N := N)
  (EquivariantHilbertModule.hilbert (ContinuousKasparovCycle.E (C.deRhamPhasePullback hs φ hφ)))
local notation "sec" => C.cliffSecEtaSection
local notation "hsurj" => C.cliffSecEtaSection_surjective
local notation "hinner" => C.cliffSecEtaSection_inner

def cliffordExteriorCreation :
    (η).E.hilbert.V →L[ℂ] ((d).E.hilbert.V →L[ℂ] (γ).E.hilbert.V) :=
  creationOn (e₀ := emb₀) (e := emb) (ηp) (hD) (sec) (hsurj) (hinner) (o)

theorem cliffordExteriorProduct
    (hPos : PositiveAnticommutator (C.radialCliffordMultiplier) (C.deRhamHilbertPhase hs)) :
    GradedProductWith (K) (η) (C.cliffordDiracExterior hs φ hφ ν)
      (C.deRhamOrdinaryExterior hs φ hφ ν) (C.cliffordExteriorCreation hs φ hφ ν) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x x' y y'
    exact creationOn_inner (e₀ := emb₀) (e := emb) (ηp) (hD) (sec) (hsurj) (hinner) (o) x x' y y'
  · exact creationOn_dense (e₀ := emb₀) (e := emb) (ηp) (hD) (sec) (hsurj) (hinner) (o)
      (C.cliffSecDirac_dense hs)
  · intro a x y
    refine creationOn_rep (e₀ := emb₀) (e := emb) (ηp) (hD) (sec) (hsurj) (hinner) (o₀) (o)
      C.cliffSecEtaSection_representation
      (TensorModel.exteriorRepCLM (C.deRhamPhasePullback hs φ hφ) (o)) ?_ a x y
    intro c n u k
    exact TensorModel.exteriorRep_tmul (C.deRhamPhasePullback hs φ hφ) (o) c n k u
  · intro x y
    have hg : ∀ v, ((C.deRhamPhasePullback hs φ hφ).grading : (hD).E.hilbert.adjointable).val v =
        (hD).moduleGrading.grading v := fun _ => rfl
    have h : (γ).grading.val =
        (vectorGradingOn (hD).moduleGrading (gradingEmbedding (hD).moduleGrading)).toContinuousLinearMap :=
      amp_val_eq_vectorGradingOn (hD) (o) (gradingEmbedding (hD).moduleGrading)
        (C.deRhamPhasePullback hs φ hφ).grading hg
    rw [h]
    exact creationOn_grade (e₀ := emb₀) (e := emb) (ηp) (hD) (sec) (hsurj) (hinner)
      (gradingEmbedding (ηp).moduleGrading) (o) (gradingEmbedding (hD).moduleGrading)
      C.cliffSecEtaSection_grade x y
  · intro g x y
    exact creationOn_action (e₀ := emb₀) (e := emb) ν (ηp) (hD) (sec) (hsurj) (hinner)
      (Linking.equivariantEmbedding (N := N) (ηp).E) (o) (Linking.equivariantEmbedding (N := N) (hD).E)
      (fun g z => C.cliffSecEtaSection_act (φ g) z) g x y
  · intro x
    have h := creationOn_connection (e₀ := emb₀) (e := emb) (ηp) (hD) (sec) (hsurj) (hinner)
      (gradingEmbedding (ηp).moduleGrading) (o) C.cliffSecEtaSection_grade (C.cliffSecPhase hs)
      (C.cliffSecDirac_connection hs hPos) x
    refine connection_mem_of_heq (M := hilb emb) (V := (d).E.hilbert) (W := (γ).E.hilbert) rfl rfl
      _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ h
    · exact HEq.rfl
    · exact HEq.rfl
    · exact HEq.rfl
    · exact HEq.rfl
  · exact C.deRhamCliffordExterior_radial hs φ hφ ν hPos

theorem exists_cliffordExteriorProduct :
    ∃ s : ℝ, ∃ hs : C.region s 2,
      GradedProductWith (K) (η) (C.cliffordDiracExterior hs φ hφ ν)
        (C.deRhamOrdinaryExterior hs φ hφ ν) (C.cliffordExteriorCreation hs φ hφ ν) := by
  obtain ⟨s,hs,hPos⟩ := C.exists_radialPhase_positive
  exact ⟨s,hs,C.cliffordExteriorProduct hs φ hφ ν hPos⟩

end Bost.Lafforgue.Chart
