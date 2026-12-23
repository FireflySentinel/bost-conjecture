module

public import Bost.Almost.DeRhamRegularizerRank
public import Bost.Almost.GraphLift
public import Bost.Lafforgue.Poincare.EquivariantFiniteApprox

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞) (hqt : q ≠ ∞)

local notation "X" => C.wLp s p
local notation "Y" => C.wLp (-s) q
local notation "D" => C.Edom s p
local notation "D'" => C.EdomDual (s := s) (p := p) (q := q)
local notation "B" => C.formBilinear (s := s) (p := p) (q := q)
local notation "Tr" => C.formTranspose (s := s) (p := p) (q := q) hp1 hpt

include hp1 hpt in
theorem formBilinear_inj : Function.Injective B :=
  fun y z h => C.formPair_unique hp1 hpt y z (fun x => congrArg (fun T : X →L[ℂ] ℂ => T x) h)

include hpt in
theorem plainGraph_first_dense :
    DenseRange (fun x : D => x.val.1) := by
  apply (C.dense_test (s := s) hpt).mono
  rintro f ⟨ω,hω,h⟩
  exact ⟨C.testFormGraphEmb ⟨ω,hω⟩,Subtype.ext h.symm⟩

include hp1 hpt in
theorem plainDualGraph_first_inj : Function.Injective (fun y : D' => y.val.1) :=
  graph_first_injective D' (graphDual_vertical_zero B D (C.formBilinear_inj hp1 hpt) (C.plainGraph_first_dense hpt))

include hp1 hpt in
theorem plainGraph_pair_right_separates (x : D) (h : ∀ y : D', B y.val.1 x.val.1=0) : x=0 := by
  apply C.Edom_first_injective_all hp1 hpt
  exact graphDual_separates B D (hD := (C.testGraph s p).isClosed_topologicalClosure)
    (C.Edom_vertical_zero_all hp1 hpt) (C.formBilinear_surj hp1 hpt) x.val.1 h

include hp1 hpt in
theorem plainGraph_pair_left_separates (y : D') (h : ∀ x : D, B y.val.1 x.val.1=0) : y=0 := by
  apply C.plainDualGraph_first_inj hp1 hpt
  apply C.formBilinear_inj hp1 hpt
  apply ContinuousLinearMap.ext
  intro x
  change B y.val.1 x = B (0 : C.wLp (-s) q) x
  rw [map_zero,zero_apply]
  exact (C.plainGraph_first_dense hpt).induction_on x (isClosed_eq (B y.val.1).continuous continuous_const) h

theorem plainDual_strong (P : ℕ → X →L[ℂ] X)
    (h : ∀ y : Y, Tendsto (fun n => Tr (P n) y) atTop (𝓝 y)) :
    ∀ ℓ : StrongDual ℂ X, Tendsto (fun n => compactDualMap (P n) ℓ) atTop (𝓝 ℓ) := by
  intro ℓ
  obtain ⟨y,hy⟩ := C.formBilinear_surj (s := s) (p := p) (q := q) hp1 hpt ℓ
  rw [← hy]
  have he (n : ℕ) : compactDualMap (P n) (B y) = B (Tr (P n) y) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (C.formTranspose_pair hp1 hpt (P n) y x).symm
  exact (((B).continuous.tendsto y).comp (h y)).congr (fun n => (he n).symm)

section Regularizer

variable (R : ℝ) (hR : 0 < R) (φ : ContDiffBump (0:V)) (A B₀ : ℝ)
    (J : C.GraphRegularizer R φ s p A B₀)

local notation "m" => GraphCutoff.cut (V := V) R

def plainRegularizerU : X →L[ℂ] X :=
  C.cutConvDerivOp_finite hpt (GraphCutoff.contDiff_cut R).continuous
    (fun x => (abs_of_nonneg (GraphCutoff.cut_nonneg R x)).le.trans (GraphCutoff.cut_le_one R x))
    (fun _ hx => GraphCutoff.cut_eq_zero hR hx.le) φ

theorem plainRegularizerP_test (ω : TForm V) (hω : ω.IsTest) (f : X)
    (hf : (f:C.Amb)=C.ambOf (C.frmT ω)) :
    (J.P f : C.Amb)=C.ambOf (C.frmT (TForm.smulFun m (smoothConv φ ω))) := by
  rw [J.raw_P]
  unfold cutConvAmb
  have h : (f : C.Amb) =ᵐ[C.vol] C.frmT ω := by
    rw [hf]
    exact C.pt_coe_ambOf (C.pt_isTest_continuous ω hω).aestronglyMeasurable
  have he : C.cutConvRaw m φ (f : C.Amb) = C.cutConvRaw m φ (C.frmT ω) := by
    unfold cutConvRaw
    rw [C.chartConvRaw_congr φ h]
  rw [he,C.cutConvRaw_frmT]

theorem plainRegularizer_graph_right (x : X × X) (hx : x∈D) :
    J.P x.2 = C.plainRegularizerU hpt R hR φ x.1 := by
  exact C.cutConvDeriv_graph_right J.P (C.plainRegularizerU hpt R hR φ)
    φ m (C.plainRegularizerP_test R φ A B₀ J)
    (C.cutConvDerivOp_finite_test hpt (GraphCutoff.contDiff_cut R).continuous
      (fun x => (abs_of_nonneg (GraphCutoff.cut_nonneg R x)).le.trans (GraphCutoff.cut_le_one R x))
      (fun x hx => GraphCutoff.cut_eq_zero hR hx.le) φ) x hx

theorem plainRegularizer_graph_left (x : X) :
    (J.P x, (C.plainRegularizerU (s := s) (p := p) hpt R hR φ+J.W) x) ∈ D :=
  C.cutConvDeriv_graph_left hpt J.P (C.plainRegularizerU hpt R hR φ) J.W
    (C.plainRegularizer_graph_right hpt R hR φ A B₀ J) J.graph x

theorem plainRegularizer_dual_graph (y : Y) :
    (Tr J.P y,Tr (C.plainRegularizerU hpt R hR φ) y) ∈ D' := by
  intro x hx
  change B (Tr (C.plainRegularizerU hpt R hR φ) y) x.1=B (Tr J.P y) x.2
  rw [C.formTranspose_pair,C.formTranspose_pair,C.plainRegularizer_graph_right hpt R hR φ A B₀ J x hx]

end Regularizer

end Bost.Lafforgue.Chart
