module

public import Bost.Lafforgue.Poincare.EquivariantSmoothPartition
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def smoothConv (φ : ContDiffBump (0:V)) (ω : TForm V) : TForm V := fun k =>
  φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ, volume] ω k

theorem smoothConv_apply (φ : ContDiffBump (0:V)) (ω : TForm V) (k : ℕ) (x : V) :
    smoothConv φ ω k x = ∫ z, φ.normed (volume : Measure V) z • ω k (x-z) ∂volume := rfl

theorem smoothConv_smooth (φ : ContDiffBump (0:V)) {ω : TForm V}
    (hω : ∀ k, LocallyIntegrable (ω k) volume) : (smoothConv φ ω).Smooth := by
  intro k
  exact (φ.hasCompactSupport_normed (μ := (volume : Measure V))).contDiff_convolution_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)) (hω k)

theorem smoothConv_support (φ : ContDiffBump (0:V)) (ω : TForm V) (k : ℕ) :
    Function.support (smoothConv φ ω k) ⊆ Metric.closedBall (0 : V) φ.rOut + tsupport (ω k) := by
  have h := support_convolution_subset (L := lsmul ℝ ℝ) (μ := (volume : Measure V)) (f := φ.normed volume) (g := ω k)
  refine h.trans (Set.add_subset_add ?_ subset_closure)
  rw [φ.support_normed_eq]
  exact Metric.ball_subset_closedBall

theorem smoothConv_isTest (φ : ContDiffBump (0:V)) {ω : TForm V} (hω : ω.IsTest) : (smoothConv φ ω).IsTest := by
  intro k
  refine ⟨smoothConv_smooth φ (fun j => (hω j).1.continuous.locallyIntegrable) k, ?_⟩
  apply HasCompactSupport.intro ((isCompact_closedBall _ _).add (hω k).2.isCompact)
  intro x hx
  by_contra hn
  exact hx (smoothConv_support φ ω k hn)

section AbstractDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem smoothConv_fderiv_aux (φ : ContDiffBump (0:V)) {f : V → E} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (x : V) :
    fderiv ℝ (φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] f) x =
      ∫ z, φ.normed (volume : Measure V) z • fderiv ℝ f (x-z) ∂volume := by
  have hl : LocallyIntegrable (φ.normed (volume : Measure V)) volume :=
    (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous.locallyIntegrable
  have h := hfc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hl hf x
  rw [h.fderiv]
  change (∫ z, ((lsmul ℝ ℝ).precompR V) (φ.normed volume z) (fderiv ℝ f (x-z)) ∂volume) = _
  apply integral_congr_ae
  exact .of_forall fun z => by ext v; rfl

theorem smoothConv_fderiv_map (φ : ContDiffBump (0:V)) {f : V → E} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (D : (V →L[ℝ] E) →L[ℝ] F) (x : V) :
    D (fderiv ℝ (φ.normed (volume : Measure V) ⋆[lsmul ℝ ℝ,volume] f) x) =
      ∫ z, φ.normed (volume : Measure V) z • D (fderiv ℝ f (x-z)) ∂volume := by
  rw [smoothConv_fderiv_aux φ hf hfc]
  have hl : LocallyIntegrable (φ.normed (volume : Measure V)) volume :=
    (φ.contDiff_normed (μ := (volume : Measure V)) (n := ⊤)).continuous.locallyIntegrable
  have hi : Integrable (fun z => φ.normed (volume : Measure V) z • fderiv ℝ f (x-z)) volume :=
    (hfc.fderiv ℝ).convolutionExists_right (lsmul ℝ ℝ) hl (hf.continuous_fderiv one_ne_zero) x
  rw [← D.integral_comp_comm hi]
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact D.map_smul _ _

end AbstractDerivative

theorem smoothConv_d (φ : ContDiffBump (0:V)) {ω : TForm V} (hω : ω.IsTest) :
    (smoothConv φ ω).d = smoothConv φ ω.d := by
  funext k x
  cases k with
  | zero =>
    change (0 : Alt V 0) = ∫ z, φ.normed (volume : Measure V) z • (0 : Alt V 0) ∂volume
    have he : (fun z => φ.normed (volume : Measure V) z • (0 : Alt V 0)) = (0 : V → Alt V 0) :=
      funext fun z => by
        ext v
        simp [ContinuousAlternatingMap.smul_apply]
    rw [he]
    exact (integral_zero _ _).symm
  | succ k =>
    let D : (V →L[ℝ] Alt V k) →L[ℝ] Alt V (k+1) := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ
    exact smoothConv_fderiv_map φ ((hω k).1.of_le (by simp)) (hω k).2 D x

end Bost.Lafforgue
