module

public import Bost.LocallyCompact.HaarPairOperators

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact.HaarBilinearKernel

variable {𝕜 G A B V : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (L : ContinuousLength G)
    (F : HaarBilinearKernel G 𝕜 A V V) (K : HaarBilinearKernel G 𝕜 B V V)

theorem convolution_commutator_left (T : V →L[𝕜] V) (a : Lp A 1 μ) (d : Lp B 1 μ)
    (hK : ∀ᵐ g ∂μ, ∀ k x, T (F.action (g,k) (a g) x) - F.action (g,k) (a g) (T x) =
      K.action (g,k) (d g) x) (x : Lp V 1 μ) :
    T.compLpL 1 μ (F.convolution μ L a x) - F.convolution μ L a (T.compLpL 1 μ x) =
      K.convolution μ L d x := by
  apply Lp.ext
  have h1 := (T.coeFn_compLp' (F.convolution μ L a x)).trans
    ((F.convolution_ae μ L a x).mono fun _ h => congrArg T h)
  have h2 := (F.convolution_ae μ L a (T.compLpL 1 μ x)).trans
    (haarWeightedBilinear_congr μ L F.eval EventuallyEq.rfl (T.coeFn_compLp' x))
  have hx := L1.integrable_coeFn x
  have ha := L1.integrable_coeFn a
  have hTx : Integrable (fun g => T (x g)) μ := T.integrable_comp hx
  filter_upwards [Lp.coeFn_sub (T.compLpL 1 μ (F.convolution μ L a x)) (F.convolution μ L a (T.compLpL 1 μ x)),
    h1, h2, K.convolution_ae μ L d x, (F.integral_estimate μ L ha hx).1.prod_left_ae,
    (F.integral_estimate μ L ha hTx).1.prod_left_ae] with h hs ha' hTx' hd hF hFT
  change (T.compLpL 1 μ (F.convolution μ L a x)) h = _ at ha'
  rw [hs, Pi.sub_apply, ha', hTx', hd]
  unfold haarWeightedBilinear
  rw [← T.integral_comp_comm hF, ← integral_sub (T.integrable_comp hF) hFT]
  apply integral_congr_ae
  exact hK.mono fun g hg => by
    simp only [haarWeightedPairKernel, HaarBilinearKernel.eval, map_smul_of_tower, ← smul_sub, hg]

variable (F' : HaarBilinearKernel G 𝕜 V A V) (K' : HaarBilinearKernel G 𝕜 V B V)

theorem convolution_commutator_right (T : V →L[𝕜] V) (a : Lp A 1 μ) (d : Lp B 1 μ)
    (hK : ∀ᵐ k ∂μ, ∀ g x, F'.action (g,k) (T x) (a k) - T (F'.action (g,k) x (a k)) =
      K'.action (g,k) x (d k)) (x : Lp V 1 μ) :
    F'.convolution μ L (T.compLpL 1 μ x) a - T.compLpL 1 μ (F'.convolution μ L x a) =
      K'.convolution μ L x d := by
  apply Lp.ext
  have h1 := (F'.convolution_ae μ L (T.compLpL 1 μ x) a).trans
    (haarWeightedBilinear_congr μ L F'.eval (T.coeFn_compLp' x) EventuallyEq.rfl)
  have h2 := (T.coeFn_compLp' (F'.convolution μ L x a)).trans
    ((F'.convolution_ae μ L x a).mono fun _ h => congrArg T h)
  have hx := L1.integrable_coeFn x
  have ha := L1.integrable_coeFn a
  have hTx : Integrable (fun g => T (x g)) μ := T.integrable_comp hx
  filter_upwards [Lp.coeFn_sub (F'.convolution μ L (T.compLpL 1 μ x) a) (T.compLpL 1 μ (F'.convolution μ L x a)),
    h1, h2, K'.convolution_ae μ L x d, (F'.integral_estimate μ L hx ha).1.prod_left_ae,
    (F'.integral_estimate μ L hTx ha).1.prod_left_ae] with h hs ha' hTx' hd hF hFT
  change (T.compLpL 1 μ (F'.convolution μ L x a)) h = _ at hTx'
  rw [hs, Pi.sub_apply, ha', hTx', hd]
  unfold haarWeightedBilinear
  rw [← T.integral_comp_comm hF, ← integral_sub hFT (T.integrable_comp hF)]
  apply integral_congr_ae
  have hp : QuasiMeasurePreserving (fun g : G => g⁻¹ * h) μ μ :=
    (quasiMeasurePreserving_mul_right μ h).comp (quasiMeasurePreserving_inv μ)
  exact (hp.ae hK).mono fun g hg => by
    simp only [haarWeightedPairKernel, HaarBilinearKernel.eval, map_smul_of_tower, ← smul_sub, hg]

theorem convolution_map_first (T : V →L[𝕜] V) (C : A →L[𝕜] B)
    (h : ∀ g k a x, T (F.action (g,k) a x) = K.action (g,k) (C a) x) (a : Lp A 1 μ) (x : Lp V 1 μ) :
    T.compLpL 1 μ (F.convolution μ L a x) = K.convolution μ L (C.compLpL 1 μ a) x := by
  apply Lp.ext
  have h₁ := (T.coeFn_compLp' (F.convolution μ L a x)).trans
    ((F.convolution_ae μ L a x).mono fun _ e => congrArg T e)
  have h₂ := (K.convolution_ae μ L (C.compLpL 1 μ a) x).trans
    (haarWeightedBilinear_congr μ L K.eval (C.coeFn_compLp' a) EventuallyEq.rfl)
  refine h₁.trans (.trans ?_ h₂.symm)
  filter_upwards [(F.integral_estimate μ L (L1.integrable_coeFn a) (L1.integrable_coeFn x)).1.prod_left_ae]
    with k hk
  unfold haarWeightedBilinear
  rw [← T.integral_comp_comm hk]
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [haarWeightedPairKernel, HaarBilinearKernel.eval, map_smul_of_tower, h]

omit [CompleteSpace V] in
theorem convolution_map_second (T : V →L[𝕜] V) (C : A →L[𝕜] B)
    (h : ∀ g k a x, F'.action (g,k) (T x) a = K'.action (g,k) x (C a)) (x : Lp V 1 μ) (a : Lp A 1 μ) :
    F'.convolution μ L (T.compLpL 1 μ x) a = K'.convolution μ L x (C.compLpL 1 μ a) := by
  apply Lp.ext
  have h₁ := (F'.convolution_ae μ L (T.compLpL 1 μ x) a).trans
    (haarWeightedBilinear_congr μ L F'.eval (T.coeFn_compLp' x) EventuallyEq.rfl)
  have h₂ := (K'.convolution_ae μ L x (C.compLpL 1 μ a)).trans
    (haarWeightedBilinear_congr μ L K'.eval EventuallyEq.rfl (C.coeFn_compLp' a))
  refine h₁.trans (.trans ?_ h₂.symm)
  apply ae_of_all
  intro k
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [haarWeightedPairKernel, HaarBilinearKernel.eval, h]

end Bost.LocallyCompact.HaarBilinearKernel
