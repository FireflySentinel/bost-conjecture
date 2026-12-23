module

public import Bost.LocallyCompact.HaarPairKernels

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact

variable {𝕜 G V W Z : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W] [NormedSpace 𝕜 Z] [NormedSpace ℝ Z]
    [IsScalarTower ℝ 𝕜 Z] [CompleteSpace Z]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

structure HaarBilinearKernel (G 𝕜 V W Z : Type*) [TopologicalSpace G] [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W] [NormedSpace 𝕜 Z] where
  action : G × G → V →L[𝕜] W →L[𝕜] Z
  continuous_eval : Continuous fun z : (G × G) × (V × W) => action z.1 z.2.1 z.2.2
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_action_le : ∀ g k x y, ‖action (g, k) x y‖ ≤ bound * (‖x‖ * ‖y‖)

namespace HaarBilinearKernel

variable (F : HaarBilinearKernel G 𝕜 V W Z) (L : ContinuousLength G)

abbrev eval := fun z : (G × G) × (V × W) => F.action z.1 z.2.1 z.2.2

omit [IsScalarTower ℝ 𝕜 Z] [CompleteSpace Z] in
theorem integral_estimate {x : G → V} {y : G → W} (hx : Integrable x μ) (hy : Integrable y μ) :
    Integrable (haarWeightedPairKernel L F.eval x y) (μ.prod μ) ∧
      Integrable (haarWeightedBilinear μ L F.eval x y) μ ∧
      (∫ h, ‖haarWeightedBilinear μ L F.eval x y h‖ ∂μ) ≤
        F.bound * ((∫ g, ‖x g‖ ∂μ) * (∫ k, ‖y k‖ ∂μ)) :=
  haarWeightedBilinear_integrable_bound μ L F.eval F.continuous_eval F.bound_nonneg F.norm_action_le hx hy

def onL1 (x : Lp V 1 μ) (y : Lp W 1 μ) : Lp Z 1 μ :=
  (memLp_one_iff_integrable.mpr (F.integral_estimate μ L (L1.integrable_coeFn x) (L1.integrable_coeFn y)).2.1).toLp
    (haarWeightedBilinear μ L F.eval x y)

omit [CompleteSpace Z] in
omit [IsScalarTower ℝ 𝕜 Z] in
theorem onL1_ae (x : Lp V 1 μ) (y : Lp W 1 μ) :
    F.onL1 μ L x y =ᵐ[μ] haarWeightedBilinear μ L F.eval x y := MemLp.coeFn_toLp _

omit [CompleteSpace Z] in
omit [IsScalarTower ℝ 𝕜 Z] in
theorem onL1_norm (x : Lp V 1 μ) (y : Lp W 1 μ) :
    ‖F.onL1 μ L x y‖ ≤ F.bound * ‖x‖ * ‖y‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
    integral_congr_ae ((F.onL1_ae μ L x y).mono fun _ h => congrArg norm h), mul_assoc]
  exact (F.integral_estimate μ L (L1.integrable_coeFn x) (L1.integrable_coeFn y)).2.2

omit [CompleteSpace Z] in
omit [IsScalarTower ℝ 𝕜 Z] in
theorem integral_add_left {x x' : G → V} {y : G → W}
    (hx : Integrable x μ) (hx' : Integrable x' μ) (hy : Integrable y μ) :
    haarWeightedBilinear μ L F.eval (x + x') y =ᵐ[μ]
      haarWeightedBilinear μ L F.eval x y + haarWeightedBilinear μ L F.eval x' y := by
  filter_upwards [(F.integral_estimate μ L hx hy).1.prod_left_ae,
    (F.integral_estimate μ L hx' hy).1.prod_left_ae] with h h₁ h₂
  simp only [haarWeightedBilinear, Pi.add_apply, haarWeightedPairKernel, eval, map_add, _root_.add_apply, smul_add]
  exact integral_add h₁ h₂

omit [CompleteSpace Z] in
omit [IsScalarTower ℝ 𝕜 Z] in
theorem integral_add_right {x : G → V} {y y' : G → W}
    (hx : Integrable x μ) (hy : Integrable y μ) (hy' : Integrable y' μ) :
    haarWeightedBilinear μ L F.eval x (y + y') =ᵐ[μ]
      haarWeightedBilinear μ L F.eval x y + haarWeightedBilinear μ L F.eval x y' := by
  filter_upwards [(F.integral_estimate μ L hx hy).1.prod_left_ae,
    (F.integral_estimate μ L hx hy').1.prod_left_ae] with h h₁ h₂
  simp only [haarWeightedBilinear, Pi.add_apply, haarWeightedPairKernel, eval, map_add, smul_add]
  exact integral_add h₁ h₂

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace Z] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem integral_smul_left (c : 𝕜) (x : G → V) (y : G → W) :
    haarWeightedBilinear μ L F.eval (c • x) y =ᵐ[μ] c • haarWeightedBilinear μ L F.eval x y := by
  filter_upwards with h
  simp only [haarWeightedBilinear, haarWeightedPairKernel, eval, Pi.smul_apply, map_smul, _root_.smul_apply]
  simp_rw [smul_comm (haarWeightRatio L _ _) c, integral_smul]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace Z] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem integral_smul_right (c : 𝕜) (x : G → V) (y : G → W) :
    haarWeightedBilinear μ L F.eval x (c • y) =ᵐ[μ] c • haarWeightedBilinear μ L F.eval x y := by
  filter_upwards with h
  simp only [haarWeightedBilinear, haarWeightedPairKernel, eval, Pi.smul_apply, map_smul]
  simp_rw [smul_comm (haarWeightRatio L _ _) c, integral_smul]

def convolution : Lp V 1 μ →L[𝕜] Lp W 1 μ →L[𝕜] Lp Z 1 μ := by
  let f (x : Lp V 1 μ) : Lp W 1 μ →ₗ[𝕜] Lp Z 1 μ :=
    { toFun := F.onL1 μ L x
      map_add' := fun y y' => Lp.ext <|
        (F.onL1_ae μ L x (y + y')).trans
          ((haarWeightedBilinear_congr μ L F.eval EventuallyEq.rfl (Lp.coeFn_add y y')).trans
            ((F.integral_add_right μ L (L1.integrable_coeFn x) (L1.integrable_coeFn y) (L1.integrable_coeFn y')).trans
              (((Lp.coeFn_add _ _).trans ((F.onL1_ae μ L x y).add (F.onL1_ae μ L x y'))).symm)))
      map_smul' := fun c y => Lp.ext <|
        (F.onL1_ae μ L x (c • y)).trans
          ((haarWeightedBilinear_congr μ L F.eval EventuallyEq.rfl (Lp.coeFn_smul c y)).trans
            ((F.integral_smul_right μ L c x y).trans
              (((Lp.coeFn_smul c _).trans ((F.onL1_ae μ L x y).const_smul c)).symm))) }
  let g : Lp V 1 μ →ₗ[𝕜] Lp W 1 μ →ₗ[𝕜] Lp Z 1 μ :=
    { toFun := f
      map_add' := fun x x' => LinearMap.ext fun y => Lp.ext <|
        (F.onL1_ae μ L (x + x') y).trans
          ((haarWeightedBilinear_congr μ L F.eval (Lp.coeFn_add x x') EventuallyEq.rfl).trans
            ((F.integral_add_left μ L (L1.integrable_coeFn x) (L1.integrable_coeFn x') (L1.integrable_coeFn y)).trans
              (((Lp.coeFn_add _ _).trans ((F.onL1_ae μ L x y).add (F.onL1_ae μ L x' y))).symm)))
      map_smul' := fun c x => LinearMap.ext fun y => Lp.ext <|
        (F.onL1_ae μ L (c • x) y).trans
          ((haarWeightedBilinear_congr μ L F.eval (Lp.coeFn_smul c x) EventuallyEq.rfl).trans
            ((F.integral_smul_left μ L c x y).trans
              (((Lp.coeFn_smul c _).trans ((F.onL1_ae μ L x y).const_smul c)).symm))) }
  exact g.mkContinuous₂ F.bound (F.onL1_norm μ L)

omit [CompleteSpace Z] in
theorem convolution_ae (x : Lp V 1 μ) (y : Lp W 1 μ) :
    F.convolution μ L x y =ᵐ[μ] haarWeightedBilinear μ L F.eval x y := F.onL1_ae μ L x y

omit [CompleteSpace Z] in
theorem convolution_norm_le (x : Lp V 1 μ) (y : Lp W 1 μ) :
    ‖F.convolution μ L x y‖ ≤ F.bound * ‖x‖ * ‖y‖ := F.onL1_norm μ L x y

section Map

variable {V' W' Z' : Type*} [NormedAddCommGroup V'] [NormedAddCommGroup W'] [NormedAddCommGroup Z']
    [NormedSpace 𝕜 V'] [NormedSpace 𝕜 W'] [NormedSpace 𝕜 Z'] [NormedSpace ℝ Z']
    [IsScalarTower ℝ 𝕜 Z'] [CompleteSpace Z'] (F' : HaarBilinearKernel G 𝕜 V' W' Z')

theorem convolution_map (A : V →L[𝕜] V') (B : W →L[𝕜] W') (C : Z →L[𝕜] Z')
    (h : ∀ g k x y, C (F.action (g, k) x y) = F'.action (g, k) (A x) (B y))
    (x : Lp V 1 μ) (y : Lp W 1 μ) :
    C.compLpL 1 μ (F.convolution μ L x y) = F'.convolution μ L (A.compLpL 1 μ x) (B.compLpL 1 μ y) := by
  apply Lp.ext
  have h₁ := (C.coeFn_compLp' (F.convolution μ L x y)).trans
    ((F.convolution_ae μ L x y).mono fun _ h => congrArg C h)
  have h₂ := (F'.convolution_ae μ L (A.compLpL 1 μ x) (B.compLpL 1 μ y)).trans
    (haarWeightedBilinear_congr μ L F'.eval (A.coeFn_compLp' x) (B.coeFn_compLp' y))
  refine h₁.trans ?_
  refine .trans ?_ h₂.symm
  filter_upwards [(F.integral_estimate μ L (L1.integrable_coeFn x) (L1.integrable_coeFn y)).1.prod_left_ae] with k hk
  change C (∫ g, haarWeightedPairKernel L F.eval x y (g,k) ∂μ) = _
  rw [← C.integral_comp_comm hk]
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [haarWeightedPairKernel, eval, map_smul_of_tower, h]

end Map

theorem convolution_intertwine (A : V →L[𝕜] V) (B : W →L[𝕜] W) (C : Z →L[𝕜] Z)
    (h : ∀ g k x y, C (F.action (g, k) x y) = F.action (g, k) (A x) (B y))
    (x : Lp V 1 μ) (y : Lp W 1 μ) :
    C.compLpL 1 μ (F.convolution μ L x y) = F.convolution μ L (A.compLpL 1 μ x) (B.compLpL 1 μ y) :=
  F.convolution_map μ L F A B C h x y

omit [CompleteSpace Z] in
theorem convolution_interchange (A : V →L[𝕜] V) (B : W →L[𝕜] W)
    (h : ∀ g k x y, F.action (g, k) (A x) y = F.action (g, k) x (B y))
    (x : Lp V 1 μ) (y : Lp W 1 μ) :
    F.convolution μ L (A.compLpL 1 μ x) y = F.convolution μ L x (B.compLpL 1 μ y) := by
  apply Lp.ext
  have h₁ := (F.convolution_ae μ L (A.compLpL 1 μ x) y).trans
    (haarWeightedBilinear_congr μ L F.eval (A.coeFn_compLp' x) EventuallyEq.rfl)
  have h₂ := (F.convolution_ae μ L x (B.compLpL 1 μ y)).trans
    (haarWeightedBilinear_congr μ L F.eval EventuallyEq.rfl (B.coeFn_compLp' y))
  refine h₁.trans ?_
  refine .trans ?_ h₂.symm
  apply ae_of_all
  intro k
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [haarWeightedPairKernel, eval, h]

end HaarBilinearKernel

end Bost.LocallyCompact
