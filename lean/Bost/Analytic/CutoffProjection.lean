module

public import Definitions.Analytic.CutoffProjection

public import Bost.Analytic.Cutoff
public import Bost.Analytic.CrossedInvolution
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

noncomputable section
open scoped Classical ZeroAtInfty
open Filter ZeroAtInftyContinuousMap

namespace Bost.Analytic

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]

structure CompactCutoff (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] where
  function : C₀(X, ℝ)
  nonneg : ∀ x, 0 ≤ function x
  supportLabels : Finset G
  outside : ∀ g ∉ supportLabels, ∀ x, function x * function (g⁻¹ • x) = 0
  summable : ∀ x, Summable (fun g : G => function (g⁻¹ • x))
  sum_one : ∀ x, ∑' g : G, function (g⁻¹ • x) = 1

variable {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

@[simp] theorem zeroAtInftyAction_apply (g : G) (f : C₀(X, A)) (x : X) :
    zeroAtInftyAction (𝕜 := 𝕜) g f x = f (g⁻¹ • x) := rfl

instance [StarRing A] [CStarRing A] :
    (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := X) (A := A)).PreservesStar where
  map_star _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

namespace CompactCutoff

variable (c : CompactCutoff G X)

def coefficient (𝕜 : Type*) [RCLike 𝕜] (g : G) : C₀(X, 𝕜) := by
  let f := c.function * translateZeroAtInfty g c.function
  have hc : Continuous ((algebraMap ℝ 𝕜) ∘ Real.sqrt) :=
    (algebraMap_isometry ℝ 𝕜).continuous.comp Real.continuous_sqrt
  exact ⟨⟨(algebraMap ℝ 𝕜) ∘ Real.sqrt ∘ f, hc.comp f.continuous⟩, by
    have ht := (hc.tendsto (0 : ℝ)).comp (zero_at_infty f)
    simpa only [Function.comp_def, Real.sqrt_zero, map_zero] using ht⟩

@[simp] theorem coefficient_apply (g : G) (x : X) :
    c.coefficient 𝕜 g x = algebraMap ℝ 𝕜 (cutoffCoefficient c.function g x) := rfl

theorem coefficient_outside (g : G) (hg : g ∉ c.supportLabels) : c.coefficient 𝕜 g = 0 := by
  ext x
  simp [cutoffCoefficient, c.outside g hg x]

def projection (𝕜 : Type*) [RCLike 𝕜] : CrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := X) (A := 𝕜)) :=
  CrossedProduct.mk (c.coefficient 𝕜) (summable_of_ne_finset_zero (s := c.supportLabels)
    fun g hg => by rw [c.coefficient_outside g hg, norm_zero])

@[simp] theorem projection_apply (g : G) (x : X) :
    c.projection 𝕜 g x = algebraMap ℝ 𝕜 (cutoffCoefficient c.function g x) := rfl

private def evaluateCoefficient (x : X) : C₀(X, 𝕜) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 (fun f => by change ‖f x‖ ≤ 1 * ‖f‖; rw [one_mul]; exact f.toBCF.norm_coe_le_norm x)

theorem projection_idempotent : c.projection 𝕜 * c.projection 𝕜 = c.projection 𝕜 := by
  apply CrossedProduct.ext
  intro g
  ext x
  let p := c.projection 𝕜
  have he := (CrossedProduct.summable_mul_conv p p g).map_tsum
    (evaluateCoefficient (𝕜 := 𝕜) x) (evaluateCoefficient (𝕜 := 𝕜) x).continuous
  change (∑' h, p h * zeroAtInftyAction (𝕜 := 𝕜) h (p (h⁻¹ * g))) x =
    ∑' h, p h x * (p (h⁻¹ * g)) (h⁻¹ • x) at he
  change ((p * p) g) x = p g x
  rw [CrossedProduct.mul_apply]
  refine he.trans ?_
  simp only [p, projection_apply, ← map_mul (algebraMap ℝ 𝕜), cutoffCoefficient_mul c.function c.nonneg]
  rw [← ((c.summable x).mul_left (cutoffCoefficient c.function g x)).map_tsum
    (algebraMap ℝ 𝕜) (algebraMap_isometry ℝ 𝕜).continuous]
  rw [(c.summable x).tsum_mul_left, c.sum_one, mul_one]

theorem projection_selfAdjoint : star (c.projection 𝕜) = c.projection 𝕜 := by
  apply CrossedProduct.ext
  intro g
  ext x
  change star (c.projection 𝕜 g⁻¹ (g⁻¹ • x)) = c.projection 𝕜 g x
  simp [cutoffCoefficient_adjoint]

end CompactCutoff

end Bost.Analytic
