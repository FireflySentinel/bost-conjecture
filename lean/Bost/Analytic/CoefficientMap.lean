module

public import Bost.CrossedProduct.Basic

@[expose] public section

noncomputable section
open Filter Topology

namespace Bost.CrossedProduct

variable {𝕜 G A B : Type*} [NormedField 𝕜] [Group G]
    [NonUnitalNormedRing A] [NonUnitalNormedRing B] [NormedSpace 𝕜 A] [NormedSpace 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
    (f : A →ₙₐ[𝕜] B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖)

include hf in
theorem summable_norm_mapCoefficients (a : CrossedProduct α) :
    Summable fun g => ‖f (a g)‖ :=
  a.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => hf (a g))

def coefficientLinearMap : CrossedProduct α →ₗ[𝕜] CrossedProduct β where
  toFun a := mk (fun g => f (a g)) (summable_norm_mapCoefficients f hf a)
  map_add' a b := by
    apply ext
    intro g
    simp [map_add]
  map_smul' c a := by
    apply ext
    intro g
    simp

@[simp] theorem coefficientLinearMap_apply (a : CrossedProduct α) (g : G) :
    coefficientLinearMap (β := β) f hf a g = f (a g) := rfl

theorem norm_coefficientLinearMap_le (a : CrossedProduct α) :
    ‖coefficientLinearMap (β := β) f hf a‖ ≤ ‖a‖ := by
  simpa only [norm_eq_tsum, coefficientLinearMap_apply] using
    (summable_norm_mapCoefficients f hf a).tsum_le_tsum (fun g => hf (a g)) a.summable_norm

theorem continuous_coefficientLinearMap :
    Continuous (coefficientLinearMap (α := α) (β := β) f hf) :=
  ((coefficientLinearMap f hf).mkContinuous 1
    (fun a => by simpa using norm_coefficientLinearMap_le (β := β) f hf a)).continuous

variable [CompleteSpace A] [CompleteSpace B]
    (he : ∀ g a, f (α g a) = β g (f a))

def mapCoefficients : CrossedProduct α →ₙₐ[𝕜] CrossedProduct β where
  toFun := coefficientLinearMap f hf
  map_zero' := map_zero (coefficientLinearMap f hf)
  map_add' := map_add (coefficientLinearMap f hf)
  map_smul' := map_smul (coefficientLinearMap f hf)
  map_mul' a b := by
    apply ext
    intro g
    simp only [coefficientLinearMap_apply, mul_apply]
    have hcont : Continuous f :=
      (LinearMap.mkContinuous
        ({ toFun := f, map_add' := map_add f, map_smul' := map_smul f } : A →ₗ[𝕜] B)
        1 (fun a => by simpa using hf a)).continuous
    rw [(summable_mul_conv a b g).map_tsum f hcont]
    simp only [map_mul, he]

@[simp] theorem mapCoefficients_apply (a : CrossedProduct α) (g : G) :
    mapCoefficients f hf he a g = f (a g) := rfl

theorem continuous_mapCoefficients_family {X : Type*} [TopologicalSpace X]
    (f : X → A →ₙₐ[𝕜] B) (hc : Continuous fun z : X × A => f z.1 z.2)
    (hf : ∀ x a, ‖f x a‖ ≤ ‖a‖) (he : ∀ x g a, f x (α g a) = β g (f x a)) :
    Continuous fun z : X × CrossedProduct α => mapCoefficients (f z.1) (hf z.1) (he z.1) z.2 := by
  let M x := mapCoefficients (f x) (hf x) (he x)
  have hpoint (a : CrossedProduct α) : Continuous fun x => M x a := by
    have hsum (x : X) : ∑' g, single (α := β) g (f x (a g)) = M x a :=
      (hasSum_single (M x a)).tsum_eq
    simp only [← hsum]
    refine continuous_tsum (fun g => (singleₗ (α := β) g).continuous.comp
      (hc.comp (continuous_id.prodMk continuous_const))) a.summable_norm ?_
    intro g x
    rw [norm_single]
    exact hf x (a g)
  have hcontract (x : X) (a b : CrossedProduct α) : dist (M x a) (M x b) ≤ dist a b := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_coefficientLinearMap_le (β := β) (f x) (hf x) (a - b)
  rw [continuous_iff_continuousAt]
  intro z
  change Tendsto (fun y : X × CrossedProduct α => M y.1 y.2) (𝓝 z) (𝓝 (M z.1 z.2))
  have hdist : Tendsto (fun y : X × CrossedProduct α => dist y.2 z.2 +
      dist (M y.1 z.2) (M z.1 z.2)) (𝓝 z) (𝓝 0) := by
    have hfirst : Continuous fun y : X × CrossedProduct α => dist y.2 z.2 :=
      continuous_snd.dist continuous_const
    have hsecond : Continuous fun y : X × CrossedProduct α =>
        dist (M y.1 z.2) (M z.1 z.2) :=
      ((hpoint z.2).comp continuous_fst).dist continuous_const
    have hcontinuous : Continuous (fun y : X × CrossedProduct α => dist y.2 z.2 +
        dist (M y.1 z.2) (M z.1 z.2)) := hfirst.add hsecond
    simpa only [ContinuousAt, dist_self, add_zero] using hcontinuous.continuousAt (x := z)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hdist ε hε] with y hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)] at hy
  exact (dist_triangle _ (M y.1 z.2) _).trans_lt
    ((add_le_add (hcontract y.1 y.2 z.2) le_rfl).trans_lt hy)

end Bost.CrossedProduct
