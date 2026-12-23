module

public import Bost.LocallyCompact.HaarCrossedProduct
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Data.Matrix.Mul

@[expose] public section

noncomputable section
open scoped ENNReal
open Filter Set MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]

def Supported (s : Set G) (a : HaarCrossedProduct α μ) : Prop :=
  ∀ᵐ g ∂μ, g ∉ s → a g = 0

omit [IsScalarTower ℝ 𝕜 A] in
theorem supported_zero (s : Set G) : Supported s (0 : HaarCrossedProduct α μ) :=
  (coe_zero (α := α) (μ := μ)).mono fun _ h _ => h

omit [IsScalarTower ℝ 𝕜 A] in
theorem supported_add {s : Set G} {a b : HaarCrossedProduct α μ}
    (ha : Supported s a) (hb : Supported s b) : Supported s (a + b) := by
  filter_upwards [ha,hb,coe_add a b] with g h₁ h₂ h₃ hg
  exact h₃.trans (by simp only [Pi.add_apply, h₁ hg, h₂ hg, add_zero])

omit [IsScalarTower ℝ 𝕜 A] in
theorem supported_smul {s : Set G} {a : HaarCrossedProduct α μ}
    (c : 𝕜) (ha : Supported s a) : Supported s (c • a) := by
  filter_upwards [ha,coe_smul c a] with g h₁ h₂ hg
  exact h₂.trans (by simp only [Pi.smul_apply, h₁ hg, smul_zero])

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
omit [CompleteSpace A] in
theorem supported_mul {s t u : Set G} {a b : HaarCrossedProduct α μ}
    (ha : Supported s a) (hb : Supported t b) (hm : ∀ g ∈ s, ∀ h ∈ t, g * h ∈ u) :
    Supported u (a * b) := by
  have h₁ : ∀ᵐ z : G × G ∂μ.prod μ, z.1 ∉ s → a z.1 = 0 :=
    quasiMeasurePreserving_fst.ae ha
  have h₂ : ∀ᵐ z : G × G ∂μ.prod μ, z.2 ∉ t → b z.2 = 0 :=
    quasiMeasurePreserving_snd.ae hb
  have h₂' : ∀ᵐ z : G × G ∂μ.prod μ, z.1⁻¹ * z.2 ∉ t → b (z.1⁻¹ * z.2) = 0 :=
    (measurePreserving_prod_inv_mul μ μ).quasiMeasurePreserving.ae h₂
  have h₃ : ∀ᵐ z : G × G ∂μ.prod μ, z.2 ∉ u → convolutionKernel α a b z = 0 := by
    filter_upwards [h₁,h₂'] with z hz hw hzu
    by_cases hzs : z.1 ∈ s
    · have hzt : z.1⁻¹ * z.2 ∉ t := by
        intro ht
        apply hzu
        simpa only [mul_inv_cancel_left] using hm z.1 hzs (z.1⁻¹ * z.2) ht
      simp only [convolutionKernel, productKernel, hw hzt, map_zero, mul_zero]
    · simp only [convolutionKernel, productKernel, hz hzs, zero_mul]
  have h₄ : ∀ᵐ z : G × G ∂μ.prod μ, z.1 ∉ u → convolutionKernel α a b z.swap = 0 :=
    measurePreserving_swap.quasiMeasurePreserving.ae h₃
  filter_upwards [coe_mul a b, ae_ae_of_ae_prod h₄] with g hg hker hu
  rw [hg, twistedConvolution]
  exact (integral_congr_ae (hker.mono fun h hh => hh hu)).trans (integral_zero G A)

def restrictSupport {s : Set G} (hs : MeasurableSet s) (a : HaarCrossedProduct α μ) :
    HaarCrossedProduct α μ :=
  ofIntegrable (s.indicator a) (a.integrable.indicator hs)

omit [α.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_restrictSupport {s : Set G} (hs : MeasurableSet s) (a : HaarCrossedProduct α μ) :
    (restrictSupport hs a : HaarCrossedProduct α μ) =ᵐ[μ] s.indicator a :=
  coe_ofIntegrable _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] in
omit [α.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem supported_iff_restrictSupport_eq {s : Set G} (hs : MeasurableSet s)
    (a : HaarCrossedProduct α μ) : Supported s a ↔ restrictSupport hs a = a := by
  constructor
  · intro h
    apply ext
    filter_upwards [h, coe_restrictSupport hs a] with g hg he
    rw [he]
    by_cases hm : g ∈ s
    · exact indicator_of_mem hm _
    · rw [indicator_of_notMem hm, hg hm]
  · intro h
    filter_upwards [coe_restrictSupport hs a] with g he hg
    rw [h] at he
    rw [he, indicator_of_notMem hg]

omit [IsScalarTower ℝ 𝕜 A] in
theorem continuous_restrictSupport {s : Set G} (hs : MeasurableSet s) :
    Continuous (restrictSupport (α := α) (μ := μ) hs) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [norm_eq, norm_eq]
  have he : (fun g => ‖(restrictSupport hs a - restrictSupport hs b : HaarCrossedProduct α μ) g‖)
      =ᵐ[μ] fun g => ‖s.indicator a g - s.indicator b g‖ := by
    filter_upwards [Lp.coeFn_sub (show Lp A 1 μ from restrictSupport hs a)
      (show Lp A 1 μ from restrictSupport hs b), coe_restrictSupport hs a, coe_restrictSupport hs b]
      with g h hg hg'
    exact congrArg norm (h.trans (congrArg₂ (· - ·) hg hg'))
  rw [integral_congr_ae he]
  have hF : Integrable (fun g => s.indicator a g - s.indicator b g) μ :=
    (a.integrable.indicator hs).sub (b.integrable.indicator hs)
  apply integral_mono_ae hF.norm (integrable _).norm
  filter_upwards [Lp.coeFn_sub (show Lp A 1 μ from a) (show Lp A 1 μ from b)] with g hg
  change ‖s.indicator a g - s.indicator b g‖ ≤ ‖(a-b : HaarCrossedProduct α μ) g‖
  rw [show (a-b : HaarCrossedProduct α μ) g = a g - b g from hg]
  by_cases h : g ∈ s <;> simp [h]

omit [IsScalarTower ℝ 𝕜 A] in
theorem isClosed_supported {s : Set G} (hs : MeasurableSet s) :
    IsClosed {a : HaarCrossedProduct α μ | Supported s a} := by
  simp_rw [supported_iff_restrictSupport_eq hs]
  exact isClosed_eq (continuous_restrictSupport hs) continuous_id

section Transport
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MulAction G X]
variable [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

def transportSubalgebra (position : ι → X) : NonUnitalSubalgebra 𝕜 (Matrix ι ι (HaarCrossedProduct α μ)) where
  carrier := {M | ∀ i j, Supported {g : G | g • position j = position i} (M i j)}
  zero_mem' := fun _ _ => supported_zero _
  add_mem' ha hb i j := supported_add (ha i j) (hb i j)
  smul_mem' c _ ha i j := supported_smul c (ha i j)
  mul_mem' := by
    intro a b ha hb i j
    have hS (S : Finset ι) : Supported {g : G | g • position j = position i}
        (∑ k ∈ S, a i k * b k j) := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact supported_zero _
      | insert k S hk hS =>
        rw [Finset.sum_insert hk]
        apply supported_add _ hS
        exact supported_mul (ha i k) (hb k j) (fun g hg h hh => by
          change (g * h) • position j = position i
          rw [mul_smul, show h • position j = position k from hh, show g • position k = position i from hg])
    rw [Matrix.mul_apply]
    exact hS _

end Transport

end Bost.LocallyCompact.HaarCrossedProduct
