module

public import Bost.LocallyCompact.HaarFunctoriality
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Topology

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 : Type} {G A B T : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace T] [FirstCountableTopology T]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  [α.StronglyContinuous] [β.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem norm_mapCoefficients_le (f : A →ₙₐ[𝕜] B) (hf : Continuous f)
    (he : ∀ g a, f (α g a) = β g (f a)) (hn : ∀ a, ‖f a‖ ≤ ‖a‖)
    (a : HaarCrossedProduct α μ) : ‖mapCoefficients f hf he a‖ ≤ ‖a‖ := by
  rw [norm_eq, norm_eq a]
  apply integral_mono_ae (integrable _).norm a.integrable.norm
  filter_upwards [coe_mapCoefficients f hf he a] with g hg
  change ‖mapCoefficients f hf he a g‖ ≤ ‖a g‖
  rw [hg]
  exact hn _

variable (f : T → A →ₙₐ[𝕜] B) (hf : Continuous fun p : T × A => f p.1 p.2)
variable (hn : ∀ t a, ‖f t a‖ ≤ ‖a‖) (he : ∀ t g a, f t (α g a) = β g (f t a))

def familyAt (t : T) : HaarCrossedProduct α μ →ₙₐ[𝕜] HaarCrossedProduct β μ :=
  mapCoefficients (f t) (hf.comp (continuous_const.prodMk continuous_id)) (he t)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
omit [FirstCountableTopology T] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem continuous_familyAt_member (t : T) : Continuous (familyAt f hf (μ := μ) he t) :=
  continuous_mapCoefficients (f t) (hf.comp (continuous_const.prodMk continuous_id)) (he t)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
include hn in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem continuous_familyAt_apply (a : HaarCrossedProduct α μ) :
    Continuous fun t => familyAt f hf (μ := μ) he t a := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let q (s : T) : ℝ := ∫ g, ‖f s (a g) - f t (a g)‖ ∂μ
  have hq : ContinuousAt q t := by
    apply continuousAt_of_dominated (bound := fun g => 2 * ‖a g‖)
    · apply Eventually.of_forall
      intro s
      have hs : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
      have ht : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
      exact ((hs.comp_aestronglyMeasurable a.integrable.1).sub
        (ht.comp_aestronglyMeasurable a.integrable.1)).norm
    · apply Eventually.of_forall
      intro s
      apply ae_of_all
      intro g
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      linarith [norm_sub_le (f s (a g)) (f t (a g)), hn s (a g), hn t (a g)]
    · exact a.integrable.norm.const_mul 2
    · apply ae_of_all
      intro g
      exact (((hf.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm).continuousAt
  have hzero : q t = 0 := by simp [q]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear : ∀ᶠ s in 𝓝 t, q s < ε := hq.eventually_lt continuousAt_const (hzero ▸ hε)
  filter_upwards [hnear] with s hs
  rw [dist_eq_norm,norm_eq]
  have hcoe : (fun g => ‖(familyAt f hf he s a - familyAt f hf he t a : HaarCrossedProduct β μ) g‖)
      =ᵐ[μ] (fun g => ‖f s (a g) - f t (a g)‖) := by
    filter_upwards [Lp.coeFn_sub (show Lp B 1 μ from familyAt f hf he s a)
      (show Lp B 1 μ from familyAt f hf he t a),
      coe_mapCoefficients (f s) (hf.comp (continuous_const.prodMk continuous_id)) (he s) a,
      coe_mapCoefficients (f t) (hf.comp (continuous_const.prodMk continuous_id)) (he t) a]
      with g h hg h'g
    exact congrArg norm (h.trans (congrArg₂ (· - ·) hg h'g))
  rw [integral_congr_ae hcoe]
  exact hs

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
include hn in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem continuous_familyAt : Continuous fun p : T × HaarCrossedProduct α μ =>
    familyAt f hf he p.1 p.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : ∀ᶠ z : T × HaarCrossedProduct α μ in 𝓝 p, dist z.2 p.2 < ε / 2 :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt _ (half_pos hε)
  have h₂ : ∀ᶠ z : T × HaarCrossedProduct α μ in 𝓝 p,
      dist (familyAt f hf he z.1 p.2) (familyAt f hf he p.1 p.2) < ε / 2 :=
    Metric.tendsto_nhds.mp ((continuous_familyAt_apply f hf hn he p.2).comp continuous_fst).continuousAt
      _ (half_pos hε)
  filter_upwards [h₁,h₂] with z hz hw
  apply (dist_triangle _ (familyAt f hf he z.1 p.2) _).trans_lt
  have hle : dist (familyAt f hf he z.1 z.2) (familyAt f hf he z.1 p.2) ≤ dist z.2 p.2 := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_mapCoefficients_le _ _ _ (hn z.1) _
  linarith

end Bost.LocallyCompact.HaarCrossedProduct
