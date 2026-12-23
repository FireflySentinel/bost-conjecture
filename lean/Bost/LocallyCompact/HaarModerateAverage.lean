module

public import Bost.Analytic.ClosedStarIdealQuotient
public import Bost.Analytic.CrossedInvolution
public import Bost.LocallyCompact.HaarModerateDensity
public import Bost.LocallyCompact.HaarConvolution
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter
open scoped CStarAlgebra Topology

namespace Bost.LocallyCompact.HaarModerateWeight

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    {μ : Measure G} {K : Set G} (w : HaarModerateWeight μ K)

private def actionRealCLM (g : G) : A →L[ℝ] A :=
  (({ toFun := α g, map_add' := map_add (α g), map_smul' := α.map_smul g } : A →ₗ[ℂ] A).mkContinuous 1
    (fun x => (α.norm_apply g x).le.trans_eq (one_mul _).symm)).restrictScalars ℝ

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [α.StronglyContinuous] in
private theorem action_nonneg (g : G) {x : A} (hx : 0 ≤ x) : 0 ≤ α g x := by
  obtain ⟨y,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  rw [map_mul,IsometricAction.PreservesStar.map_star (α := α)]
  exact star_mul_self_nonneg _

omit [IsTopologicalGroup G] [PartialOrder A] [StarOrderedRing A] [α.PreservesStar] in
private theorem integrable_weightedAction (x : A) {f : G → ℝ} (hf : Integrable f μ) :
    Integrable (fun g => f g • α g x) μ := by
  have hM := hf.aestronglyMeasurable.smul
    (IsometricAction.StronglyContinuous.continuous_orbit (α := α) x).aestronglyMeasurable
  refine (hf.norm.mul_const ‖x‖).mono' hM (ae_of_all _ fun g => ?_)
  rw [norm_smul,α.norm_apply]

def averageAction (x : A) : A := ∫ g, w.weight g • α g x ∂μ

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [α.StronglyContinuous] in
theorem averageAction_nonnegative {x : A} (hx : 0 ≤ x) : 0 ≤ w.averageAction α x :=
  integral_nonneg fun g => smul_nonneg (w.nonneg g) (action_nonneg α g hx)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [PartialOrder A] [StarOrderedRing A] [α.StronglyContinuous] [α.PreservesStar] in
theorem averageAction_norm_le (x : A) : ‖w.averageAction α x‖ ≤ ‖x‖ := by
  have hNorm (g : G) : ‖w.weight g • α g x‖ = w.weight g*‖x‖ := by
    rw [norm_smul,α.norm_apply,Real.norm_eq_abs,abs_of_nonneg (w.nonneg g)]
  exact (norm_integral_le_integral_norm _).trans_eq (by
    simp only [hNorm,integral_mul_const,w.mass,one_mul])

omit [IsTopologicalGroup G] [α.PreservesStar] in
theorem averageAction_mem_ideal (J : OAI.Pureness.ClosedStarIdeal A) (x : A)
    (hJ : ∀ g, α g x ∈ J.ideal) : w.averageAction α x ∈ J.ideal := by
  let q := (J.quotientStarHom.toAlgHom.toLinearMap.mkContinuous 1
    (fun z => (J.quotientMap_norm_le z).trans_eq (one_mul _).symm)).restrictScalars ℝ
  apply J.quotientStarHom_eq_zero.mp
  change q (∫ g, w.weight g • α g x ∂μ)=0
  rw [← q.integral_comp_comm (integrable_weightedAction α x w.integrable)]
  have h (g : G) : q (w.weight g • α g x) = 0 := by
    rw [map_smul]
    change _ • J.quotientStarHom (α g x)=0
    rw [J.quotientStarHom_eq_zero.mpr (hJ g),smul_zero]
  simp only [h,integral_zero]

omit [IsTopologicalGroup G] [PartialOrder A] [StarOrderedRing A] [α.PreservesStar] in
theorem tendsto_averageAction_apply (L : A →L[ℝ] A) (e : ℕ → A) (he : ∀ n, ‖e n‖ ≤ 1) (y : A)
    (h : ∀ g, Tendsto (fun n => L (α g (e n))) atTop (𝓝 y)) :
    Tendsto (fun n => L (w.averageAction α (e n))) atTop (𝓝 y) := by
  let F (n : ℕ) (g : G) := w.weight g • L (α g (e n))
  let f (g : G) := w.weight g • y
  have hInt (n : ℕ) : (∫ g, F n g ∂μ) = L (w.averageAction α (e n)) := by
    unfold averageAction
    rw [← L.integral_comp_comm (integrable_weightedAction α (e n) w.integrable)]
    exact integral_congr_ae (ae_of_all _ fun g => (L.map_smul (w.weight g) (α g (e n))).symm)
  have hConst : ∫ g, f g ∂μ = y := by
    unfold f
    rw [integral_smul_const,w.mass,one_smul]
  have hM (n : ℕ) : AEStronglyMeasurable (F n) μ := w.integrable.aestronglyMeasurable.smul
    ((L.continuous.comp (IsometricAction.StronglyContinuous.continuous_orbit (α := α) (e n))).aestronglyMeasurable)
  have hDom (n : ℕ) (g : G) : ‖F n g‖ ≤ w.weight g*‖L‖ := by
    change ‖w.weight g • L (α g (e n))‖ ≤ w.weight g*‖L‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.nonneg g)]
    apply mul_le_mul_of_nonneg_left _ (w.nonneg g)
    exact (L.le_opNorm _).trans (by rw [α.norm_apply]; exact (mul_le_mul_of_nonneg_left (he n) (norm_nonneg _)).trans_eq (mul_one _))
  have hLim (g : G) : Tendsto (fun n => F n g) atTop (𝓝 (f g)) := tendsto_const_nhds.smul (h g)
  have h' := tendsto_integral_of_dominated_convergence (fun g => w.weight g*‖L‖) hM
    (w.integrable.mul_const _) (fun n => ae_of_all _ (hDom n)) (ae_of_all _ hLim)
  rw [hConst] at h'
  exact h'.congr hInt

variable [IsMulLeftInvariant μ]

omit [PartialOrder A] [StarOrderedRing A] [α.PreservesStar] in
theorem translate_averageAction (x : A) (g : G) :
    α g (w.averageAction α x) = ∫ h, w.weight (g⁻¹*h) • α h x ∂μ := by
  let F := actionRealCLM α g
  change F (∫ h, w.weight h • α h x ∂μ) = _
  rw [← F.integral_comp_comm (integrable_weightedAction α x w.integrable)]
  rw [← integral_mul_left_eq_self (fun h => w.weight (g⁻¹*h) • α h x) g]
  apply integral_congr_ae
  refine ae_of_all _ fun h => ?_
  change F (w.weight h • α h x) = w.weight (g⁻¹*(g*h)) • α (g*h) x
  rw [← mul_assoc,inv_mul_cancel,one_mul,α.mul_apply,map_smul]
  rfl

theorem averageAction_dominates_translate {x : A} (hx : 0 ≤ x) {g : G} (hg : g ∈ K) :
    α g (w.averageAction α x) ≤ w.factor • w.averageAction α x := by
  rw [w.translate_averageAction α x g]
  unfold averageAction
  rw [← integral_smul]
  have h := (measurePreserving_mul_left μ g⁻¹).integrable_comp_of_integrable w.integrable
  refine integral_mono (integrable_weightedAction α x h)
    ((integrable_weightedAction α x w.integrable).smul _) (fun t => ?_)
  rw [smul_smul]
  exact smul_le_smul_of_nonneg_right (w.translated g hg t) (action_nonneg α t hx)

theorem averageAction_dominates_inverse {x : A} (hx : 0 ≤ x) {g : G} (hg : g ∈ K) :
    α g⁻¹ (w.averageAction α x) ≤ w.factor • w.averageAction α x := by
  rw [w.translate_averageAction α x g⁻¹]
  unfold averageAction
  rw [← integral_smul]
  have h := (measurePreserving_mul_left μ (g⁻¹)⁻¹).integrable_comp_of_integrable w.integrable
  refine integral_mono (integrable_weightedAction α x h)
    ((integrable_weightedAction α x w.integrable).smul _) (fun t => ?_)
  rw [smul_smul,inv_inv]
  exact smul_le_smul_of_nonneg_right (w.translatedInv g hg t) (action_nonneg α t hx)

end Bost.LocallyCompact.HaarModerateWeight
