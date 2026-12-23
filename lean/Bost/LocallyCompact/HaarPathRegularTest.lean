module

public import Bost.LocallyCompact.HaarPathRegular
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Filter Bost.Analytic
open scoped ENNReal Topology BoundedContinuousFunction

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [R1Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

local notation "V" => Lp A 1 μ

omit [R1Space G] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem integrable_pathRegularTest (φ : G →ᵇ ℝ) (x : V) : Integrable (fun g => φ g • α g (x g)) μ := by
  have hA := (IsometricAction.continuous_uncurry α).comp_aestronglyMeasurable
    ((continuous_id : Continuous (id : G → G)).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable x))
  refine ((L1.integrable_coeFn x).norm.const_mul ‖φ‖).mono'
    (φ.continuous.aestronglyMeasurable.smul hA) (ae_of_all _ fun g => ?_)
  rw [norm_smul,α.norm_apply]
  exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm φ g) (norm_nonneg _)

def pathRegularTest (φ : G →ᵇ ℝ) : V →L[𝕜] A :=
  ({ toFun := fun x => ∫ g, φ g • α g (x g) ∂μ
     map_add' x y := by
       rw [← integral_add (integrable_pathRegularTest α μ φ x) (integrable_pathRegularTest α μ φ y)]
       apply integral_congr_ae
       filter_upwards [Lp.coeFn_add x y] with g hg
       simp only [hg,Pi.add_apply,map_add,smul_add]
     map_smul' c x := by
       rw [← integral_smul]
       apply integral_congr_ae
       filter_upwards [Lp.coeFn_smul c x] with g hg
       change φ g • α g ((c • x) g) = c • (φ g • α g (x g))
       rw [hg,Pi.smul_apply,α.map_smul]
       exact smul_comm (φ g) c (α g (x g)) } : V →ₗ[𝕜] A).mkContinuous ‖φ‖ (fun x => by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [L1.norm_eq_integral_norm,← integral_const_mul]
    refine integral_mono (integrable_pathRegularTest α μ φ x).norm
      ((L1.integrable_coeFn x).norm.const_mul ‖φ‖) (fun g => ?_)
    rw [norm_smul,α.norm_apply]
    exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm φ g) (norm_nonneg _))

theorem pathRegularTest_homogeneous (φ : G →ᵇ ℝ) (a : A) (g : G) (x : V) :
    pathRegularTest α μ φ ((pathRegularCovariant α μ).homogeneous g a x) =
      ∫ h, φ (g*h) • (a*α (g*h) (x h)) ∂μ := by
  let y := pathRegularShift (𝕜 := 𝕜) μ g x
  change (∫ h, φ h • α h ((pathRegularDiagonal α μ a y) h) ∂μ) = _
  rw [← integral_mul_left_eq_self (μ := μ) _ g]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_mul_left μ g).quasiMeasurePreserving.ae (pathRegularDiagonal_ae α μ a y),
    (measurePreserving_mul_left μ g).quasiMeasurePreserving.ae (pathRegularShift_ae (𝕜 := 𝕜) μ g x)]
    with h hd hs
  rw [hd,hs]
  have hmul := map_mul (α (g*h)) (α ((g*h)⁻¹) a) (x (g⁻¹*(g*h)))
  have ha : α (g*h) (α ((g*h)⁻¹) a) = a := by
    rw [← α.mul_apply,mul_inv_cancel,α.one_apply]
  have hh : g⁻¹*(g*h) = h := inv_mul_cancel_left g h
  exact congrArg (φ (g*h) • ·) (hmul.trans (by rw [ha,hh]))

theorem pathRegularTest_integrated (φ : G →ᵇ ℝ) (f : HaarCrossedProduct α μ) [SFinite μ] (x : V) :
    pathRegularTest α μ φ ((pathRegularCovariant α μ).integratedHaarAlgHom μ f x) =
      ∫ g, ∫ h, φ (g*h) • (f g*α (g*h) (x h)) ∂μ ∂μ := by
  let P := pathRegularCovariant α μ
  change pathRegularTest α μ φ (P.integratedHaar μ (show Lp A 1 μ from f) x) = _
  rw [CovariantRepresentation.integratedHaar_apply,
    ← (pathRegularTest α μ φ).integral_comp_comm (P.integrable_homogeneous_apply μ f.integrable x)]
  exact integral_congr_ae (ae_of_all _ fun g => pathRegularTest_homogeneous α μ φ (f g) g x)

def pathRegularScalarVector (q : G → ℝ) (hq : Integrable q μ) : V :=
  (memLp_one_iff_integrable.mpr (hq.smul_const (1:A))).toLp (fun h => q h • (1:A))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [R1Space G]
    [BorelSpace G] [CompleteSpace A] [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] in
theorem pathRegularScalarVector_ae (q : G → ℝ) (hq : Integrable q μ) :
    (pathRegularScalarVector (A := A) μ q hq : G → A) =ᵐ[μ] fun h => q h • (1:A) :=
  MemLp.coeFn_toLp _

theorem pathRegularTest_integrated_scalar (φ : G →ᵇ ℝ) (f : HaarCrossedProduct α μ) [SFinite μ]
    (q : G → ℝ) (hq : Integrable q μ) (hα : ∀ g, α g (1:A) = 1) :
    pathRegularTest α μ φ ((pathRegularCovariant α μ).integratedHaarAlgHom μ f
      (pathRegularScalarVector (A := A) μ q hq)) =
      ∫ g, (∫ h, (φ (g*h):ℝ)*q h ∂μ) • f g ∂μ := by
  rw [pathRegularTest_integrated]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  change (∫ h, φ (g*h) • (f g * α (g*h) ((pathRegularScalarVector (A := A) μ q hq : V) h)) ∂μ) =
    (∫ h, φ (g*h) * q h ∂μ) • f g
  rw [← integral_smul_const]
  apply integral_congr_ae
  filter_upwards [pathRegularScalarVector_ae (A := A) μ q hq] with h hh
  have ha : α (g*h) (q h • (1:A)) = q h • α (g*h) (1:A) :=
    ((α.toContinuousLinearMap (g*h)).restrictScalars ℝ).map_smul (q h) (1:A)
  rw [hh,ha,hα,mul_smul_comm,mul_one,smul_smul]

end Bost.LocallyCompact
