module

public import Bost.LocallyCompact.HaarRegularFiniteCompression

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.LocallyCompact

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

open Classical in
def regularCellKernel (T : Set G) (f : G → A) (z : G × G) : A :=
  if z.1⁻¹ * z.2 ∈ T then α z.2⁻¹ (f z.1) else 0

omit [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
private theorem integrable_regularCellKernel {S T : Set G} (hT : MeasurableSet T)
    (hSfin : μ S ≠ ∞) {f : G → A} (hf : Integrable f μ) :
    Integrable (regularCellKernel α T f) (μ.prod (μ.restrict S)) := by
  classical
  let ν := μ.restrict S
  let : IsFiniteMeasure ν := ⟨by simpa only [ν, restrict_apply_univ] using hSfin.lt_top⟩
  have hInv : AEStronglyMeasurable (fun z : G × G => z.2⁻¹) (μ.prod ν) :=
    (continuous_inv.comp continuous_snd).aestronglyMeasurable
  have hF := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (μ := μ.prod ν) quasiMeasurePreserving_fst
  have hBase := α.continuous_uncurry.comp_aestronglyMeasurable (hInv.prodMk hF)
  have hPre : MeasurableSet {z : G × G | z.1⁻¹ * z.2 ∈ T} :=
    hT.preimage ((measurable_fst.inv).mul measurable_snd)
  have hMeas : AEStronglyMeasurable (regularCellKernel α T f) (μ.prod ν) :=
    hBase.indicator hPre
  refine (hf.norm.mul_prod (integrable_const (μ := ν) (1 : ℝ))).mono' hMeas ?_
  exact ae_of_all _ fun z => by
    change ‖regularCellKernel α T f z‖ ≤ ‖f z.1‖ * 1
    by_cases hz : z.1⁻¹ * z.2 ∈ T
    · rw [regularCellKernel, ite_eq_left hz, α.norm_apply, mul_one]
    · simp [regularCellKernel, hz]

def haarRegularCellCoefficient (S T : Set G) (f : G → A) : A :=
  ∫ z, regularCellKernel α T f z ∂(μ.prod (μ.restrict S))

omit [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem map_haarRegularCellCoefficient {B : Type*} [NonUnitalCStarAlgebra B]
    (β : IsometricAction ℂ G B) [β.StronglyContinuous] (L : A →L[ℂ] B)
    (hL : ∀ g a, L (α g a) = β g (L a)) {S T : Set G} (hT : MeasurableSet T)
    (hSfin : μ S ≠ ∞) (f : Lp A 1 μ) :
    L (haarRegularCellCoefficient α μ S T f) =
      haarRegularCellCoefficient β μ S T (L.compLpL 1 μ f) := by
  classical
  have h := integrable_regularCellKernel α μ hT hSfin (L1.integrable_coeFn f)
  unfold haarRegularCellCoefficient
  rw [← L.integral_comp_comm h]
  apply integral_congr_ae
  have hf := (quasiMeasurePreserving_fst (μ := μ) (ν := μ.restrict S)).ae (L.coeFn_compLpL f)
  filter_upwards [hf] with z hz
  have hEval : (L.compLpL 1 μ f) z.1 = L (f z.1) := hz
  by_cases hCell : z.1⁻¹ * z.2 ∈ T
  · simp only [regularCellKernel, ite_eq_left hCell, hEval, hL]
  · simp only [regularCellKernel, ite_eq_right hCell, map_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "R" => haarRegularCovariant α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ)
  (NonUnitalStarAlgHom.norm_apply_le ρ)
local notation "V" => HaarL2 (H := H) μ

private def regularCellTest (u v : H) : A →L[ℂ] ℂ :=
  (innerSL ℂ v).comp ((ContinuousLinearMap.apply ℂ H u).comp
    (({ toFun := ρ, map_add' := map_add ρ, map_smul' := map_smul ρ } : A →ₗ[ℂ] (H →L[ℂ] H)).mkContinuous 1
      (fun a => (NonUnitalStarAlgHom.norm_apply_le ρ a).trans_eq (one_mul _).symm)))

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
private theorem regularCellTest_apply (u v : H) (a : A) : regularCellTest ρ u v a = ⟪v,ρ a u⟫_ℂ := rfl

omit [μ.InnerRegular] in
theorem inner_haarRegularCellCoefficient {S T : Set G} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSfin : μ S ≠ ∞) (hTfin : μ T ≠ ∞) (f : Lp A 1 μ) (u v : H) :
    ⟪(indicatorConstLp 2 hS hSfin v : V), (R).integratedHaar μ f (indicatorConstLp 2 hT hTfin u)⟫_ℂ =
      ⟪v,ρ (haarRegularCellCoefficient α μ S T f) u⟫_ℂ := by
  let x : V := indicatorConstLp 2 hT hTfin u
  let y : V := indicatorConstLp 2 hS hSfin v
  let K := regularCellKernel α T (f : G → A)
  let Q := regularCellTest ρ u v
  have hK : Integrable K (μ.prod (μ.restrict S)) :=
    integrable_regularCellKernel α μ hT hSfin (L1.integrable_coeFn f)
  change ⟪y,(R).integratedHaar μ f x⟫_ℂ = Q (∫ z, K z ∂(μ.prod (μ.restrict S)))
  rw [Analytic.CovariantRepresentation.integratedHaar_apply, ← integral_inner
    ((R).integrable_homogeneous_apply μ (L1.integrable_coeFn f) x),
    ← Q.integral_comp_comm hK, integral_prod _ (Q.integrable_comp hK)]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  change ⟪(indicatorConstLp 2 hS hSfin v : V), (R).homogeneous g (f g) x⟫_ℂ =
    ∫ h in S, Q (K (g,h)) ∂μ
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  apply integral_congr_ae
  have hdiag := haarRegularDiagonal_ae α μ (ρ).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le ρ) (f g) (haarRegularShift (𝕜 := ℂ) μ g x)
  have hshift := haarRegularShift_ae (𝕜 := ℂ) μ g x
  have hx := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
    (indicatorConstLp_coeFn (p := 2) (hs := hT) (hμs := hTfin) (c := u))
  refine ae_restrict_of_ae ((hdiag.and (hshift.and hx)).mono fun h hh => ?_)
  change ⟪v,haarRegularDiagonal α μ (ρ).toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ)
    (f g) (haarRegularShift (𝕜 := ℂ) μ g x) h⟫_ℂ = Q (K (g,h))
  rw [hh.1]
  change ⟪v,ρ (α h⁻¹ (f g)) (haarRegularShift (𝕜 := ℂ) μ g x h)⟫_ℂ = Q (K (g,h))
  rw [show haarRegularShift (𝕜 := ℂ) μ g x h = x (g⁻¹*h) from hh.2.1,
    show x (g⁻¹*h) = T.indicator (fun _ => u) (g⁻¹*h) from hh.2.2]
  change ⟪v,ρ (α h⁻¹ (f g)) (T.indicator (fun _ => u) (g⁻¹ * h))⟫_ℂ =
    Q (regularCellKernel α T f (g,h))
  by_cases hm : g⁻¹ * h ∈ T
  · simp [regularCellKernel, Q, regularCellTest_apply, hm]
  · simp [regularCellKernel, Q, regularCellTest_apply, hm]

end Bost.LocallyCompact
