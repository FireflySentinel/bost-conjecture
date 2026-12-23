module

public import Bost.LocallyCompact.KasparovCycle
public import Bost.LocallyCompact.HaarCrossedProduct
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap
open scoped Topology ENNReal

namespace Bost.Analytic.CovariantRepresentation

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    [CompleteSpace V] {α : IsometricAction 𝕜 G A} (P : CovariantRepresentation α V)
    [P.StronglyContinuous]

private def representationCLM : A →L[𝕜] (V →L[𝕜] V) :=
  ({ toFun := P.representation
     map_add' := map_add P.representation
     map_smul' := map_smul P.representation } : A →ₗ[𝕜] (V →L[𝕜] V)).mkContinuous 1
    (fun a => (P.representation_bound a).trans_eq (one_mul _).symm)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
theorem continuous_homogeneous_apply (x : V) : Continuous fun z : G × A => P.homogeneous z.1 z.2 x :=
  (P.representationCLM.continuous.comp continuous_snd).clm_apply
    ((StronglyContinuous.continuous_orbit (P := P) x).comp continuous_fst)

variable (μ : Measure G)

omit [IsTopologicalGroup G] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
theorem integrable_homogeneous_apply {f : G → A} (hf : Integrable f μ) (x : V) :
    Integrable (fun g => P.homogeneous g (f g) x) μ := by
  have hcont : Continuous fun z : (V →L[𝕜] V) × V => z.1 z.2 := continuous_fst.clm_apply continuous_snd
  have hs := hcont.comp_aestronglyMeasurable
    ((P.representationCLM.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).prodMk
      ((StronglyContinuous.continuous_orbit (P := P) x).aestronglyMeasurable (μ := μ)))
  exact (hf.norm.mul_const (‖x‖)).mono' hs (ae_of_all _ fun g =>
    ((P.homogeneous g (f g)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (P.homogeneous_bound g (f g)) (norm_nonneg _)))

omit [IsTopologicalGroup G] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
theorem norm_integral_homogeneous_apply_le {f : G → A} (hf : Integrable f μ) (x : V) :
    ‖∫ g, P.homogeneous g (f g) x ∂μ‖ ≤ (∫ g, ‖f g‖ ∂μ) * ‖x‖ := by
  calc
    _ ≤ ∫ g, ‖P.homogeneous g (f g) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g, ‖f g‖ * ‖x‖ ∂μ := integral_mono (P.integrable_homogeneous_apply μ hf x).norm
      (hf.norm.mul_const (‖x‖)) (fun g => ((P.homogeneous g (f g)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (P.homogeneous_bound g (f g)) (norm_nonneg _)))
    _ = _ := integral_mul_const _ _

def integratedFunction (f : G → A) (hf : Integrable f μ) : V →L[𝕜] V :=
  ({ toFun x := ∫ g, P.homogeneous g (f g) x ∂μ
     map_add' x y := by
       simp only [map_add]
       exact integral_add (P.integrable_homogeneous_apply μ hf x) (P.integrable_homogeneous_apply μ hf y)
     map_smul' c x := by
       simp only [map_smul, RingHom.id_apply]
       exact integral_smul c _ } : V →ₗ[𝕜] V).mkContinuous
    (∫ g, ‖f g‖ ∂μ) (P.norm_integral_homogeneous_apply_le μ hf)

omit [IsTopologicalGroup G] [CompleteSpace V] in
@[simp] theorem integratedFunction_apply (f : G → A) (hf : Integrable f μ) (x : V) :
    P.integratedFunction μ f hf x = ∫ g, P.homogeneous g (f g) x ∂μ := rfl

omit [IsTopologicalGroup G] [CompleteSpace V] in
theorem norm_integratedFunction_le (f : G → A) (hf : Integrable f μ) :
    ‖P.integratedFunction μ f hf‖ ≤ ∫ g, ‖f g‖ ∂μ :=
  opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _) (P.norm_integral_homogeneous_apply_le μ hf)

omit [IsTopologicalGroup G] [CompleteSpace V] in
theorem integratedFunction_congr {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ)
    (h : f =ᵐ[μ] k) : P.integratedFunction μ f hf = P.integratedFunction μ k hk := by
  apply ContinuousLinearMap.ext
  intro x
  exact integral_congr_ae (h.mono fun g hg => congrArg (fun a => P.homogeneous g a x) hg)

omit [IsTopologicalGroup G] [CompleteSpace V] in
theorem integratedL1_add_apply (f k : Lp A 1 μ) (x : V) :
    P.integratedFunction μ (↑↑(f + k : Lp A 1 μ)) (L1.integrable_coeFn (f + k)) x =
      P.integratedFunction μ f (L1.integrable_coeFn f) x + P.integratedFunction μ k (L1.integrable_coeFn k) x := by
  simp only [integratedFunction_apply]
  rw [← integral_add (P.integrable_homogeneous_apply μ (L1.integrable_coeFn f) x)
    (P.integrable_homogeneous_apply μ (L1.integrable_coeFn k) x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f k] with g hg
  rw [hg]
  simp only [homogeneous, Pi.add_apply, map_add, add_mul, _root_.add_apply]

omit [IsTopologicalGroup G] [CompleteSpace V] in
theorem integratedL1_smul_apply (r : 𝕜) (f : Lp A 1 μ) (x : V) :
    P.integratedFunction μ (↑↑(r • f : Lp A 1 μ)) (L1.integrable_coeFn (r • f)) x =
      r • P.integratedFunction μ f (L1.integrable_coeFn f) x := by
  simp only [integratedFunction_apply]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul r f] with g hg
  rw [hg]
  simp only [homogeneous, Pi.smul_apply, map_smul, smul_mul_assoc, _root_.smul_apply]

def integratedHaar : Lp A 1 μ →L[𝕜] (V →L[𝕜] V) :=
  ({ toFun f := P.integratedFunction μ f (L1.integrable_coeFn f)
     map_add' f k := ContinuousLinearMap.ext (P.integratedL1_add_apply μ f k)
     map_smul' r f := ContinuousLinearMap.ext (P.integratedL1_smul_apply μ r f) } :
    Lp A 1 μ →ₗ[𝕜] (V →L[𝕜] V)).mkContinuous 1 fun f => by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact P.norm_integratedFunction_le μ f (L1.integrable_coeFn f)

omit [IsTopologicalGroup G] [CompleteSpace V] in
@[simp] theorem integratedHaar_apply (f : Lp A 1 μ) (x : V) :
    P.integratedHaar μ f x = ∫ g, P.homogeneous g (f g) x ∂μ := rfl

section Multiplicativity

variable [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A]
  [α.StronglyContinuous] [IsMulLeftInvariant μ] [SFinite μ]

private def integratedProductKernel (f k : G → A) (x : V) (z : G × G) : V :=
  P.homogeneous z.1 (f z.1) (P.homogeneous z.2 (k z.2) x)

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [α.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
private theorem integrable_integratedProductKernel {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ)
    (x : V) : Integrable (P.integratedProductKernel f k x) (μ.prod μ) := by
  have hf' := hf.aestronglyMeasurable.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_fst
  have hk' := (P.integrable_homogeneous_apply μ hk x).aestronglyMeasurable.comp_quasiMeasurePreserving
    (μ := μ.prod μ) quasiMeasurePreserving_snd
  have hfst : AEStronglyMeasurable (fun z : G × G => z.1) (μ.prod μ) := measurable_fst.aestronglyMeasurable
  have hcont : Continuous fun z : G × A × V => P.homogeneous z.1 z.2.1 z.2.2 :=
    (P.representationCLM.continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
      (P.continuous_group.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  refine ((hf.norm.mul_prod hk.norm).mul_const (‖x‖)).mono'
    (hcont.comp_aestronglyMeasurable (hfst.prodMk (hf'.prodMk hk'))) (ae_of_all _ fun z => ?_)
  calc
    ‖P.integratedProductKernel f k x z‖ ≤
        ‖f z.1‖ * ‖P.homogeneous z.2 (k z.2) x‖ :=
      ((P.homogeneous z.1 (f z.1)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (P.homogeneous_bound z.1 _) (norm_nonneg _))
    _ ≤ ‖f z.1‖ * (‖k z.2‖ * ‖x‖) := mul_le_mul_of_nonneg_left
      (((P.homogeneous z.2 (k z.2)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (P.homogeneous_bound z.2 _) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by rw [mul_assoc]

private def integratedConvolutionKernel (f k : G → A) (x : V) (z : G × G) : V :=
  P.integratedProductKernel f k x (z.1, z.1⁻¹ * z.2)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] [P.StronglyContinuous] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [α.StronglyContinuous] in
private theorem integratedConvolutionKernel_apply (f k : G → A) (x : V) (g h : G) :
    P.integratedConvolutionKernel f k x (g,h) =
      P.homogeneous h (LocallyCompact.convolutionKernel α f k (g,h)) x := by
  change P.homogeneous g (f g) (P.homogeneous (g⁻¹ * h) (k (g⁻¹ * h)) x) = _
  rw [← mul_apply_eq_comp, P.homogeneous_mul, mul_inv_cancel_left]
  rfl

private def homogeneousAt (g : G) (x : V) : A →L[𝕜] V :=
  (ContinuousLinearMap.apply 𝕜 V (P.group g x)).comp P.representationCLM

omit [IsScalarTower ℝ 𝕜 A] in
theorem integratedFunction_mul {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ) :
    P.integratedFunction μ (LocallyCompact.twistedConvolution α μ f k)
      (LocallyCompact.integrable_twistedConvolution α μ hf hk) =
      P.integratedFunction μ f hf * P.integratedFunction μ k hk := by
  apply ContinuousLinearMap.ext
  intro x
  have hprod := P.integrable_integratedProductKernel μ hf hk x
  have hconv : Integrable (P.integratedConvolutionKernel f k x) (μ.prod μ) :=
    (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable hprod
  have hF := LocallyCompact.integrable_convolutionKernel α μ hf hk
  change (∫ h, P.homogeneous h (LocallyCompact.twistedConvolution α μ f k h) x ∂μ) =
    ∫ g, P.homogeneous g (f g) (∫ h, P.homogeneous h (k h) x ∂μ) ∂μ
  calc
    _ = ∫ h, ∫ g, P.integratedConvolutionKernel f k x (g,h) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF.prod_left_ae] with h hh
      simp only [P.integratedConvolutionKernel_apply]
      exact ((P.homogeneousAt h x).integral_comp_comm hh).symm
    _ = ∫ z, P.integratedConvolutionKernel f k x z ∂μ.prod μ := (integral_prod_symm _ hconv).symm
    _ = ∫ z, P.integratedProductKernel f k x z ∂μ.prod μ :=
      (measurePreserving_prod_inv_mul μ μ).integral_comp
        (MeasurableEquiv.shearMulRight G).symm.measurableEmbedding (P.integratedProductKernel f k x)
    _ = ∫ g, ∫ h, P.integratedProductKernel f k x (g,h) ∂μ ∂μ := integral_prod _ hprod
    _ = _ := integral_congr_ae (ae_of_all _ fun g =>
      (P.homogeneous g (f g)).integral_comp_comm (P.integrable_homogeneous_apply μ hk x))

variable [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

def integratedHaarAlgHom : LocallyCompact.HaarCrossedProduct α μ →ₙₐ[𝕜] (V →L[𝕜] V) where
  toFun f := P.integratedHaar μ (show Lp A 1 μ from f)
  map_zero' := map_zero (P.integratedHaar μ)
  map_add' f k := map_add (P.integratedHaar μ) (show Lp A 1 μ from f) (show Lp A 1 μ from k)
  map_smul' r f := map_smul (P.integratedHaar μ) r (show Lp A 1 μ from f)
  map_mul' f k := by
    have hf := f.integrable
    have hk := k.integrable
    change P.integratedFunction μ (f * k : LocallyCompact.HaarCrossedProduct α μ) (f * k).integrable =
      P.integratedFunction μ f hf * P.integratedFunction μ k hk
    exact (P.integratedFunction_congr μ _ _ (LocallyCompact.HaarCrossedProduct.coe_mul f k)).trans
      (P.integratedFunction_mul μ hf hk)

omit [IsScalarTower ℝ 𝕜 A] in
theorem integratedHaarAlgHom_norm_le (f : LocallyCompact.HaarCrossedProduct α μ) :
    ‖P.integratedHaarAlgHom μ f‖ ≤ ‖f‖ := by
  rw [LocallyCompact.HaarCrossedProduct.norm_eq]
  exact P.norm_integratedFunction_le μ f f.integrable

end Multiplicativity
end Bost.Analytic.CovariantRepresentation
