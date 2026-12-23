module

public import Definitions.LocallyCompact.HaarAssociativity

public import Bost.LocallyCompact.HaarConvolution
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open scoped ENNReal
open Filter MeasureTheory MeasureTheory.Measure Topology

namespace Bost.IsometricAction

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

@[simp] theorem toContinuousLinearMap_apply (α : IsometricAction 𝕜 G A) (g : G) (x : A) :
    α.toContinuousLinearMap g x = α g x := rfl

end Bost.IsometricAction

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

variable (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
variable (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem integrable_tripleProduct {f k l : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ) (hl : Integrable l μ) :
    Integrable (tripleProduct α f k l) ((μ.prod μ).prod μ) := by
  let ν := (μ.prod μ).prod μ
  have hg : AEStronglyMeasurable (fun z : (G × G) × G => z.1.1) ν :=
    (measurable_fst.comp measurable_fst).aestronglyMeasurable
  have ht : AEStronglyMeasurable (fun z : (G × G) × G => z.1.2) ν :=
    (measurable_snd.comp measurable_fst).aestronglyMeasurable
  have hf' : AEStronglyMeasurable (fun z : (G × G) × G => f z.1.1) ν :=
    (hf.1.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
      quasiMeasurePreserving_fst
  have hk' : AEStronglyMeasurable (fun z : (G × G) × G => k z.1.2) ν :=
    (hk.1.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
      quasiMeasurePreserving_fst
  have hl' : AEStronglyMeasurable (fun z : (G × G) × G => l z.2) ν :=
    hl.1.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  have hmeas : AEStronglyMeasurable (tripleProduct α f k l) ν :=
    hf'.mul (α.continuous_uncurry.comp_aestronglyMeasurable
      (hg.prodMk (hk'.mul (α.continuous_uncurry.comp_aestronglyMeasurable (ht.prodMk hl')))))
  refine ((hf.norm.mul_prod hk.norm).mul_prod hl.norm).mono' hmeas
    (ae_of_all _ fun z => ?_)
  dsimp only [tripleProduct]
  calc
    ‖ f z.1.1 * α z.1.1 (k z.1.2 * α z.1.2 (l z.2))‖ ≤ ‖f z.1.1‖ * ‖k z.1.2 * α z.1.2 (l z.2)‖ := by
      simpa only [α.norm_apply] using norm_mul_le (f z.1.1) (α z.1.1 (k z.1.2 * α z.1.2 (l z.2)))
    _ ≤ ‖f z.1.1‖ * (‖k z.1.2‖ * ‖l z.2‖) :=
      mul_le_mul_of_nonneg_left (by simpa only [α.norm_apply] using norm_mul_le (k z.1.2) (α z.1.2 (l z.2)))
        (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem integrable_tripleKernel_ae {f k l : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ) (hl : Integrable l μ) :
    ∀ᵐ h ∂μ, Integrable (tripleKernel α f k l h) (μ.prod μ) := by
  let ν := μ.prod μ
  have hs : MeasurePreserving
      (fun z : (G × G) × G => (z.1, z.1.2⁻¹ * (z.1.1⁻¹ * z.2))) (ν.prod μ) (ν.prod μ) := by
    refine (MeasurePreserving.id ν).skew_product
      (g := fun z : G × G => fun h : G => z.2⁻¹ * (z.1⁻¹ * h)) ?_ ?_
    · exact measurable_fst.snd.inv.mul (measurable_fst.fst.inv.mul measurable_snd)
    · exact ae_of_all _ fun z => by
        simpa only [mul_assoc] using map_mul_left_eq_self μ (z.2⁻¹ * z.1⁻¹)
  exact (hs.integrable_comp_of_integrable (integrable_tripleProduct α μ hf hk hl)).prod_left_ae

omit [IsScalarTower ℝ 𝕜 A] in
theorem twistedConvolution_assoc {f k l : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ) (hl : Integrable l μ) :
    twistedConvolution α μ (twistedConvolution α μ f k) l =ᵐ[μ]
      twistedConvolution α μ f (twistedConvolution α μ k l) := by
  have hkl : ∀ᵐ y ∂μ, Integrable (fun t => convolutionKernel α k l (t,y)) μ :=
    (integrable_convolutionKernel α μ hk hl).prod_left_ae
  have hklPair : ∀ᵐ z : G × G ∂μ.prod μ,
      Integrable (fun t => convolutionKernel α k l (t,z.2⁻¹ * z.1)) μ :=
    (measurePreserving_prod_inv_mul_swap μ μ).quasiMeasurePreserving.ae
      (quasiMeasurePreserving_snd.ae hkl)
  filter_upwards [integrable_tripleKernel_ae α μ hf hk hl, ae_ae_of_ae_prod hklPair]
    with h hT hkl'
  let Q : G × G → A := fun z => tripleKernel α f k l h (z.1, z.1⁻¹ * z.2)
  have hQ : Integrable Q (μ.prod μ) :=
    (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable hT
  calc
    twistedConvolution α μ (twistedConvolution α μ f k) l h =
        ∫ u, ∫ g, Q (g,u) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [(integrable_convolutionKernel α μ hf hk).prod_left_ae] with u hu
      change (∫ g, convolutionKernel α f k (g,u) ∂μ) * α u (l (u⁻¹ * h)) =
        ∫ g, Q (g,u) ∂μ
      rw [← integral_mul_const_of_integrable hu]
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      dsimp only [Q, tripleKernel, tripleProduct, convolutionKernel, productKernel]
      have hgu : (g⁻¹ * u)⁻¹ * (g⁻¹ * h) = u⁻¹ * h := by simp [mul_assoc]
      rw [hgu, map_mul, ← α.mul_apply, mul_inv_cancel_left, mul_assoc]
    _ = ∫ g, ∫ u, Q (g,u) ∂μ ∂μ := (integral_integral_swap hQ).symm
    _ = ∫ g, ∫ t, tripleKernel α f k l h (g,t) ∂μ ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      exact integral_mul_left_eq_self (fun u => Q (g,u)) g |>.symm.trans
        (integral_congr_ae (ae_of_all _ fun t => by simp [Q]))
    _ = twistedConvolution α μ f (twistedConvolution α μ k l) h := by
      apply integral_congr_ae
      filter_upwards [hkl'] with g hg
      change (∫ t, f g * α.toContinuousLinearMap g (convolutionKernel α k l (t,g⁻¹ * h)) ∂μ) =
        f g * α.toContinuousLinearMap g (∫ t, convolutionKernel α k l (t,g⁻¹ * h) ∂μ)
      rw [integral_const_mul_of_integrable ((α.toContinuousLinearMap g).integrable_comp hg)]
      exact congrArg (fun a => f g * a) ((α.toContinuousLinearMap g).integral_comp_comm hg)

end Bost.LocallyCompact
