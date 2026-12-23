module

public import Definitions.LocallyCompact.HaarConvolution

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter MeasureTheory MeasureTheory.Measure Topology

namespace Bost.IsometricAction

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

def toContinuousLinearMap (α : IsometricAction 𝕜 G A) (g : G) : A →L[𝕜] A where
  toFun := α g
  map_add' := map_add _
  map_smul' := α.smul_toMonoidHom g
  cont := (AddMonoidHomClass.isometry_of_norm (α g) (α.norm_toMonoidHom g)).continuous

end Bost.IsometricAction

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

variable (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]

variable (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

def tripleProduct (f k l : G → A) (w : (G × G) × G) : A :=
  f w.1.1 * α w.1.1 (k w.1.2 * α w.1.2 (l w.2))

def integrableTripleProduct {f k l : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ) (hl : Integrable l μ) :
    {F : (G × G) × G → A // Integrable F ((μ.prod μ).prod μ)} := by
  refine ⟨tripleProduct α f k l, ?_⟩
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
    hf'.mul (α.continuousUncurried.continuous.comp_aestronglyMeasurable
      (hg.prodMk (hk'.mul (α.continuousUncurried.continuous.comp_aestronglyMeasurable (ht.prodMk hl')))))
  refine ((hf.norm.mul_prod hk.norm).mul_prod hl.norm).mono' hmeas
    (ae_of_all _ fun z => ?_)
  dsimp only [tripleProduct]
  calc
    ‖ f z.1.1 * α z.1.1 (k z.1.2 * α z.1.2 (l z.2))‖ ≤ ‖f z.1.1‖ * ‖k z.1.2 * α z.1.2 (l z.2)‖ := by
      simpa only [α.norm_toMonoidHom] using norm_mul_le (f z.1.1) (α z.1.1 (k z.1.2 * α z.1.2 (l z.2)))
    _ ≤ ‖f z.1.1‖ * (‖k z.1.2‖ * ‖l z.2‖) :=
      mul_le_mul_of_nonneg_left (by simpa only [α.norm_toMonoidHom] using norm_mul_le (k z.1.2) (α z.1.2 (l z.2)))
        (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

def tripleKernel (f k l : G → A) (h : G) (z : G × G) : A :=
  tripleProduct α f k l (z, z.2⁻¹ * (z.1⁻¹ * h))

def integrableTripleKernel {f k l : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ) (hl : Integrable l μ) :
    {K : G → G × G → A // ∀ᵐ h ∂μ, Integrable (K h) (μ.prod μ)} := by
  let F := integrableTripleProduct α μ hf hk hl
  refine ⟨fun h z => F.val (z, z.2⁻¹ * (z.1⁻¹ * h)), ?_⟩
  let ν := μ.prod μ
  have hs : MeasurePreserving
      (fun z : (G × G) × G => (z.1, z.1.2⁻¹ * (z.1.1⁻¹ * z.2))) (ν.prod μ) (ν.prod μ) := by
    refine (MeasurePreserving.id ν).skew_product
      (g := fun z : G × G => fun h : G => z.2⁻¹ * (z.1⁻¹ * h)) ?_ ?_
    · exact measurable_fst.snd.inv.mul (measurable_fst.fst.inv.mul measurable_snd)
    · exact ae_of_all _ fun z => by
        simpa only [mul_assoc] using map_mul_left_eq_self μ (z.2⁻¹ * z.1⁻¹)
  exact (hs.integrable_comp_of_integrable F.property).prod_left_ae

@[instance_reducible] def l1ConvolutionSemigroup : Semigroup (Lp A 1 μ) where
  mul := (l1Convolution α μ).mul
  mul_assoc a b c := by
    have hKernel {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ) :
        Integrable (convolutionKernel α f k) (μ.prod μ) :=
      (integrableConvolutionKernel α μ hf hk).property
    have hAssoc {f k l : G → A} (hf : Integrable f μ) (hk : Integrable k μ) (hl : Integrable l μ) :
        twistedConvolution α μ (twistedConvolution α μ f k) l =ᵐ[μ]
          twistedConvolution α μ f (twistedConvolution α μ k l) := by
      have hkl : ∀ᵐ y ∂μ, Integrable (fun t => convolutionKernel α k l (t,y)) μ :=
        (hKernel hk hl).prod_left_ae
      have hklPair : ∀ᵐ z : G × G ∂μ.prod μ,
          Integrable (fun t => convolutionKernel α k l (t,z.2⁻¹ * z.1)) μ :=
        (measurePreserving_prod_inv_mul_swap μ μ).quasiMeasurePreserving.ae
          (quasiMeasurePreserving_snd.ae hkl)
      let K := integrableTripleKernel α μ hf hk hl
      filter_upwards [K.property, ae_ae_of_ae_prod hklPair]
        with h hT hkl'
      let Q : G × G → A := fun z => K.val h (z.1, z.1⁻¹ * z.2)
      have hQ : Integrable Q (μ.prod μ) :=
        (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable hT
      calc
        twistedConvolution α μ (twistedConvolution α μ f k) l h =
            ∫ u, ∫ g, Q (g,u) ∂μ ∂μ := by
          apply integral_congr_ae
          filter_upwards [(hKernel hf hk).prod_left_ae] with u hu
          change (∫ g, convolutionKernel α f k (g,u) ∂μ) * α u (l (u⁻¹ * h)) =
            ∫ g, Q (g,u) ∂μ
          rw [← integral_mul_const_of_integrable hu]
          apply integral_congr_ae (ae_of_all _ fun g => ?_)
          change f g * α g (k (g⁻¹ * u)) * α u (l (u⁻¹ * h)) =
            f g * α g (k (g⁻¹ * u) * α (g⁻¹ * u) (l ((g⁻¹ * u)⁻¹ * (g⁻¹ * h))))
          have hgu : (g⁻¹ * u)⁻¹ * (g⁻¹ * h) = u⁻¹ * h := by simp [mul_assoc]
          have hm (g₁ g₂ : G) (a : A) : α (g₁ * g₂) a = α g₁ (α g₂ a) :=
            DFunLike.congr_fun (map_mul α.toMonoidHom g₁ g₂) a
          rw [hgu, map_mul, ← hm, mul_inv_cancel_left, mul_assoc]
        _ = ∫ g, ∫ u, Q (g,u) ∂μ ∂μ := (integral_integral_swap hQ).symm
        _ = ∫ g, ∫ t, tripleKernel α f k l h (g,t) ∂μ ∂μ := by
          apply integral_congr_ae (ae_of_all _ fun g => ?_)
          exact integral_mul_left_eq_self (fun u => Q (g,u)) g |>.symm.trans
            (integral_congr_ae (ae_of_all _ fun t => by
              change tripleKernel α f k l h (g,g⁻¹ * (g*t)) = tripleKernel α f k l h (g,t)
              rw [inv_mul_cancel_left]))
        _ = twistedConvolution α μ f (twistedConvolution α μ k l) h := by
          apply integral_congr_ae
          filter_upwards [hkl'] with g hg
          change (∫ t, f g * α.toContinuousLinearMap g (convolutionKernel α k l (t,g⁻¹ * h)) ∂μ) =
            f g * α.toContinuousLinearMap g (∫ t, convolutionKernel α k l (t,g⁻¹ * h) ∂μ)
          rw [integral_const_mul_of_integrable ((α.toContinuousLinearMap g).integrable_comp hg)]
          exact congrArg (fun a => f g * a) ((α.toContinuousLinearMap g).integral_comp_comm hg)
    let conv := l1Convolution α μ
    have hab := conv.coe_mul a b a b Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    have hbc := conv.coe_mul b c b c Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    apply Lp.ext
    exact (conv.coe_mul (conv.mul a b) c _ c hab Filter.EventuallyEq.rfl).trans
      ((hAssoc (L1.integrable_coeFn a) (L1.integrable_coeFn b) (L1.integrable_coeFn c)).trans
        (conv.coe_mul a (conv.mul b c) a _ Filter.EventuallyEq.rfl hbc).symm)

end Bost.LocallyCompact
