module

public import Definitions.LocallyCompact.HaarAssociativity

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

variable {α : IsometricAction 𝕜 G A} {μ : Measure G}

def HaarCrossedProduct (_α : IsometricAction 𝕜 G A) (μ : Measure G) : Type _ := Lp A 1 μ

namespace HaarCrossedProduct

instance : NormedAddCommGroup (HaarCrossedProduct α μ) :=
  inferInstanceAs (NormedAddCommGroup (Lp A 1 μ))

instance : CompleteSpace (HaarCrossedProduct α μ) :=
  inferInstanceAs (CompleteSpace (Lp A 1 μ))

instance : NormedSpace 𝕜 (HaarCrossedProduct α μ) :=
  inferInstanceAs (NormedSpace 𝕜 (Lp A 1 μ))

instance : CoeFun (HaarCrossedProduct α μ) (fun _ => G → A) :=
  ⟨fun a => (show Lp A 1 μ from a)⟩

def ofIntegrable (f : G → A) (hf : Integrable f μ) : HaarCrossedProduct α μ :=
  (memLp_one_iff_integrable.mpr hf).toLp f

variable [α.StronglyContinuous] [IsMulLeftInvariant μ] [SFinite μ]

instance : Mul (HaarCrossedProduct α μ) where
  mul a b := ofIntegrable (twistedConvolution α μ a b)
    (by exact (integrableConvolutionKernel α μ (L1.integrable_coeFn (show Lp A 1 μ from a))
      (L1.integrable_coeFn (show Lp A 1 μ from b))).property.integral_prod_right)

instance : NonUnitalNormedRing (HaarCrossedProduct α μ) :=
  { (inferInstance : NormedAddCommGroup (HaarCrossedProduct α μ)),
    (inferInstance : Mul (HaarCrossedProduct α μ)) with
    mul_assoc := (l1ConvolutionSemigroup α μ).mul_assoc
    left_distrib := fun a b c => by
      let conv := l1Convolution α μ
      have hK (d : HaarCrossedProduct α μ) :
          Integrable (convolutionKernel α a d) (μ.prod μ) :=
        (integrableConvolutionKernel α μ (L1.integrable_coeFn a) (L1.integrable_coeFn d)).property
      have hAdd : twistedConvolution α μ a ((b : G → A) + c) =ᵐ[μ]
          twistedConvolution α μ a b + twistedConvolution α μ a c := by
        filter_upwards [(hK b).prod_left_ae, (hK c).prod_left_ae] with h hb hc
        simp only [twistedConvolution, convolutionKernel, productKernel, Pi.add_apply, map_add, mul_add]
        exact integral_add hb hc
      have hab := conv.coe_mul a b a b Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
      have hac := conv.coe_mul a c a c Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
      apply Lp.ext
      exact (conv.coe_mul a (b + c) a _ Filter.EventuallyEq.rfl (Lp.coeFn_add b c)).trans
        (hAdd.trans ((Lp.coeFn_add (a * b) (a * c)).trans (hab.add hac)).symm)
    right_distrib := fun a b c => by
      let conv := l1Convolution α μ
      have hK (d : HaarCrossedProduct α μ) :
          Integrable (convolutionKernel α d c) (μ.prod μ) :=
        (integrableConvolutionKernel α μ (L1.integrable_coeFn d) (L1.integrable_coeFn c)).property
      have hAdd : twistedConvolution α μ ((a : G → A) + b) c =ᵐ[μ]
          twistedConvolution α μ a c + twistedConvolution α μ b c := by
        filter_upwards [(hK a).prod_left_ae, (hK b).prod_left_ae] with h ha hb
        simp only [twistedConvolution, convolutionKernel, productKernel, Pi.add_apply, add_mul]
        exact integral_add ha hb
      have hac := conv.coe_mul a c a c Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
      have hbc := conv.coe_mul b c b c Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
      apply Lp.ext
      exact (conv.coe_mul (a + b) c _ c (Lp.coeFn_add a b) Filter.EventuallyEq.rfl).trans
        (hAdd.trans ((Lp.coeFn_add (a * c) (b * c)).trans (hac.add hbc)).symm)
    zero_mul := fun b => by
      let conv := l1Convolution α μ
      have hZero : twistedConvolution α μ 0 b =ᵐ[μ] (0 : G → A) :=
        ae_of_all _ fun g => by simp [twistedConvolution, convolutionKernel, productKernel]
      apply Lp.ext
      exact (conv.coe_mul 0 b 0 b (Lp.coeFn_zero A 1 μ) Filter.EventuallyEq.rfl).trans
        (hZero.trans (Lp.coeFn_zero A 1 μ).symm)
    mul_zero := fun a => by
      let conv := l1Convolution α μ
      have hZero : twistedConvolution α μ a 0 =ᵐ[μ] (0 : G → A) :=
        ae_of_all _ fun g => by simp [twistedConvolution, convolutionKernel, productKernel]
      apply Lp.ext
      exact (conv.coe_mul a 0 a 0 Filter.EventuallyEq.rfl (Lp.coeFn_zero A 1 μ)).trans
        (hZero.trans (Lp.coeFn_zero A 1 μ).symm)
    norm_mul_le := (l1Convolution α μ).norm_mul_le }

instance [IsScalarTower 𝕜 A A] : IsScalarTower 𝕜 (HaarCrossedProduct α μ) (HaarCrossedProduct α μ) where
  smul_assoc c a b := by
    let conv := l1Convolution α μ
    have hab := conv.coe_mul a b a b Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    have hK : Integrable (convolutionKernel α a b) (μ.prod μ) :=
      (integrableConvolutionKernel α μ (L1.integrable_coeFn a) (L1.integrable_coeFn b)).property
    apply Lp.ext
    calc
      ((c • a) * b : HaarCrossedProduct α μ) =ᵐ[μ]
          twistedConvolution α μ (c • (a : G → A)) b :=
        conv.coe_mul (c • a) b _ b (Lp.coeFn_smul c a) Filter.EventuallyEq.rfl
      _ =ᵐ[μ] c • twistedConvolution α μ a b := by
        filter_upwards [hK.prod_left_ae] with g hg
        simp only [twistedConvolution, convolutionKernel, productKernel, Pi.smul_apply, smul_mul_assoc]
        exact integral_smul c _
      _ =ᵐ[μ] (c • (a * b) : HaarCrossedProduct α μ) :=
        ((Lp.coeFn_smul c (a * b)).trans (hab.const_smul c)).symm

instance [SMulCommClass 𝕜 A A] : SMulCommClass 𝕜 (HaarCrossedProduct α μ) (HaarCrossedProduct α μ) where
  smul_comm c a b := by
    let conv := l1Convolution α μ
    have hab := conv.coe_mul a b a b Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    have hK : Integrable (convolutionKernel α a b) (μ.prod μ) :=
      (integrableConvolutionKernel α μ (L1.integrable_coeFn a) (L1.integrable_coeFn b)).property
    have h : (a * (c • b) : HaarCrossedProduct α μ) =ᵐ[μ] c • twistedConvolution α μ a b := calc
      (a * (c • b) : HaarCrossedProduct α μ) =ᵐ[μ] twistedConvolution α μ a (c • (b : G → A)) :=
        conv.coe_mul a (c • b) a _ Filter.EventuallyEq.rfl (Lp.coeFn_smul c b)
      _ =ᵐ[μ] c • twistedConvolution α μ a b := by
        filter_upwards [hK.prod_left_ae] with g hg
        simp only [twistedConvolution, convolutionKernel, productKernel, Pi.smul_apply, α.smul_toMonoidHom,
          mul_smul_comm]
        exact integral_smul c _
    exact Lp.ext (((Lp.coeFn_smul c (a * b)).trans (hab.const_smul c)).trans h.symm)

end HaarCrossedProduct

end Bost.LocallyCompact
