module

public import Bost.Criterion.Haar.Assembly
public import Bost.Criterion.Haar.Lift
public import Bost.Criterion.Naturality
public import Bost.TopSide.CutoffK
public import Bost.Criterion.Haar.StageK
public import Bost.Analytic.NonUnitalComparison

@[expose] public noncomputable section

namespace Bost.LocallyCompact

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [IsHaarMeasure μ]
  {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hrtop : r ≠ ∞)

local notation "t" => r.toReal

include hr₀ hrtop in
theorem positiveHaarScale : 0 < t := ENNReal.toReal_pos hr₀ hrtop

def haarRescaleValue (a : HaarCrossedProduct α μ) : HaarCrossedProduct α (r • μ) :=
  HaarCrossedProduct.ofIntegrable (α := α) (fun g => t⁻¹ • a g)
    ((a.integrable.smul_measure hrtop).smul (t⁻¹))

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [α.StronglyContinuous] [μ.IsHaarMeasure] in
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarRescaleValue_ae (a : HaarCrossedProduct α μ) :
    haarRescaleValue α μ hrtop a =ᵐ[r • μ] (fun g => t⁻¹ • a g) :=
  HaarCrossedProduct.coe_ofIntegrable _ _

omit [T2Space G] [IsScalarTower ℝ 𝕜 A] in
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
include hr₀ in
theorem haarRescaleValue_norm (a : HaarCrossedProduct α μ) : ‖haarRescaleValue α μ hrtop a‖=‖a‖ := by
  rw [HaarCrossedProduct.norm_eq,HaarCrossedProduct.norm_eq]
  calc
    _ = ∫ g, ‖t⁻¹ • a g‖ ∂(r • μ) := integral_congr_ae ((haarRescaleValue_ae α μ hrtop a).fun_comp norm)
    _ = _ := by
      rw [integral_smul_measure]
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
      rw [integral_const_mul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (positiveHaarScale hr₀ hrtop).ne',one_mul]

def haarRescaleAlg : HaarCrossedProduct α μ →ₙₐ[𝕜] HaarCrossedProduct α (r • μ) where
  toFun := haarRescaleValue α μ hrtop
  map_zero' := by
    apply HaarCrossedProduct.ext
    filter_upwards [haarRescaleValue_ae α μ hrtop 0,HaarCrossedProduct.coe_zero (α := α) (μ := r • μ),
      Measure.ae_smul_measure (HaarCrossedProduct.coe_zero (α := α) (μ := μ)) r] with g h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    exact smul_zero _
  map_add' a b := by
    apply HaarCrossedProduct.ext
    filter_upwards [haarRescaleValue_ae α μ hrtop (a+b),haarRescaleValue_ae α μ hrtop a,
      haarRescaleValue_ae α μ hrtop b,HaarCrossedProduct.coe_add (haarRescaleValue α μ hrtop a) (haarRescaleValue α μ hrtop b),
      Measure.ae_smul_measure (HaarCrossedProduct.coe_add a b) r] with g h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄]
    change t⁻¹ • ((a+b : HaarCrossedProduct α μ) g) =
      haarRescaleValue α μ hrtop a g+haarRescaleValue α μ hrtop b g
    rw [show (a+b : HaarCrossedProduct α μ) g=a g+b g from h₅,h₂,h₃,smul_add]
  map_smul' c a := by
    apply HaarCrossedProduct.ext
    change (haarRescaleValue α μ hrtop (c • a) : G → A) =ᵐ[r • μ]
      ((c • haarRescaleValue α μ hrtop a : HaarCrossedProduct α (r • μ)) : G → A)
    filter_upwards [haarRescaleValue_ae α μ hrtop (c • a),haarRescaleValue_ae α μ hrtop a,
      HaarCrossedProduct.coe_smul c (haarRescaleValue α μ hrtop a),
      Measure.ae_smul_measure (HaarCrossedProduct.coe_smul c a) r] with g h₁ h₂ h₃ h₄
    rw [h₁,h₃]
    change t⁻¹ • ((c • a : HaarCrossedProduct α μ) g)=c • haarRescaleValue α μ hrtop a g
    rw [show (c • a : HaarCrossedProduct α μ) g=c • a g from h₄,h₂,smul_comm]
  map_mul' a b := by
    apply HaarCrossedProduct.ext
    have h₁ := HaarCrossedProduct.coe_mul (haarRescaleValue α μ hrtop a) (haarRescaleValue α μ hrtop b)
    have h₂ := twistedConvolution_congr α (r • μ)
      (haarRescaleValue_ae α μ hrtop a) (haarRescaleValue_ae α μ hrtop b)
    filter_upwards [haarRescaleValue_ae α μ hrtop (a*b),
      Measure.ae_smul_measure (HaarCrossedProduct.coe_mul a b) r,h₁,h₂] with g e₀ e₁ e₂ e₃
    rw [e₀,e₂,e₃]
    rw [e₁]
    have hkernel : ∀ k, convolutionKernel α (fun h => t⁻¹ • a h) (fun h => t⁻¹ • b h) (k,g) =
        (t⁻¹*t⁻¹) • convolutionKernel α a b (k,g) := by
      intro k
      change (t⁻¹ • a k) * α k (t⁻¹ • b (k⁻¹*g)) = _
      have hα : α k (t⁻¹ • b (k⁻¹*g))=t⁻¹ • α k (b (k⁻¹*g)) := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜),α.map_smul,← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      rw [hα,smul_mul_smul_comm]
      rfl
    unfold twistedConvolution
    simp only [hkernel,integral_smul_measure,integral_smul,smul_smul]
    have ht : t⁻¹*t=1 := inv_mul_cancel₀ (positiveHaarScale hr₀ hrtop).ne'
    rw [mul_assoc,ht,mul_one]

omit [T2Space G] in
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarRescaleAlg_continuous : Continuous (haarRescaleAlg α μ hr₀ hrtop) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun a =>
    (haarRescaleValue_norm α μ hr₀ hrtop a).le.trans_eq (one_mul _).symm)

def haarRescaleInvValue (b : HaarCrossedProduct α (r • μ)) : HaarCrossedProduct α μ :=
  HaarCrossedProduct.ofIntegrable (α := α) (fun g => t • b g)
    (((integrable_smul_measure hr₀ hrtop).mp b.integrable).smul t)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [α.StronglyContinuous] [μ.IsHaarMeasure] in
theorem haarRescaleInvValue_ae (b : HaarCrossedProduct α (r • μ)) :
    haarRescaleInvValue α μ hr₀ hrtop b =ᵐ[μ] (fun g => t • b g) :=
  HaarCrossedProduct.coe_ofIntegrable _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [α.StronglyContinuous] [μ.IsHaarMeasure] in
theorem haarRescale_left_inverse (a : HaarCrossedProduct α μ) :
    haarRescaleInvValue α μ hr₀ hrtop (haarRescaleValue α μ hrtop a)=a := by
  apply HaarCrossedProduct.ext
  filter_upwards [haarRescaleInvValue_ae α μ hr₀ hrtop (haarRescaleValue α μ hrtop a),
    (Measure.ae_ennreal_smul_measure_iff hr₀).mp (haarRescaleValue_ae α μ hrtop a)] with g h₁ h₂
  rw [h₁,h₂,smul_smul,mul_inv_cancel₀ (positiveHaarScale hr₀ hrtop).ne',one_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [α.StronglyContinuous] [μ.IsHaarMeasure] in
theorem haarRescale_right_inverse (b : HaarCrossedProduct α (r • μ)) :
    haarRescaleValue α μ hrtop (haarRescaleInvValue α μ hr₀ hrtop b)=b := by
  apply HaarCrossedProduct.ext
  filter_upwards [haarRescaleValue_ae α μ hrtop (haarRescaleInvValue α μ hr₀ hrtop b),
      Measure.ae_smul_measure (haarRescaleInvValue_ae α μ hr₀ hrtop b) r] with g h₁ h₂
  rw [h₁,h₂,smul_smul,inv_mul_cancel₀ (positiveHaarScale hr₀ hrtop).ne',one_smul]


omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarRescaleAlg_bijective : Function.Bijective (haarRescaleAlg α μ hr₀ hrtop) :=
  ⟨Function.LeftInverse.injective (haarRescale_left_inverse α μ hr₀ hrtop),
    Function.RightInverse.surjective (haarRescale_right_inverse α μ hr₀ hrtop)⟩

def haarRescaleInvAlg : HaarCrossedProduct α (r • μ) →ₙₐ[𝕜] HaarCrossedProduct α μ where
  toFun := haarRescaleInvValue α μ hr₀ hrtop
  map_zero' := by
    apply (haarRescaleAlg_bijective α μ hr₀ hrtop).1
    rw [map_zero]
    exact haarRescale_right_inverse α μ hr₀ hrtop 0
  map_add' a b := by
    apply (haarRescaleAlg_bijective α μ hr₀ hrtop).1
    rw [map_add]
    change haarRescaleValue α μ hrtop (haarRescaleInvValue α μ hr₀ hrtop (a+b))=
      haarRescaleValue α μ hrtop (haarRescaleInvValue α μ hr₀ hrtop a)+
        haarRescaleValue α μ hrtop (haarRescaleInvValue α μ hr₀ hrtop b)
    rw [haarRescale_right_inverse,haarRescale_right_inverse,haarRescale_right_inverse]
  map_mul' a b := by
    apply (haarRescaleAlg_bijective α μ hr₀ hrtop).1
    rw [map_mul]
    change haarRescaleValue α μ hrtop (haarRescaleInvValue α μ hr₀ hrtop (a*b))=
      haarRescaleValue α μ hrtop (haarRescaleInvValue α μ hr₀ hrtop a)*
        haarRescaleValue α μ hrtop (haarRescaleInvValue α μ hr₀ hrtop b)
    rw [haarRescale_right_inverse,haarRescale_right_inverse,haarRescale_right_inverse]
  map_smul' a b := by
    apply (haarRescaleAlg_bijective α μ hr₀ hrtop).1
    rw [map_smul]
    change haarRescaleValue α μ hrtop (haarRescaleInvValue α μ hr₀ hrtop (a • b))=
      a • haarRescaleValue α μ hrtop (haarRescaleInvValue α μ hr₀ hrtop b)
    rw [haarRescale_right_inverse,haarRescale_right_inverse]

omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarRescaleInvAlg_continuous : Continuous (haarRescaleInvAlg α μ hr₀ hrtop) := by
  refine AddMonoidHomClass.continuous_of_bound (haarRescaleInvAlg α μ hr₀ hrtop) 1 (fun b => ?_)
  have h := haarRescaleValue_norm α μ hr₀ hrtop (haarRescaleInvValue α μ hr₀ hrtop b)
  rw [haarRescale_right_inverse] at h
  change ‖haarRescaleInvValue α μ hr₀ hrtop b‖ ≤ 1 * ‖b‖
  rw [one_mul,h]


end Bost.LocallyCompact

namespace Bost.Criterion.Haar

open CategoryTheory MeasureTheory MeasureTheory.Measure Analytic KK Statement LocallyCompact
open scoped ENNReal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G] (μ : Measure G) [IsHaarMeasure μ]
  {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hrtop : r ≠ ∞)

variable (A : Obj.{u} 𝕜 G)

def haarRescaleBanachIso : algebra μ A ≅ algebra (r • μ) A where
  hom := ⟨haarRescaleAlg A.alg.action μ hr₀ hrtop,haarRescaleAlg_continuous A.alg.action μ hr₀ hrtop⟩
  inv := ⟨haarRescaleInvAlg A.alg.action μ hr₀ hrtop,haarRescaleInvAlg_continuous A.alg.action μ hr₀ hrtop⟩
  hom_inv_id := by
    apply BanachAlgebraObject.Hom.ext
    apply NonUnitalAlgHom.ext
    exact haarRescale_left_inverse A.alg.action μ hr₀ hrtop
  inv_hom_id := by
    apply BanachAlgebraObject.Hom.ext
    apply NonUnitalAlgHom.ext
    exact haarRescale_right_inverse A.alg.action μ hr₀ hrtop

omit [T2Space G] in
omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem haarRescaleBanach_natural {A B : Obj.{u} 𝕜 G} (f : EquivHom A B) :
    algebraMap μ f ≫ (haarRescaleBanachIso μ hr₀ hrtop B).hom =
      (haarRescaleBanachIso μ hr₀ hrtop A).hom ≫ algebraMap (r • μ) f := by
  apply BanachAlgebraObject.Hom.ext
  apply NonUnitalAlgHom.ext
  intro a
  change HaarCrossedProduct A.alg.action μ at a
  let hA := haarRescaleValue A.alg.action μ hrtop
  let hB := haarRescaleValue B.alg.action μ hrtop
  change hB (crossed μ f a)=crossed (r • μ) f (hA a)
  apply HaarCrossedProduct.ext
  have h₁ := HaarCrossedProduct.coe_mapCoefficients (μ := μ) f.toHom.toNonUnitalAlgHom
    (continuous f) f.equivariant a
  have h₂ := HaarCrossedProduct.coe_mapCoefficients (μ := r • μ) f.toHom.toNonUnitalAlgHom
    (continuous f) f.equivariant (hA a)
  filter_upwards [haarRescaleValue_ae B.alg.action μ hrtop (crossed μ f a),
    haarRescaleValue_ae A.alg.action μ hrtop a,Measure.ae_smul_measure h₁ r,h₂] with g h₃ h₄ h₅ h₆
  rw [h₃,show (crossed μ f a : GAlgebra.Crossed μ B.alg) g = f.toHom.toNonUnitalAlgHom (a g) from h₅,
    show (crossed (r • μ) f (hA a) : GAlgebra.Crossed (r • μ) B.alg) g =
      f.toHom.toNonUnitalAlgHom ((hA a : HaarCrossedProduct A.alg.action (r • μ)) g) from h₆,h₄]
  simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜),map_smul]

section

set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK Bost.Analytic.BanachAlgebraObject.kFunctor

def haarRescaleKIso (j : ℤ) : (lift μ j).obj A ≅ (lift (r • μ) j).obj A :=
  (BanachAlgebraObject.kFunctor j).mapIso (haarRescaleBanachIso μ hr₀ hrtop A)

theorem haarRescaleK_natural (j : ℤ) {A B : Obj.{u} 𝕜 G} (x : A ⟶ B) :
    (lift μ j).map x ≫ (haarRescaleKIso μ hr₀ hrtop B j).hom =
      (haarRescaleKIso μ hr₀ hrtop A j).hom ≫ (lift (r • μ) j).map x := by
  apply Criterion.naturality
  intro X Y f
  exact (congrArg (· ≫ (BanachAlgebraObject.kFunctor j).map (haarRescaleBanachIso μ hr₀ hrtop Y).hom)
    (liftHom_ofHom μ j f)).trans
    ((((BanachAlgebraObject.kFunctor j).map_comp _ _).symm.trans
      ((congrArg (BanachAlgebraObject.kFunctor j).map (haarRescaleBanach_natural μ hr₀ hrtop f)).trans
        ((BanachAlgebraObject.kFunctor j).map_comp _ _))).trans
      (congrArg ((BanachAlgebraObject.kFunctor j).map (haarRescaleBanachIso μ hr₀ hrtop X).hom ≫ ·)
        (liftHom_ofHom (r • μ) j f).symm))

end

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]

def rescaledCutoff (c : TopSide.Cutoff μ Y) : TopSide.Cutoff (r • μ) Y where
  function := r.toReal⁻¹ • c.function
  compactSupport := c.compactSupport.smul_left
  nonneg y := mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (c.nonneg y)
  normalize y := by
    change (∫ g : G, r.toReal⁻¹*c.function (g⁻¹ • y) ∂(r • μ))=1
    rw [integral_smul_measure,integral_const_mul,c.normalize y,mul_one,smul_eq_mul,
      mul_inv_cancel₀ (ENNReal.toReal_pos hr₀ hrtop).ne']

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [SecondCountableTopology G] [BorelSpace G] [T2Space G] [μ.IsHaarMeasure] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul G Y] in
theorem rescaledCutoff_coefficient (c : TopSide.Cutoff μ Y) (s : ℝ) (g : G) :
    (rescaledCutoff μ hr₀ hrtop c).coefficient 𝕜 s g =
      r.toReal⁻¹ • c.coefficient 𝕜 s g := by
  ext y
  rw [TopSide.Cutoff.coefficient_apply]
  change _ = r.toReal⁻¹ • (c.coefficient 𝕜 s g) y
  rw [TopSide.Cutoff.coefficient_apply]
  change Algebra.algebraMap ℝ 𝕜 (TopSide.modularPower s g *
      Real.sqrt ((r.toReal⁻¹*c.function y)*(r.toReal⁻¹*c.function (g⁻¹ • y))))=
    r.toReal⁻¹ • Algebra.algebraMap ℝ 𝕜 (TopSide.modularPower s g *
      Real.sqrt (c.function y*c.function (g⁻¹ • y)))
  have h : (r.toReal⁻¹*c.function y)*(r.toReal⁻¹*c.function (g⁻¹ • y)) =
      r.toReal⁻¹^2*(c.function y*c.function (g⁻¹ • y)) := by ring
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜),← RCLike.algebraMap_eq_ofReal,smul_eq_mul,← map_mul (Algebra.algebraMap ℝ 𝕜)]
  apply congrArg (Algebra.algebraMap ℝ 𝕜)
  ring

variable [IsHaarMeasure (r • μ)]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem haarRescaleCutoff_projection (c : TopSide.Cutoff μ Y) (s : ℝ) :
    haarRescaleValue (zeroAtInftyAction (𝕜 := 𝕜) (A := 𝕜) (G := G) (X := Y)) μ hrtop
      (c.projection 𝕜 s)=(rescaledCutoff μ hr₀ hrtop c).projection 𝕜 s := by
  let α := zeroAtInftyAction (𝕜 := 𝕜) (A := 𝕜) (G := G) (X := Y)
  let c' := rescaledCutoff μ hr₀ hrtop c
  apply HaarCrossedProduct.ext
  have h₀ : (c.projection 𝕜 s : HaarCrossedProduct α μ) =ᵐ[μ] (c.coefficient 𝕜 s) :=
    HaarCrossedProduct.coe_ofIntegrable (α := α) (c.coefficient 𝕜 s) (c.integrable_coefficient 𝕜 s)
  have h₁ : (c'.projection 𝕜 s : HaarCrossedProduct α (r • μ)) =ᵐ[r • μ] (c'.coefficient 𝕜 s) :=
    HaarCrossedProduct.coe_ofIntegrable (α := α) (c'.coefficient 𝕜 s) (c'.integrable_coefficient 𝕜 s)
  filter_upwards [haarRescaleValue_ae α μ hrtop (c.projection 𝕜 s),Measure.ae_smul_measure h₀ r,h₁]
    with g e₀ e₁ e₂
  rw [e₀,e₁,e₂,rescaledCutoff_coefficient]



section

set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK Bost.Analytic.BanachAlgebraObject.kFunctor

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem isCutoffProjection_projection (Z : CocompactSubspace G Y) (ν : Measure G)
    [IsHaarMeasure ν] (c : TopSide.Cutoff ν Z) :
    IsCutoffProjection ν Z (show GAlgebra.Crossed ν (functionAlgebra 𝕜 Z) from
      c.projection 𝕜 (-1/2)) := by
  refine ⟨c.projection_idempotent 𝕜 _, c.function, c.compactSupport, c.nonneg, c.normalize, ?_⟩
  filter_upwards [HaarCrossedProduct.coe_ofIntegrable
    (α := zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Z) (A := 𝕜))
    (c.coefficient 𝕜 (-1/2)) (c.integrable_coefficient 𝕜 _)] with g hg y
  have h : c.projection 𝕜 (-1/2) g = c.coefficient 𝕜 (-1/2) g := hg
  refine (congrArg (fun f => f y) h).trans ?_
  rw [TopSide.Cutoff.coefficient_apply, RCLike.algebraMap_eq_ofReal, TopSide.modularPower,
    TopSide.modularFunction, show (-1/2 : ℝ) = -(1/2) by ring]
  rfl

theorem haarRescale_cutoff (Z : CocompactSubspace G Y) :
    nonUnitalKComparisonMap.{max u v, max u v} (E := GAlgebra.Crossed μ (functionAlgebra 𝕜 Z))
        (R := GAlgebra.Crossed (r • μ) (functionAlgebra 𝕜 Z))
        (haarRescaleAlg (functionAlgebra 𝕜 Z).action μ hr₀ hrtop)
        (haarRescaleAlg_continuous (functionAlgebra 𝕜 Z).action μ hr₀ hrtop) 0 (cutoff μ 𝕜 Z) =
      cutoff (r • μ) 𝕜 Z := by
  let c := Classical.choice (Z.exists_cutoff μ)
  let c' := rescaledCutoff μ hr₀ hrtop c
  have h₁ := isCutoffProjection_projection (𝕜 := 𝕜) Z μ c
  have h₂ := isCutoffProjection_projection (𝕜 := 𝕜) Z (r • μ) c'
  exact (congrArg (nonUnitalKComparisonMap.{max u v, max u v}
      (E := GAlgebra.Crossed μ (functionAlgebra 𝕜 Z))
      (R := GAlgebra.Crossed (r • μ) (functionAlgebra 𝕜 Z))
      (haarRescaleAlg (functionAlgebra 𝕜 Z).action μ hr₀ hrtop)
      (haarRescaleAlg_continuous (functionAlgebra 𝕜 Z).action μ hr₀ hrtop) 0)
      (cutoff_eq μ _ h₁)).trans
    ((map_idealIdempotentKZero_eq _ _ _ h₁.1 _ h₂.1
      (haarRescaleCutoff_projection μ hr₀ hrtop (𝕜 := 𝕜) c (-1/2))).trans
      (cutoff_eq (r • μ) _ h₂).symm)

theorem haarRescaleK_liftPoint (B : GAlgebra.{u} 𝕜 G) [B.action.StronglyContinuous]
    (hB : B.Admissible) (c : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ B) 0) :
    (haarRescaleKIso μ hr₀ hrtop (Obj.mk B hB) 0).hom
        (liftPoint μ B hB (Obj.mk B hB) (lift_obj_eq μ 0 _) c) =
      liftPoint (r • μ) B hB (Obj.mk B hB) (lift_obj_eq (r • μ) 0 _)
        (nonUnitalKComparisonMap.{max u v, max u v} (E := GAlgebra.Crossed μ B)
          (R := GAlgebra.Crossed (r • μ) B) (haarRescaleAlg B.action μ hr₀ hrtop)
          (haarRescaleAlg_continuous B.action μ hr₀ hrtop) 0 c) :=
  (hom_eqToHom_conj (lift_obj_eq μ 0 (Obj.mk B hB)) (lift_obj_eq (r • μ) 0 (Obj.mk B hB))
    (haarRescaleKIso μ hr₀ hrtop (Obj.mk B hB) 0).hom
    ((BanachAlgebraObject.kFunctor 0).map (haarRescaleBanachIso μ hr₀ hrtop (Obj.mk B hB)).hom)
    ((Category.id_comp _).trans (Category.comp_id _)) _).trans
  (congrArg (eqToHom (lift_obj_eq (r • μ) 0 (Obj.mk B hB)).symm).hom
    (map_kIn.{max u v} (B := algebra μ (Obj.mk B hB)) (C := algebra (r • μ) (Obj.mk B hB))
      (fromCrossed μ B hB) (continuous_fromCrossed μ B hB)
      (fromCrossed (r • μ) B hB) (continuous_fromCrossed (r • μ) B hB)
      (haarRescaleBanachIso μ hr₀ hrtop (Obj.mk B hB)).hom (haarRescaleAlg B.action μ hr₀ hrtop)
      (haarRescaleAlg_continuous B.action μ hr₀ hrtop) (fun _ => rfl) c))

theorem haarRescaleK_liftValue (A : Obj.{u} 𝕜 G) (w : (lift μ 0).obj A) :
    liftValue (r • μ) A ((haarRescaleKIso μ hr₀ hrtop A 0).hom w) =
      nonUnitalKComparisonMap.{max u v, max u v} (haarRescaleAlg A.alg.action μ hr₀ hrtop)
        (haarRescaleAlg_continuous A.alg.action μ hr₀ hrtop) 0 (liftValue μ A w) :=
  (congrArg (kOut.{max u v} (C := algebra (r • μ) A) (toCrossed (r • μ) A.alg A.admissible)
      (continuous_toCrossed (r • μ) A.alg A.admissible))
    (eqToHom_hom_conj (lift_obj_eq μ 0 A) (lift_obj_eq (r • μ) 0 A)
      (haarRescaleKIso μ hr₀ hrtop A 0).hom
      ((BanachAlgebraObject.kFunctor 0).map (haarRescaleBanachIso μ hr₀ hrtop A).hom)
      ((Category.id_comp _).trans (Category.comp_id _)) w)).trans
    (kOut_map.{max u v} (B := algebra μ A) (C := algebra (r • μ) A)
      (toCrossed μ A.alg A.admissible) (continuous_toCrossed μ A.alg A.admissible)
      (toCrossed (r • μ) A.alg A.admissible) (continuous_toCrossed (r • μ) A.alg A.admissible)
      (haarRescaleBanachIso μ hr₀ hrtop A).hom (haarRescaleAlg A.alg.action μ hr₀ hrtop)
      (haarRescaleAlg_continuous A.alg.action μ hr₀ hrtop) (fun _ => rfl) _)

theorem haarRescale_point (Z : CocompactSubspace G Y) :
    (haarRescaleKIso μ hr₀ hrtop (spaceObj 𝕜 Z) 0).hom (point μ 𝕜 Z) =
      point (r • μ) 𝕜 Z :=
  (haarRescaleK_liftPoint μ hr₀ hrtop (functionAlgebra 𝕜 Z) (spaceObj.{u,v} 𝕜 Z).admissible
      (cutoff μ 𝕜 Z)).trans
    (congrArg (liftPoint (r • μ) (functionAlgebra 𝕜 Z) (spaceObj.{u,v} 𝕜 Z).admissible
      (Obj.mk (functionAlgebra 𝕜 Z) (spaceObj.{u,v} 𝕜 Z).admissible) (lift_obj_eq (r • μ) 0 _))
      (haarRescale_cutoff μ hr₀ hrtop (𝕜 := 𝕜) Z))

theorem haarRescale_family (z : Top.space Y A) :
    (haarRescaleKIso μ hr₀ hrtop A 0).hom ((family μ Y).assemble A z) =
      (family (r • μ) Y).assemble A z := by
  refine Top.induction (P := fun x => (haarRescaleKIso μ hr₀ hrtop A 0).hom
    ((family μ Y).assemble A x) = (family (r • μ) Y).assemble A x) ?_ z
  intro Z x
  have h := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (haarRescaleK_natural μ hr₀ hrtop 0 x)) (point μ 𝕜 Z)
  exact (congrArg (haarRescaleKIso μ hr₀ hrtop A 0).hom
      ((family μ Y).assemble_stage (Y := Z) x)).trans
    (h.trans ((congrArg ((lift (r • μ) 0).map x) (haarRescale_point μ hr₀ hrtop Z)).trans
      ((family (r • μ) Y).assemble_stage (Y := Z) x).symm))

theorem haarRescale_assembly (z : Top.space Y A) :
    nonUnitalKComparisonMap.{max u v, max u v} (haarRescaleAlg A.alg.action μ hr₀ hrtop)
        (haarRescaleAlg_continuous A.alg.action μ hr₀ hrtop) 0 (assembly μ Y A z) =
      assembly (r • μ) Y A z :=
  (congrArg (nonUnitalKComparisonMap.{max u v, max u v} (haarRescaleAlg A.alg.action μ hr₀ hrtop)
      (haarRescaleAlg_continuous A.alg.action μ hr₀ hrtop) 0) (assembly_apply μ Y A z)).trans
    ((haarRescaleK_liftValue μ hr₀ hrtop A _).symm.trans
      ((congrArg (liftValue (r • μ) A) (haarRescale_family μ hr₀ hrtop A z)).trans
        (assembly_apply (r • μ) Y A z).symm))

include hr₀ hrtop in
theorem assembly_bijective_rescale_iff :
    Function.Bijective (assembly μ Y A) ↔ Function.Bijective (assembly (r • μ) Y A) := by
  let f := haarRescaleAlg A.alg.action μ hr₀ hrtop
  have hf : Topology.IsEmbedding f :=
    (AddMonoidHomClass.isometry_of_norm f
      (haarRescaleValue_norm A.alg.action μ hr₀ hrtop)).isEmbedding
  have hb := nonUnitalKComparisonMap_bijective.{max u v, max u v} f hf
    (haarRescaleAlg_bijective A.alg.action μ hr₀ hrtop).2
    (haarRescaleAlg_continuous A.alg.action μ hr₀ hrtop) 0
  have h : ⇑(assembly (r • μ) Y A) =
      ⇑(nonUnitalKComparisonMap.{max u v, max u v} f
        (haarRescaleAlg_continuous A.alg.action μ hr₀ hrtop) 0) ∘ ⇑(assembly μ Y A) :=
    funext fun z => (haarRescale_assembly μ hr₀ hrtop A z).symm
  rw [h]
  exact (Function.Bijective.of_comp_iff' hb _).symm

end

section Compact

set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK

variable [CompactSpace G]

def compactNormalizedHaar : Measure G := (μ Set.univ)⁻¹ • μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [CompactSpace G] in
theorem compactHaarMass_ne_zero : μ Set.univ ≠ 0 := measure_univ_ne_zero.mpr (NeZero.ne μ)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
theorem compactHaarMass_ne_top : μ Set.univ ≠ ∞ := isCompact_univ.measure_lt_top.ne

instance compactNormalizedHaar_isHaar : IsHaarMeasure (compactNormalizedHaar μ) :=
  IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.2 (compactHaarMass_ne_top μ))
    (ENNReal.inv_ne_top.2 (compactHaarMass_ne_zero μ))

instance compactNormalizedHaar_isProbability : IsProbabilityMeasure (compactNormalizedHaar μ) where
  measure_univ := by
    change ((μ Set.univ)⁻¹ • μ) Set.univ=1
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (compactHaarMass_ne_zero μ) (compactHaarMass_ne_top μ)]

theorem assembly_bijective_normalized_iff :
    Function.Bijective (assembly μ Y A) ↔ Function.Bijective (assembly (compactNormalizedHaar μ) Y A) := by
  let : IsHaarMeasure ((μ Set.univ)⁻¹ • μ) := compactNormalizedHaar_isHaar μ
  exact assembly_bijective_rescale_iff μ (ENNReal.inv_ne_zero.2 (compactHaarMass_ne_top μ))
    (ENNReal.inv_ne_top.2 (compactHaarMass_ne_zero μ)) A

end Compact


end Bost.Criterion.Haar
