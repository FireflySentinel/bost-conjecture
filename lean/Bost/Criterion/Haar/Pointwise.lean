module

public import Bost.LocallyCompact.HaarCompactDensity
public import Bost.LocallyCompact.HaarFunctoriality

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

variable {𝕜 : Type} [RCLike 𝕜]
  {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)
  [α.StronglyContinuous] [β.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]


local notation "L" => HaarCrossedProduct α μ
local notation "N" => HaarCrossedProduct β μ

def pointwise (f : A →L[𝕜] B) : L →L[𝕜] N := f.compLpL 1 μ

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem coe_pointwise (f : A →L[𝕜] B) (x : L) :
    pointwise α β μ f x =ᵐ[μ] (fun g => f (x g)) :=
  f.coeFn_compLpL (x : Lp A 1 μ)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem pointwise_product (f g h : A →L[𝕜] B)
    (hh : ∀ t a b, f a * β t (g b) = h (a * α t b)) (x y : L) :
    pointwise α β μ f x * pointwise α β μ g y = pointwise α β μ h (x*y) := by
  apply HaarCrossedProduct.ext
  refine ((coe_mul _ _).trans (twistedConvolution_congr β μ
    (coe_pointwise α β μ f x) (coe_pointwise α β μ g y))).trans ?_
  refine Filter.EventuallyEq.trans ?_ ((coe_pointwise α β μ h (x*y)).trans
    ((coe_mul x y).fun_comp h)).symm
  filter_upwards [(integrable_convolutionKernel α μ x.integrable y.integrable).prod_left_ae] with k hk
  change _ = h (∫ t, convolutionKernel α x y (t,k) ∂μ)
  rw [← h.integral_comp_comm hk]
  exact integral_congr_ae (ae_of_all _ fun t => hh t (x t) (y (t⁻¹ * k)))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem pointwise_inverse (f : A →L[𝕜] B) (g : B →L[𝕜] A)
    (h : ∀ a, g (f a) = a) (x : L) :
    pointwise β α μ g (pointwise α β μ f x) = x := by
  apply HaarCrossedProduct.ext
  exact (coe_pointwise β α μ g _).trans (((coe_pointwise α β μ f x).fun_comp g).trans
    (ae_of_all _ fun t => h (x t)))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] in
theorem pointwise_zero (f : A →L[𝕜] B) (g : B →L[𝕜] A)
    (h : ∀ a, g (f a) = 0) (x : L) :
    pointwise β α μ g (pointwise α β μ f x) = 0 := by
  apply HaarCrossedProduct.ext
  refine (coe_pointwise β α μ g _).trans (((coe_pointwise α β μ f x).fun_comp g).trans ?_)
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero A 1 μ).symm
  exact ae_of_all _ fun t => h (x t)

end Bost.Criterion.Haar
