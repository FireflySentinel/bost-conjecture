module

public import Bost.LocallyCompact.HaarFunctoriality
public import Bost.LocallyCompact.HaarLpCoordinates

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] [NormedSpace ℝ B] [CompleteSpace B]
    [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    (α : IsometricAction ℝ G A) [α.StronglyContinuous]
    (β : IsometricAction ℂ G B) [β.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (coordinates : B ≃L[ℝ] A × A)

local notation "RealHaar" => HaarCrossedProduct α μ
local notation "ComplexHaar" => HaarCrossedProduct β μ

local instance : NormedSpace ℝ ComplexHaar := inferInstanceAs (NormedSpace ℝ (Lp B 1 μ))

def haarRealComplexCoordinates : ComplexHaar ≃L[ℝ] RealHaar × RealHaar :=
  (lpCoeffEquiv 1 μ coordinates).trans (lpProdCoordinatesEquiv 1 μ)

omit [IsScalarTower ℝ ℂ B] in
theorem haarRealComplexCoordinates_fst_ae (x : ComplexHaar) :
    (fun t => (haarRealComplexCoordinates α β μ coordinates x).1 t) =ᵐ[μ]
      fun t => (coordinates (x t)).1 :=
  (lpProdCoordinatesEquiv_fst_ae (𝕜 := ℝ) 1 μ (lpCoeffEquiv 1 μ coordinates x)).trans
    ((lpCoeffEquiv_ae 1 μ coordinates x).fun_comp Prod.fst)

omit [IsScalarTower ℝ ℂ B] in
theorem haarRealComplexCoordinates_snd_ae (x : ComplexHaar) :
    (fun t => (haarRealComplexCoordinates α β μ coordinates x).2 t) =ᵐ[μ]
      fun t => (coordinates (x t)).2 :=
  (lpProdCoordinatesEquiv_snd_ae (𝕜 := ℝ) 1 μ (lpCoeffEquiv 1 μ coordinates x)).trans
    ((lpCoeffEquiv_ae 1 μ coordinates x).fun_comp Prod.snd)

def realCoefficient : B →L[ℝ] A := (ContinuousLinearMap.fst ℝ A A).comp coordinates.toContinuousLinearMap
def imagCoefficient : B →L[ℝ] A := (ContinuousLinearMap.snd ℝ A A).comp coordinates.toContinuousLinearMap

variable (hAction : ∀ g b, coordinates (β g b) = (α g (coordinates b).1, α g (coordinates b).2))
    (hMul : ∀ b c, coordinates (b * c) =
      ((coordinates b).1 * (coordinates c).1 - (coordinates b).2 * (coordinates c).2,
        (coordinates b).1 * (coordinates c).2 + (coordinates b).2 * (coordinates c).1))

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] in
include hAction hMul in
theorem realCoefficient_twistedConvolution (x y : ComplexHaar) :
    (fun t => realCoefficient coordinates (twistedConvolution β μ x y t)) =ᵐ[μ]
      fun t => twistedConvolution α μ (realCoefficient coordinates ∘ x) (realCoefficient coordinates ∘ y) t -
        twistedConvolution α μ (imagCoefficient coordinates ∘ x) (imagCoefficient coordinates ∘ y) t := by
  let R := realCoefficient coordinates
  let I := imagCoefficient coordinates
  have h₁ := (integrable_convolutionKernel α μ (R.integrable_comp x.integrable) (R.integrable_comp y.integrable)).prod_left_ae
  have h₂ := (integrable_convolutionKernel α μ (I.integrable_comp x.integrable) (I.integrable_comp y.integrable)).prod_left_ae
  filter_upwards [(integrable_convolutionKernel β μ x.integrable y.integrable).prod_left_ae, h₁, h₂] with t ht ht₁ ht₂
  change R (∫ g, convolutionKernel β x y (g,t) ∂μ) = _
  rw [← R.integral_comp_comm ht]
  change _ = (∫ g, convolutionKernel α (R ∘ x) (R ∘ y) (g,t) ∂μ) -
    ∫ g, convolutionKernel α (I ∘ x) (I ∘ y) (g,t) ∂μ
  refine Eq.trans ?_ (integral_sub ht₁ ht₂)
  apply integral_congr_ae
  apply ae_of_all
  intro g
  have h := congrArg Prod.fst (hMul (x g) (β g (y (g⁻¹ * t))))
  rw [hAction] at h
  exact h

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] in
include hAction hMul in
theorem imagCoefficient_twistedConvolution (x y : ComplexHaar) :
    (fun t => imagCoefficient coordinates (twistedConvolution β μ x y t)) =ᵐ[μ]
      fun t => twistedConvolution α μ (realCoefficient coordinates ∘ x) (imagCoefficient coordinates ∘ y) t +
        twistedConvolution α μ (imagCoefficient coordinates ∘ x) (realCoefficient coordinates ∘ y) t := by
  let R := realCoefficient coordinates
  let I := imagCoefficient coordinates
  have h₁ := (integrable_convolutionKernel α μ (R.integrable_comp x.integrable) (I.integrable_comp y.integrable)).prod_left_ae
  have h₂ := (integrable_convolutionKernel α μ (I.integrable_comp x.integrable) (R.integrable_comp y.integrable)).prod_left_ae
  filter_upwards [(integrable_convolutionKernel β μ x.integrable y.integrable).prod_left_ae, h₁, h₂] with t ht ht₁ ht₂
  change I (∫ g, convolutionKernel β x y (g,t) ∂μ) = _
  rw [← I.integral_comp_comm ht]
  change _ = (∫ g, convolutionKernel α (R ∘ x) (I ∘ y) (g,t) ∂μ) +
    ∫ g, convolutionKernel α (I ∘ x) (R ∘ y) (g,t) ∂μ
  refine Eq.trans ?_ (integral_add ht₁ ht₂)
  apply integral_congr_ae
  apply ae_of_all
  intro g
  have h := congrArg Prod.snd (hMul (x g) (β g (y (g⁻¹ * t))))
  rw [hAction] at h
  exact h

include hAction hMul in
omit [IsScalarTower ℝ ℂ B] in
theorem haarRealComplexCoordinates_mul (x y : ComplexHaar) :
    haarRealComplexCoordinates α β μ coordinates (x * y) =
      ((haarRealComplexCoordinates α β μ coordinates x).1 * (haarRealComplexCoordinates α β μ coordinates y).1 -
        (haarRealComplexCoordinates α β μ coordinates x).2 * (haarRealComplexCoordinates α β μ coordinates y).2,
        (haarRealComplexCoordinates α β μ coordinates x).1 * (haarRealComplexCoordinates α β μ coordinates y).2 +
        (haarRealComplexCoordinates α β μ coordinates x).2 * (haarRealComplexCoordinates α β μ coordinates y).1) := by
  let X := haarRealComplexCoordinates α β μ coordinates x
  let Y := haarRealComplexCoordinates α β μ coordinates y
  have hrx : (X.1 : RealHaar) =ᵐ[μ] realCoefficient coordinates ∘ x :=
    haarRealComplexCoordinates_fst_ae α β μ coordinates x
  have hix : (X.2 : RealHaar) =ᵐ[μ] imagCoefficient coordinates ∘ x :=
    haarRealComplexCoordinates_snd_ae α β μ coordinates x
  have hry : (Y.1 : RealHaar) =ᵐ[μ] realCoefficient coordinates ∘ y :=
    haarRealComplexCoordinates_fst_ae α β μ coordinates y
  have hiy : (Y.2 : RealHaar) =ᵐ[μ] imagCoefficient coordinates ∘ y :=
    haarRealComplexCoordinates_snd_ae α β μ coordinates y
  have hrr := (HaarCrossedProduct.coe_mul X.1 Y.1).trans (twistedConvolution_congr α μ hrx hry)
  have hii := (HaarCrossedProduct.coe_mul X.2 Y.2).trans (twistedConvolution_congr α μ hix hiy)
  have hri := (HaarCrossedProduct.coe_mul X.1 Y.2).trans (twistedConvolution_congr α μ hrx hiy)
  have hir := (HaarCrossedProduct.coe_mul X.2 Y.1).trans (twistedConvolution_congr α μ hix hry)
  apply Prod.ext <;> apply HaarCrossedProduct.ext
  · refine (haarRealComplexCoordinates_fst_ae α β μ coordinates (x * y)).trans ?_
    refine ((HaarCrossedProduct.coe_mul x y).fun_comp (realCoefficient coordinates)).trans ?_
    refine (realCoefficient_twistedConvolution α β μ coordinates hAction hMul x y).trans ?_
    exact ((Lp.coeFn_sub (show Lp A 1 μ from X.1 * Y.1) (show Lp A 1 μ from X.2 * Y.2)).trans
      (hrr.sub hii)).symm
  · refine (haarRealComplexCoordinates_snd_ae α β μ coordinates (x * y)).trans ?_
    refine ((HaarCrossedProduct.coe_mul x y).fun_comp (imagCoefficient coordinates)).trans ?_
    refine (imagCoefficient_twistedConvolution α β μ coordinates hAction hMul x y).trans ?_
    exact ((HaarCrossedProduct.coe_add (X.1 * Y.2) (X.2 * Y.1)).trans (hri.add hir)).symm

end Bost.LocallyCompact
