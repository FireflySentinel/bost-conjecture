module

public import Bost.LocallyCompact.HaarRegularPair
public import Bost.LocallyCompact.BanachPairIsometry
public import Bost.LocallyCompact.RegularWeightedCycle

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.LocallyCompact


variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G)
    [IsMulLeftInvariant μ] [SFinite μ] (M : ContinuousLength G)

local notation "W" => WeightedHaarCrossedProduct α μ M
local notation "E" => haarDescendedBanachPair α μ M (regularPair 𝕜 A)
local notation "P" => regularWeightedCovariance α (ContinuousLength.zero : ContinuousLength G)

def haarRegularPairCoordinates : CoordinateEquiv E (regularPair 𝕜 W) where
  left := haarRegularTransport α μ
  right := LinearIsometryEquiv.refl 𝕜 _
  left_action := haarRegular_left α μ M
  right_action a x := haarRegular_right α μ M x a
  pairing x y := (haarRegular_pairing α μ M x y).symm

theorem haarRegularUnit_source_right (a x : W) :
    ((P).haarPairedRepresentation μ M a).2 x = (a * x : W) := by
  let Q := haarCoefficientKernel α
  let K := (P).right.haarActionKernel
  change K.convolution μ M a x = _
  erw [← haarCoefficientKernel_mul α μ M a x]
  apply Lp.ext
  refine (K.convolution_ae μ M a x).trans ((?_ : _ =ᵐ[μ] _).trans (Q.convolution_ae μ M a x).symm)
  apply ae_of_all
  intro h
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  change haarWeightRatio M g (g⁻¹ * h) •
      ((ContinuousLength.zero : ContinuousLength G).weight g)⁻¹ • (a g * α g (x (g⁻¹ * h))) =
    haarWeightRatio M g (g⁻¹ * h) • (a g * α g (x (g⁻¹ * h)))
  rw [ContinuousLength.weight_zero, inv_one, one_smul]

theorem haarRegularUnit_source_left (a : W) (x : Lp A 1 μ) :
    haarRegularTransport α μ (((P).haarPairedRepresentation μ M a).1 x) =
      ((show W from haarRegularTransport α μ x) * a : W) := by
  let K := (P).haarSourceLeftKernel
  let Q := haarCoefficientKernel α
  change haarRegularTransport α μ (K.convolution μ M x a) = _
  erw [← haarCoefficientKernel_mul α μ M]
  apply Lp.ext
  have h₁ := (haarRegularTransport_ae α μ (K.convolution μ M x a)).trans
    ((K.convolution_ae μ M x a).mono fun h e => congrArg (α h) e)
  have h₂ := (Q.convolution_ae μ M (haarRegularTransport α μ x) a).trans
    (haarWeightedBilinear_congr μ M Q.eval (haarRegularTransport_ae α μ x) EventuallyEq.rfl)
  refine h₁.trans ((?_ : _ =ᵐ[μ] _).trans h₂.symm)
  filter_upwards [(K.integral_estimate μ M (L1.integrable_coeFn x) (L1.integrable_coeFn a)).1.prod_left_ae] with h hh
  change (α.toContinuousLinearMap h) (∫ g, haarWeightedPairKernel M K.eval x a (g,h) ∂μ) = _
  rw [← (α.toContinuousLinearMap h).integral_comp_comm hh]
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  change (α.toContinuousLinearMap h) (haarWeightRatio M g (g⁻¹ * h) •
      ((ContinuousLength.zero : ContinuousLength G).weight (g⁻¹ * h))⁻¹ •
        α (g⁻¹ * h)⁻¹ (x g * a (g⁻¹ * h))) =
    haarWeightRatio M g (g⁻¹ * h) • (α g (x g) * α g (a (g⁻¹ * h)))
  rw [ContinuousLength.weight_zero, inv_one, one_smul, map_smul_of_tower]
  apply congrArg (haarWeightRatio M g (g⁻¹ * h) • ·)
  change α h (α (g⁻¹ * h)⁻¹ (x g * a (g⁻¹ * h))) = _
  rw [← α.mul_apply, show h * (g⁻¹ * h)⁻¹ = g by rw [mul_inv_rev, inv_inv, mul_inv_cancel_left], map_mul]

theorem haarRegularUnit_transportOperator (a : W) :
    (haarRegularPairCoordinates α μ M).transportOperator ((P).haarPairedRepresentation μ M a) =
      regularOperator 𝕜 W a := by
  let e := haarRegularPairCoordinates α μ M
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
  · obtain ⟨x, rfl⟩ := e.left.surjective z
    rw [e.transportOperator_left]
    exact haarRegularUnit_source_left α μ M a x
  · obtain ⟨x, rfl⟩ := e.right.surjective z
    rw [e.transportOperator_right]
    exact haarRegularUnit_source_right α μ M a x

end Bost.LocallyCompact
