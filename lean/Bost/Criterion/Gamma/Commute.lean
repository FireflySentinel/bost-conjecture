module

public import Bost.Criterion.Gamma.Comparison
public import Bost.Criterion.Gamma.Integrand

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.RealCStar Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier
local notation "H" => faithfulCoefficientHilbert D.alg.carrier
local notation "ρ" => faithfulCoefficientRepresentation D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

local instance commuteCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

theorem leftOp_comparison_columnIn (f : HaarCrossedProduct D.alg.action μ) (ζ : L2) :
    leftOp μ D (universalRegularHaarComparison D.alg.action μ f) (columnIn μ D ζ) =
      ∫ g, columnIn μ D (diagonal μ D ((show Lp B 1 μ from f) g) (shift μ D g ζ)) ∂μ := by
  refine val_injective μ D (ContinuousLinearMap.ext fun h => ?_)
  rw [val_integral_apply μ D (integrable_columnIn_integrand μ D (show Lp B 1 μ from f) ζ),
    val_leftOp, val_comparison, val_columnIn, ContinuousLinearMap.comp_apply,
    CovariantRepresentation.integratedHaar_apply]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [val_columnIn]
  exact homogeneous_column μ D g ((show Lp B 1 μ from f) g) ζ h

theorem continuous_leftOp (S : Space μ D) :
    Continuous fun x : reducedCarrier μ D => leftOp μ D x S := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖S‖₊) fun a b => ?_).continuous
  have h : leftOp μ D a S - leftOp μ D b S = leftOp μ D (a-b) S :=
    val_injective μ D (ContinuousLinearMap.sub_comp a.val b.val (val μ D S)).symm
  rw [dist_eq_norm, dist_eq_norm, coe_nnnorm, mul_comm, h]
  exact opNorm_comp_le (a-b).val (val μ D S)

theorem commute_leftOp (Q : Space μ D →L[ℂ] Space μ D) (q : L2 → L2)
    (hQ : ∀ ζ, Q (columnIn μ D ζ) = columnIn μ D (q ζ))
    (hd : ∀ a ζ, q (diagonal μ D a ζ) = diagonal μ D a (q ζ))
    (hs : ∀ g ζ, q (shift μ D g ζ) = shift μ D g (q ζ))
    (x : reducedCarrier μ D) (S : Space μ D) : Q (leftOp μ D x S) = leftOp μ D x (Q S) := by
  have key (f : HaarCrossedProduct D.alg.action μ) (ζ : L2) :
      Q (leftOp μ D (universalRegularHaarComparison D.alg.action μ f) (columnIn μ D ζ)) =
        leftOp μ D (universalRegularHaarComparison D.alg.action μ f) (Q (columnIn μ D ζ)) := by
    rw [hQ, leftOp_comparison_columnIn, leftOp_comparison_columnIn,
      ← Q.integral_comp_comm (integrable_columnIn_integrand μ D (show Lp B 1 μ from f) ζ)]
    exact integral_congr_ae (Eventually.of_forall fun g => by
      dsimp only
      rw [hQ, hd, hs])
  refine isClosed_property (denseRange_universalRegularHaarComparison D.alg.action μ)
    (isClosed_eq (Q.continuous.comp (continuous_leftOp μ D S)) (continuous_leftOp μ D (Q S)))
    (fun f => ?_) x
  exact columnIn_ext μ D
    (f := fun y => Q (leftOp μ D (universalRegularHaarComparison D.alg.action μ f) y))
    (g := fun y => leftOp μ D (universalRegularHaarComparison D.alg.action μ f) (Q y))
    (Q.continuous.comp (leftOp μ D (universalRegularHaarComparison D.alg.action μ f)).continuous)
    ((leftOp μ D (universalRegularHaarComparison D.alg.action μ f)).continuous.comp Q.continuous)
    (key f) S

end Bost.Criterion.Gamma.Regular
