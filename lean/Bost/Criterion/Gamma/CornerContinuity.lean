module

public import Bost.Criterion.Gamma.CornerSpace
public import Bost.Criterion.Gamma.CornerDiag
public import Bost.Criterion.Gamma.Crossed

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

def cornerLeft (r : reducedCarrier μ D) : cornerHilbert μ D →L[ℂ] cornerHilbert μ D :=
  cornerOperator μ D (cornerDiag μ D (Regular.representation μ D r))

theorem continuous_leftOperator : Continuous (Regular.leftOp μ D) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  have h : Regular.leftOp μ D a - Regular.leftOp μ D b = Regular.leftOp μ D (a - b) :=
    ContinuousLinearMap.ext fun S => Regular.val_injective μ D
      (ContinuousLinearMap.sub_comp a.val b.val (Regular.val μ D S)).symm
  rw [dist_eq_norm, dist_eq_norm, h, NNReal.coe_one, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun S =>
    ContinuousLinearMap.opNorm_comp_le (a - b).val (Regular.val μ D S)

theorem continuous_cornerLeft : Continuous (cornerLeft μ D) := by
  have h₁ : Continuous (cornerOperator μ D) :=
    AddMonoidHomClass.continuous_of_bound (cornerOperator μ D) 1 fun T =>
      (NonUnitalStarAlgHom.norm_apply_le (cornerOperator μ D) T).trans (one_mul _).ge
  have h₂ : Continuous (cornerDiag μ D) :=
    AddMonoidHomClass.continuous_of_bound (cornerDiag μ D) 1 fun T =>
      (NonUnitalStarAlgHom.norm_apply_le (cornerDiag μ D) T).trans (one_mul _).ge
  have h₄ : Continuous fun r : reducedCarrier μ D => (Regular.representation μ D r).val :=
    continuous_leftOperator μ D
  have h₃ : Continuous fun r : reducedCarrier μ D => Regular.representation μ D r :=
    continuous_induced_rng.mpr h₄
  change Continuous fun r => cornerOperator μ D (cornerDiag μ D (Regular.representation μ D r))
  exact h₁.comp (h₂.comp h₃)

end Bost.Criterion.Gamma
