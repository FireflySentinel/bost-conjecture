module

public import Bost.Criterion.Gamma.ColumnRep
public import Bost.Criterion.Gamma.CornerDiag
public import Bost.Criterion.Gamma.DescentData
public import Bost.Criterion.Gamma.Comparison
public import Bost.LocallyCompact.HaarReducedRegularComparisonFormula

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct ZeroAtInfty MultiplierAlgebra
  CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.Group Haar TopSide OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y]
  [ContinuousSMul G Y] [ProperSMul G Y] (θ : CentralAction D Y)

local notation "B" => D.alg.carrier

local notation "H" => essentialHilbert D

local notation "ρ" => essentialCoefficient D

local notation "M" => Regular.coeffModule μ D

local notation "N" => ModuleRep.total (Regular.coeffModule μ D)

local notation "σ" => ModuleRep.operator (Regular.coeffModule μ D) (essentialHilbert D)
  (essentialCoefficient D)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

def cornerRegular (r : reducedCarrier μ D) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  (haarReducedRegularComparison D.alg.action μ (faithfulCoefficientRepresentation B) ρ
    (faithfulCoefficientRepresentation_injective B) r).val

theorem cornerRegular_comparison (b : HaarCrossedProduct D.alg.action μ) :
    cornerRegular μ D (universalRegularHaarComparison D.alg.action μ b) =
      (haarRegularCovariant D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D))).integratedHaar μ
          (show Lp B 1 μ from b) :=
  congrArg Subtype.val (haarReducedRegularComparison_apply D.alg.action μ
    (faithfulCoefficientRepresentation B) ρ (faithfulCoefficientRepresentation_injective B) b)

theorem continuous_cornerRegular : Continuous (cornerRegular μ D) :=
  continuous_subtype_val.comp (continuous_haarReducedRegularComparison D.alg.action μ
    (faithfulCoefficientRepresentation B) ρ (faithfulCoefficientRepresentation_injective B))

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] [SFinite μ] in
theorem homogeneous_columnValue (g : G) (a : B) (ζ : Lp B 2 μ) (η : H) :
    (haarRegularCovariant D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D))).homogeneous g a
        (columnValue μ D η ζ) =
      columnValue μ D η (Regular.diagonal μ D a (Regular.shift μ D g ζ)) := by
  change haarRegularDiagonal D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D)) a
    (haarRegularShift (𝕜 := ℂ) μ g (columnValue μ D η ζ)) =
      columnValue μ D η (Regular.diagonalValue μ D a (Regular.shift μ D g ζ))
  refine Lp.ext ?_
  filter_upwards [haarRegularDiagonal_ae D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D)) a
      (haarRegularShift (𝕜 := ℂ) μ g (columnValue μ D η ζ)),
    haarRegularShift_ae (𝕜 := ℂ) μ g (columnValue μ D η ζ),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (columnValue_ae μ D η ζ),
    columnValue_ae μ D η (Regular.diagonalValue μ D a (Regular.shift μ D g ζ)),
    Regular.diagonalValue_ae μ D a (Regular.shift μ D g ζ), Regular.shift_ae μ D g ζ]
    with t h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, map_mul]
  rfl

end Bost.Criterion.Gamma
