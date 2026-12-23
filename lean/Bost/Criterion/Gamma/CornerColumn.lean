module

public import Bost.Criterion.Gamma.CornerDiag
public import Bost.Criterion.Gamma.CornerOperators
public import Bost.Criterion.Gamma.CornerRegular
public import Bost.Criterion.Gamma.Crossed
public import Bost.Criterion.Gamma.Integrand
public import Bost.Criterion.Gamma.Commute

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

local notation "H" => essentialHilbert D

local notation "ρ" => essentialCoefficient D

local notation "M" => Regular.coeffModule μ D

local notation "σ" => ModuleRep.operator (Regular.coeffModule μ D) (essentialHilbert D)
  (essentialCoefficient D)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

theorem cornerLeft_column (b : HaarCrossedProduct D.alg.action μ) (ζ : Lp D.alg.carrier 2 μ) (η : H) :
    σ (cornerDiag μ D (Regular.representation μ D (universalRegularHaarComparison D.alg.action μ b)))
        (firstIsometry μ D (columnValue μ D η ζ)) =
      firstIsometry μ D (cornerRegular μ D (universalRegularHaarComparison D.alg.action μ b)
        (columnValue μ D η ζ)) := by
  let b' : Lp D.alg.carrier 1 μ := b
  let T : (M).V →L[ℂ] ModuleRep.space M H ρ :=
    ⟨((ModuleRep.tmul M H ρ).flip η).comp (ModuleRep.first M), continuous_tmul_first μ D η⟩
  have hT (ζ' : Lp D.alg.carrier 2 μ) : T (Regular.columnIn μ D ζ') =
      firstIsometry μ D (columnValue μ D η ζ') := (firstIsometry_value μ D ζ' η).symm
  have hi := Regular.integrable_columnIn_integrand μ D b' ζ
  have h₁ : σ (cornerDiag μ D (Regular.representation μ D (universalRegularHaarComparison D.alg.action μ b)))
      (firstIsometry μ D (columnValue μ D η ζ)) =
      T (Regular.leftOp μ D (universalRegularHaarComparison D.alg.action μ b)
        (Regular.columnIn μ D ζ)) := by
    have h : (cornerDiag μ D (Regular.representation μ D
        (universalRegularHaarComparison D.alg.action μ b))).val
          (ModuleRep.first M (moduleColumn μ D ζ)) =
        ModuleRep.first M (Regular.leftOp μ D (universalRegularHaarComparison D.alg.action μ b)
          (Regular.columnIn μ D ζ)) := cornerDiag_apply μ D _ _
    rw [firstIsometry_value]
    exact (ModuleRep.operator_tmul M H ρ _ _ η).trans
      (congrArg (fun z => ModuleRep.tmul M H ρ z η) h)
  have hcv : Integrable (fun g => columnValue μ D η
      (Regular.diagonal μ D (b' g) (Regular.shift μ D g ζ))) μ := by
    have h := (haarRegularCovariant D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D))).integrable_homogeneous_apply μ
        (L1.integrable_coeFn b') (columnValue μ D η ζ)
    exact h.congr (Eventually.of_forall fun g => homogeneous_columnValue μ D g (b' g) ζ η)
  have h₂ : cornerRegular μ D (universalRegularHaarComparison D.alg.action μ b)
      (columnValue μ D η ζ) =
      ∫ g, columnValue μ D η (Regular.diagonal μ D (b' g) (Regular.shift μ D g ζ)) ∂μ := by
    rw [cornerRegular_comparison, CovariantRepresentation.integratedHaar_apply]
    exact integral_congr_ae (Eventually.of_forall fun g =>
      homogeneous_columnValue μ D g (b' g) ζ η)
  rw [h₁, Regular.leftOp_comparison_columnIn]
  refine (T.integral_comp_comm hi).symm.trans ?_
  rw [h₂]
  refine Eq.trans ?_ ((firstIsometry μ D).integral_comp_comm hcv)
  exact integral_congr_ae (Eventually.of_forall fun g => hT _)

end Bost.Criterion.Gamma
