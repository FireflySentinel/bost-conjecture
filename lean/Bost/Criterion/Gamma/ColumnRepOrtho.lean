module

public import Bost.Criterion.Gamma.ColumnRepSecond

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier

local notation "H" => essentialHilbert D

local notation "ρ" => essentialCoefficient D

local notation "M" => Regular.coeffModule μ D

local notation "K₀" => ModuleRep.space (Regular.coeffModule μ D) (essentialHilbert D)
  (essentialCoefficient D)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem inner_first_secondIsometry (y : Lp H 2 μ) (z : H) :
    ⟪firstIsometry μ D y, secondIsometry μ D z⟫_ℂ = 0 := by
  refine (denseRange_firstSource μ D).induction_on
    (p := fun y => ⟪firstIsometry μ D y, secondIsometry μ D z⟫_ℂ = 0) y
    (isClosed_eq ((firstIsometry μ D).continuous.inner continuous_const) continuous_const)
    fun a => ?_
  refine (denseRange_secondSource D).induction_on
    (p := fun z => ⟪firstIsometry μ D (firstSource μ D a), secondIsometry μ D z⟫_ℂ = 0) z
    (isClosed_eq (continuous_const.inner (secondIsometry μ D).continuous) continuous_const)
    fun b => ?_
  rw [firstIsometry_source, secondIsometry_source]
  induction a using TensorProduct.inductionOn with
  | tmul ζ η =>
    induction b using TensorProduct.inductionOn with
    | tmul d η' =>
      rw [firstTarget_tmul, secondTarget_tmul, ModuleRep.inner_tmul,
        ModuleRep.inner_first_second, map_zero, _root_.zero_apply, inner_zero_right]
    | add x w hx hw => rw [map_add, inner_add_right, hx, hw, add_zero]
  | add x w hx hw => rw [map_add, inner_add_left, hx, hw, add_zero]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem adjoint_first_isometry (y : Lp H 2 μ) :
    adjoint (firstIsometry μ D) (firstIsometry μ D y) = y :=
  DFunLike.congr_fun ((norm_map_iff_adjoint_comp_self (firstIsometry μ D)).mp
    (norm_firstIsometry μ D)) y

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem adjoint_second_isometry (z : H) :
    adjoint (secondIsometry μ D) (secondIsometry μ D z) = z :=
  DFunLike.congr_fun ((norm_map_iff_adjoint_comp_self (secondIsometry μ D)).mp
    (norm_secondIsometry μ D)) z

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem adjoint_first_second (z : H) : adjoint (firstIsometry μ D) (secondIsometry μ D z) = 0 := by
  refine ext_inner_left ℂ fun y => ?_
  rw [adjoint_inner_right, inner_first_secondIsometry, inner_zero_right]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem adjoint_second_first (y : Lp H 2 μ) :
    adjoint (secondIsometry μ D) (firstIsometry μ D y) = 0 := by
  refine ext_inner_left ℂ fun z => ?_
  rw [adjoint_inner_right, inner_zero_right, ← inner_conj_symm, inner_first_secondIsometry, map_zero]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem continuous_tmul_first (η : H) :
    Continuous fun y : Regular.Space μ D => ModuleRep.tmul M H ρ (ModuleRep.first M y) η := by
  refine AddMonoidHomClass.continuous_of_bound
    (((ModuleRep.tmul M H ρ).flip η).comp (ModuleRep.first M)) ‖η‖ fun y => ?_
  change ‖ModuleRep.tmul M H ρ (ModuleRep.first M y) η‖ ≤ ‖η‖ * ‖(show (M).V from y)‖
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ModuleRep.inner_tmul, ModuleRep.inner_first]
  refine (re_inner_le_norm _ _).trans ?_
  have h₁ : ‖ρ ((M).inner y y)‖ ≤ ‖(show (M).V from y)‖ ^ 2 :=
    (NonUnitalStarAlgHom.norm_apply_le ρ _).trans_eq ((M).inner_norm y)
  refine (mul_le_mul_of_nonneg_left (((ρ ((M).inner y y)).le_opNorm η).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg η))) (norm_nonneg η)).trans_eq ?_
  ring

end Bost.Criterion.Gamma
