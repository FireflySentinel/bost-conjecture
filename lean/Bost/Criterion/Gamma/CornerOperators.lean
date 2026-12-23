module

public import Bost.Criterion.Gamma.ColumnRepComplete
public import Bost.Criterion.Gamma.Equivariant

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

local notation "N" => ModuleRep.total (Regular.coeffModule μ D)

local notation "σ" => ModuleRep.operator (Regular.coeffModule μ D) (essentialHilbert D)
  (essentialCoefficient D)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem operator_second (T : (N).adjointable) (z : H) (W : H →L[ℂ]
      ModuleRep.space (Regular.coeffModule μ D) (essentialHilbert D) (essentialCoefficient D))
    (h : ∀ (d : B) (η : H), σ T (ModuleRep.tmul M H ρ (ModuleRep.second M d) η) = W (ρ d η)) :
    σ T (secondIsometry μ D z) = W z := by
  refine (denseRange_secondSource D).induction_on
    (p := fun z => σ T (secondIsometry μ D z) = W z) z
    (isClosed_eq ((σ T).continuous.comp (secondIsometry μ D).continuous) W.continuous) fun a => ?_
  induction a using TensorProduct.inductionOn with
  | tmul d η =>
    rw [secondIsometry_source, secondTarget_tmul]
    exact h d η
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem operator_first_zero (T : (N).adjointable) (y : Lp H 2 μ)
    (h : ∀ (ζ : Lp B 2 μ) (η : H),
      σ T (ModuleRep.tmul M H ρ (ModuleRep.first M (moduleColumn μ D ζ)) η) = 0) :
    σ T (firstIsometry μ D y) = 0 := by
  refine (denseRange_firstSource μ D).induction_on
    (p := fun y => σ T (firstIsometry μ D y) = 0) y
    (isClosed_eq ((σ T).continuous.comp (firstIsometry μ D).continuous) continuous_const) fun a => ?_
  induction a using TensorProduct.inductionOn with
  | tmul ζ η =>
    rw [firstIsometry_source, firstTarget_tmul]
    exact h ζ η
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem diagonal_second (S : (M).V → (M).V) (hS : S 0 = 0) (T : (N).adjointable)
    (hT : ∀ x, T.val x = ModuleRep.first M (S x.1)) (z : H) :
    σ T (secondIsometry μ D z) = 0 := by
  refine operator_second μ D T z 0 fun d η => ?_
  have h : T.val (ModuleRep.second M d) = 0 :=
    (hT (ModuleRep.second M d)).trans
      ((congrArg (ModuleRep.first M) hS).trans (map_zero (ModuleRep.first M)))
  rw [ModuleRep.operator_tmul, h, map_zero, LinearMap.zero_apply, _root_.zero_apply]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem diagonal_first (S : (M).V → (M).V) (T : (N).adjointable)
    (hT : ∀ x, T.val x = ModuleRep.first M (S x.1)) (ζ ζ' : Lp B 2 μ) (η : H)
    (hζ : S (moduleColumn μ D ζ) = moduleColumn μ D ζ') :
    σ T (firstIsometry μ D (columnValue μ D η ζ)) = firstIsometry μ D (columnValue μ D η ζ') := by
  have h : T.val (ModuleRep.first M (moduleColumn μ D ζ)) =
      ModuleRep.first M (moduleColumn μ D ζ') :=
    (hT (ModuleRep.first M (moduleColumn μ D ζ))).trans (congrArg (ModuleRep.first M) hζ)
  rw [firstIsometry_value, firstIsometry_value, ModuleRep.operator_tmul, h]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem corner_second (d : B) (T : (N).adjointable)
    (hT : ∀ x, T.val x = ModuleRep.second M (d * (show B from x.2))) (z : H) :
    σ T (secondIsometry μ D z) = secondIsometry μ D (ρ d z) := by
  refine operator_second μ D T z ((secondIsometry μ D).comp (ρ d)) fun d' η => ?_
  have h : T.val (ModuleRep.second M d') = ModuleRep.second M (d * d') := hT _
  rw [ModuleRep.operator_tmul, h, ← secondIsometry_value, map_mul]
  rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem corner_first (d : B) (T : (N).adjointable)
    (hT : ∀ x, T.val x = ModuleRep.second M (d * (show B from x.2))) (y : Lp H 2 μ) :
    σ T (firstIsometry μ D y) = 0 := by
  refine operator_first_zero μ D T y fun ζ η => ?_
  have h : T.val (ModuleRep.first M (moduleColumn μ D ζ)) = 0 := by
    refine (hT _).trans ?_
    change ModuleRep.second M (d * 0) = 0
    rw [mul_zero, map_zero]
  rw [ModuleRep.operator_tmul, h, map_zero, LinearMap.zero_apply]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem moduleColumn_right (d : B) (ξ : Lp B 2 μ) :
    (M).right d (moduleColumn μ D ξ) = moduleColumn μ D (Regular.rightCoeff μ D d ξ) :=
  Regular.columnIn_right μ D d ξ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem columnValue_right (d : B) (ξ : Lp B 2 μ) (η : H) :
    columnValue μ D η (Regular.rightCoeff μ D d ξ) = columnValue μ D (ρ d η) ξ := by
  refine Lp.ext ?_
  filter_upwards [columnValue_ae μ D η (Regular.rightCoeff μ D d ξ),
    Regular.rightCoeff_ae μ D d ξ, columnValue_ae μ D (ρ d η) ξ] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, map_mul, mul_apply_eq_comp]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem vector_second (ξ : Lp B 2 μ) (T : (N).adjointable)
    (hT : ∀ x, T.val x =
      ModuleRep.first M ((M).right (show B from x.2) (moduleColumn μ D ξ))) (z : H) :
    σ T (secondIsometry μ D z) = firstIsometry μ D (columnValue μ D z ξ) := by
  have hc : Continuous fun z : H => columnValue μ D z ξ := by
    have h : LipschitzWith ‖ξ‖₊ fun z : H => columnValue μ D z ξ := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      have hsub : columnValue μ D a ξ - columnValue μ D b ξ = columnValue μ D (a - b) ξ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub (columnValue μ D a ξ) (columnValue μ D b ξ),
          columnValue_ae μ D a ξ, columnValue_ae μ D b ξ, columnValue_ae μ D (a - b) ξ]
          with t h₁ h₂ h₃ h₄
        rw [h₁, Pi.sub_apply, h₂, h₃, h₄, map_sub]
      rw [dist_eq_norm, dist_eq_norm, hsub, coe_nnnorm, mul_comm]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [columnValue_ae μ D (a - b) ξ] with t ht
      rw [ht, mul_comm ‖a - b‖]
      exact ((ρ (ξ t)).le_opNorm (a - b)).trans
        (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le ρ _) (norm_nonneg _))
    exact h.continuous
  refine (denseRange_secondSource D).induction_on
    (p := fun z => σ T (secondIsometry μ D z) = firstIsometry μ D (columnValue μ D z ξ)) z
    (isClosed_eq ((σ T).continuous.comp (secondIsometry μ D).continuous)
      ((firstIsometry μ D).continuous.comp hc)) fun a => ?_
  induction a using TensorProduct.inductionOn with
  | tmul d η =>
    have h : T.val (ModuleRep.second M d) =
        ModuleRep.first M (moduleColumn μ D (Regular.rightCoeff μ D d ξ)) :=
      (hT (ModuleRep.second M d)).trans
        (congrArg (ModuleRep.first M) (moduleColumn_right μ D d ξ))
    rw [secondIsometry_source, secondTarget_tmul, ModuleRep.operator_tmul, h,
      ← firstIsometry_value, columnValue_right]
    rfl
  | add x y hx hy =>
    have hadd : columnValue μ D (secondSource D (x + y)) ξ =
        columnValue μ D (secondSource D x) ξ + columnValue μ D (secondSource D y) ξ := by
      refine Lp.ext ?_
      filter_upwards [columnValue_ae μ D (secondSource D (x + y)) ξ,
        columnValue_ae μ D (secondSource D x) ξ, columnValue_ae μ D (secondSource D y) ξ,
        Lp.coeFn_add (columnValue μ D (secondSource D x) ξ)
          (columnValue μ D (secondSource D y) ξ)] with t h₁ h₂ h₃ h₄
      rw [h₁, h₄, Pi.add_apply, h₂, h₃, map_add, map_add]
    rw [hadd, map_add (secondSource D), map_add (secondIsometry μ D), map_add (σ T),
      map_add (firstIsometry μ D), hx, hy]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem vector_first (ξ : Lp B 2 μ) (T : (N).adjointable)
    (hT : ∀ x, T.val x =
      ModuleRep.first M ((M).right (show B from x.2) (moduleColumn μ D ξ))) (y : Lp H 2 μ) :
    σ T (firstIsometry μ D y) = 0 := by
  refine operator_first_zero μ D T y fun ζ η => ?_
  have h : T.val (ModuleRep.first M (moduleColumn μ D ζ)) = 0 := by
    refine (hT _).trans ?_
    change ModuleRep.first M ((M).right 0 (moduleColumn μ D ξ)) = 0
    rw [map_zero, _root_.zero_apply, map_zero]
  rw [ModuleRep.operator_tmul, h, map_zero, LinearMap.zero_apply]

end Bost.Criterion.Gamma
