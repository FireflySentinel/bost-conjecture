module

public import Bost.Criterion.Gamma.ModuleRep
public import Bost.Criterion.Gamma.EssentialRep
public import Bost.Criterion.Gamma.Crossed
public import Mathlib.Analysis.Normed.Operator.Extend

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

def essentialHilbert : ComplexHilbert.{u} where
  Carrier := essentialSpace (faithfulCoefficientRepresentation B)

local notation "H" => essentialHilbert D

def essentialCoefficient : B →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  essentialRep (faithfulCoefficientRepresentation B)

local notation "ρ" => essentialCoefficient D

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem essentialCoefficient_injective : Function.Injective ρ :=
  essentialRep_injective _ (faithfulCoefficientRepresentation_injective B)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem essentialCoefficient_dense :
    Dense (Submodule.span ℂ {x | ∃ d h, ρ d h = x} : Set H) :=
  essentialRep_dense _

def essentialCLM : B →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := ρ
      map_add' := map_add ρ
      map_smul' := map_smul ρ }
    1 fun d => (NonUnitalStarAlgHom.norm_apply_le ρ d).trans (one_mul _).ge

def columnValue (η : H) : Lp B 2 μ →L[ℂ] Lp H 2 μ :=
  ((ContinuousLinearMap.apply ℂ H η).comp (essentialCLM D)).compLpL 2 μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem columnValue_ae (η : H) (ζ : Lp B 2 μ) :
    (columnValue μ D η ζ : G → H) =ᵐ[μ] fun t => ρ (ζ t) η :=
  ((ContinuousLinearMap.apply ℂ H η).comp (essentialCLM D)).coeFn_compLpL ζ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem inner_columnValue (η η' : H) (ζ ζ' : Lp B 2 μ) :
    ⟪columnValue μ D η ζ, columnValue μ D η' ζ'⟫_ℂ =
      ⟪η, ρ (∫ t, star (ζ t) * ζ' t ∂μ) η'⟫_ℂ := by
  have hi := Regular.pairing_integrable μ D ζ ζ'
  have h : ρ (∫ t, star (ζ t) * ζ' t ∂μ) η' = ∫ t, ρ (star (ζ t) * ζ' t) η' ∂μ :=
    (((ContinuousLinearMap.apply ℂ H η').comp (essentialCLM D)).integral_comp_comm hi).symm
  have hi' : Integrable (fun t => ρ (star (ζ t) * ζ' t) η') μ :=
    ((ContinuousLinearMap.apply ℂ H η').comp (essentialCLM D)).integrable_comp hi
  rw [h, ← integral_inner hi', L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [columnValue_ae μ D η ζ, columnValue_ae μ D η' ζ'] with t h₁ h₂
  rw [h₁, h₂, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    adjoint_inner_right]

local notation "M" => Regular.coeffModule μ D

local notation "K₀" => ModuleRep.space (Regular.coeffModule μ D) (essentialHilbert D)
  (essentialCoefficient D)

def moduleColumn : Lp B 2 μ →L[ℂ] (M).V := Regular.columnIn μ D

def firstSource : Lp B 2 μ ⊗[ℂ] H →ₗ[ℂ] Lp H 2 μ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun ζ η => columnValue μ D η ζ)
    (fun ζ ζ' η => map_add _ _ _) (fun c ζ η => map_smul _ _ _)
    (fun ζ η η' => by
      refine Lp.ext ?_
      filter_upwards [columnValue_ae μ D (η + η') ζ, columnValue_ae μ D η ζ,
        columnValue_ae μ D η' ζ, Lp.coeFn_add (columnValue μ D η ζ) (columnValue μ D η' ζ)]
        with t h₁ h₂ h₃ h₄
      rw [h₁, h₄, Pi.add_apply, h₂, h₃, map_add])
    (fun c ζ η => by
      refine Lp.ext ?_
      filter_upwards [columnValue_ae μ D (c • η) ζ, columnValue_ae μ D η ζ,
        Lp.coeFn_smul c (columnValue μ D η ζ)] with t h₁ h₂ h₃
      rw [h₁, h₃, Pi.smul_apply, h₂, map_smul]))

def firstTarget : Lp B 2 μ ⊗[ℂ] H →ₗ[ℂ] K₀ :=
  TensorProduct.lift ((ModuleRep.tmul M H ρ).comp
    ((ModuleRep.first M).comp (moduleColumn μ D : Lp B 2 μ →ₗ[ℂ] (M).V)))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem firstSource_tmul (ζ : Lp B 2 μ) (η : H) :
    firstSource μ D (ζ ⊗ₜ η) = columnValue μ D η ζ := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem firstTarget_tmul (ζ : Lp B 2 μ) (η : H) :
    firstTarget μ D (ζ ⊗ₜ η) =
      ModuleRep.tmul M H ρ (ModuleRep.first M (moduleColumn μ D ζ)) η := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem inner_firstTarget (a b : Lp B 2 μ ⊗[ℂ] H) :
    ⟪firstTarget μ D a, firstTarget μ D b⟫_ℂ = ⟪firstSource μ D a, firstSource μ D b⟫_ℂ := by
  induction a using TensorProduct.inductionOn with
  | tmul ζ η =>
    induction b using TensorProduct.inductionOn with
    | tmul ζ' η' =>
      rw [firstTarget_tmul, firstTarget_tmul, firstSource_tmul, firstSource_tmul,
        ModuleRep.inner_tmul, ModuleRep.inner_first, inner_columnValue]
      change ⟪η, ρ (Regular.pair μ D (Regular.columnIn μ D ζ) (Regular.columnIn μ D ζ')) η'⟫_ℂ = _
      rw [Regular.pair_columnIn]
    | add x y hx hy => rw [map_add, map_add, inner_add_right, inner_add_right, hx, hy]
  | add x y hx hy => rw [map_add, map_add, inner_add_left, inner_add_left, hx, hy]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem norm_firstTarget (a : Lp B 2 μ ⊗[ℂ] H) : ‖firstTarget μ D a‖ = ‖firstSource μ D a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_firstTarget]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem denseRange_firstSource : DenseRange (firstSource μ D) := by
  let T := (LinearMap.range (firstSource μ D)).topologicalClosure
  have hT : IsClosed (T : Set (Lp H 2 μ)) := Submodule.isClosed_topologicalClosure _
  have h (f : Lp H 2 μ) : f ∈ T := by
    refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (fun f => f ∈ T) ?_ ?_ hT f
    · intro c s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst]
      let e : H →L[ℂ] Lp H 2 μ := LinearMap.mkContinuous
        { toFun := fun c => indicatorConstLp 2 hs hμs.ne c
          map_add' := fun a b => indicatorConstLp_add.symm
          map_smul' := fun r a => by
            refine Lp.ext ?_
            filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := r • a),
              indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := a),
              Lp.coeFn_smul r (indicatorConstLp 2 hs hμs.ne a)] with t h₁ h₂ h₃
            rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂]
            exact indicator_const_smul_apply s r (fun _ => a) t }
        (μ.real s ^ (1 / (2 : ℝ≥0∞).toReal)) fun c => by
          change ‖indicatorConstLp 2 hs hμs.ne c‖ ≤ _
          rw [mul_comm]
          exact (norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top).le
      have hc : (Submodule.span ℂ {x | ∃ d h, ρ d h = x} : Set H) ⊆ e ⁻¹' (T : Set (Lp H 2 μ)) := by
        change Submodule.span ℂ {x | ∃ d h, ρ d h = x} ≤ T.comap (e : H →ₗ[ℂ] Lp H 2 μ)
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨d, η, rfl⟩
        refine Submodule.le_topologicalClosure _
          ⟨indicatorConstLp 2 hs hμs.ne d ⊗ₜ η, ?_⟩
        rw [firstSource_tmul]
        refine Lp.ext ?_
        filter_upwards [columnValue_ae μ D η (indicatorConstLp 2 hs hμs.ne d),
          indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := d),
          indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := ρ d η)] with t h₁ h₂ h₃
        change columnValue μ D η (indicatorConstLp 2 hs hμs.ne d) t =
          indicatorConstLp 2 hs hμs.ne (ρ d η) t
        rw [h₁, h₂, h₃]
        by_cases ht : t ∈ s
        · rw [indicator_of_mem ht, indicator_of_mem ht]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, map_zero, _root_.zero_apply]
      exact closure_minimal hc (hT.preimage e.continuous) (essentialCoefficient_dense D c)
    · exact fun _ _ _ _ _ ha hb => add_mem ha hb
  intro f
  exact h f

def firstIsometry : Lp H 2 μ →L[ℂ] K₀ := (firstTarget μ D).extendOfNorm (firstSource μ D)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem firstIsometry_source (a : Lp B 2 μ ⊗[ℂ] H) :
    firstIsometry μ D (firstSource μ D a) = firstTarget μ D a :=
  LinearMap.extendOfNorm_eq (denseRange_firstSource μ D)
    ⟨1, fun x => (norm_firstTarget μ D x).le.trans (one_mul _).ge⟩ a

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem firstIsometry_value (ζ : Lp B 2 μ) (η : H) :
    firstIsometry μ D (columnValue μ D η ζ) =
      ModuleRep.tmul M H ρ (ModuleRep.first M (moduleColumn μ D ζ)) η :=
  firstIsometry_source μ D (ζ ⊗ₜ η)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem norm_firstIsometry (y : Lp H 2 μ) : ‖firstIsometry μ D y‖ = ‖y‖ := by
  refine (denseRange_firstSource μ D).induction_on
    (p := fun y => ‖firstIsometry μ D y‖ = ‖y‖) y
    (isClosed_eq (firstIsometry μ D).continuous.norm continuous_norm) fun a => ?_
  rw [firstIsometry_source, norm_firstTarget]

end Bost.Criterion.Gamma
