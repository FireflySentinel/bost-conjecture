module

public import Bost.KK.External.TensorObject
public import Bost.KK.Descent.SourceClass
public import Bost.Analytic.HilbertModuleCompact
public import Bost.Analytic.KasparovCycle
public import Bost.Amenable.HigsonKasparovCutoffFunction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.GammaLift

open KK Analytic Statement Bost.Amenable.HigsonKasparov.ProperExtension

universe u v

theorem integral_mem_closedSubmodule {X F : Type*} [MeasurableSpace X] (ν : Measure X)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (K : Submodule ℂ F)
    (hK : IsClosed (K : Set F)) (φ : X → F) (hφ : Integrable φ ν) (h : ∀ x, φ x ∈ K) :
    ∫ x, φ x ∂ν ∈ K := by
  have : IsClosed (K : Set F) := hK
  refine (Submodule.Quotient.mk_eq_zero K).mp ?_
  change K.mkQL (∫ x, φ x ∂ν) = 0
  rw [← K.mkQL.integral_comp_comm hφ]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun x =>
    (Submodule.Quotient.mk_eq_zero K).mpr (h x))

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
  {A : Obj.{u} ℂ G} (c : (Obj.unit : Obj.{u} ℂ G).Cycle A)

structure Weight where
  function : C(Y, ℝ)
  nonneg (y) : 0 ≤ function y
  proper (K : Set Y) : IsCompact K → ∃ L : Set Y, IsCompact L ∧
    ∀ (g : G), ∀ x ∈ K, function (g • x) ≠ 0 → g • x ∈ L
  integral (y) : ∫ g, function (g⁻¹ • y) ∂μ = 1

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] in
theorem exists_weight [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] :
    Nonempty (Weight (Y := Y) μ) := by
  obtain ⟨b, h0, hp, h1⟩ := exists_properCutoff (X := Y) μ
  exact ⟨⟨b, h0, hp, h1⟩⟩

variable (κ : Weight (Y := Y) μ)

omit [BorelSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsHaarMeasure μ]
  [ContinuousSMul G Y] in
theorem exists_weight_support (K : Set Y) (hK : IsCompact K) : ∃ S : Set G, IsCompact S ∧
    ∀ y ∈ K, ∀ g ∉ S, κ.function (g⁻¹ • y) = 0 := by
  obtain ⟨L, hL, h⟩ := κ.proper K hK
  refine ⟨_, isCompact_inverse_transporter (G := G) hK hL, fun y hy g hg => ?_⟩
  by_contra hne
  exact hg ⟨y, hy, h g⁻¹ y hy hne⟩

local notation "E" => c.E.hilbert.V

def unitOne : (Obj.unit : Obj.{u} ℂ G).alg.carrier := ULift.up (1 : ℂ)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem representation_one (hess : Essential c) :
    c.representation (unitOne : (Obj.unit : Obj.{u} ℂ G).alg.carrier) = 1 := by
  have h : Set.EqOn (c.representation (unitOne : (Obj.unit : Obj.{u} ℂ G).alg.carrier))
      (ContinuousLinearMap.id ℂ E) (Submodule.span ℂ
        (Set.range fun p : (Obj.unit : Obj.{u} ℂ G).alg.carrier × E =>
          c.representation p.1 p.2) : Set E) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, ξ⟩, rfl⟩ := hx
      change c.representation unitOne (c.representation a ξ) = c.representation a ξ
      rw [← mul_apply_eq_comp, ← map_mul]
      have ha : (unitOne : (Obj.unit : Obj.{u} ℂ G).alg.carrier) * a = a :=
        one_mul (M := ULift.{u} ℂ) a
      rw [ha]
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul r x _ hx => rw [map_smul, map_smul, hx]
  exact ContinuousLinearMap.ext fun x =>
    congrFun (Continuous.ext_on hess (c.representation unitOne).continuous
      (ContinuousLinearMap.id ℂ E).continuous h) x

def defect (g : G) : E →L[ℂ] E := c.E.translateMap g c.operator.val - c.operator.val

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem continuous_defect (hess : Essential c) : Continuous (defect c) := by
  have h := c.continuous_equivariance_defect (unitOne : (Obj.unit : Obj.{u} ℂ G).alg.carrier)
  rw [representation_one c hess] at h
  change Continuous fun g => c.E.translateMap g c.operator.val - c.operator.val
  simpa only [mul_one] using h

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem defect_mem_compact (hess : Essential c) (g : G) :
    defect c g ∈ c.E.hilbert.compactOperators := by
  have h := c.compact_equivariance g (unitOne : (Obj.unit : Obj.{u} ℂ G).alg.carrier)
  rw [representation_one c hess, mul_one] at h
  exact h

def averagedDefect (y : Y) : E →L[ℂ] E := ∫ g, (κ.function (g⁻¹ • y) : ℂ) • defect c g ∂μ

def averaged (y : Y) : E →L[ℂ] E := c.operator.val + averagedDefect μ c κ y

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem integrable_averagedDefect (hess : Essential c) (y : Y) :
    Integrable (fun g => (κ.function (g⁻¹ • y) : ℂ) • defect c g) μ := by
  obtain ⟨S, hS, hz⟩ := exists_weight_support μ κ {y} isCompact_singleton
  have hc : Continuous fun g : G => (κ.function (g⁻¹ • y) : ℂ) • defect c g :=
    (Complex.continuous_ofReal.comp (κ.function.continuous.comp
      (continuous_inv.smul continuous_const))).smul (continuous_defect c hess)
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hS fun g hg => ?_)
  rw [hz y (mem_singleton y) g hg, Complex.ofReal_zero, zero_smul]

omit [T2Space G] in
theorem continuous_averagedDefect (hess : Essential c) : Continuous (averagedDefect μ c κ) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  obtain ⟨V, hV, hyV⟩ := exists_compact_mem_nhds y₀
  obtain ⟨S, hS, hz⟩ := exists_weight_support μ κ V hV
  have hc : Continuous fun p : Y × G => (κ.function (p.2⁻¹ • p.1) : ℂ) • defect c p.2 :=
    (Complex.continuous_ofReal.comp (κ.function.continuous.comp
      (continuous_snd.inv.smul continuous_fst))).smul
        ((continuous_defect c hess).comp continuous_snd)
  have he : Continuous fun y => ∫ g in S, (κ.function (g⁻¹ • y) : ℂ) • defect c g ∂μ :=
    continuous_parametric_integral_of_continuous
      (f := fun (y : Y) (g : G) => (κ.function (g⁻¹ • y) : ℂ) • defect c g) hc hS
  refine he.continuousAt.congr ?_
  filter_upwards [hyV] with y hy
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_
  rw [hz y hy g hg, Complex.ofReal_zero, zero_smul]

omit [T2Space G] in
theorem continuous_averaged (hess : Essential c) : Continuous (averaged μ c κ) :=
  continuous_const.add (continuous_averagedDefect μ c κ hess)

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem averagedDefect_mem_compact (hess : Essential c) (y : Y) :
    averagedDefect μ c κ y ∈ c.E.hilbert.compactOperators :=
  integral_mem_closedSubmodule μ c.E.hilbert.compactOperators
    c.E.hilbert.isClosed_compactOperators _ (integrable_averagedDefect μ c κ hess y)
    fun g => c.E.hilbert.compactOperators.smul_mem _ (defect_mem_compact c hess g)

end Bost.Criterion.GammaLift
