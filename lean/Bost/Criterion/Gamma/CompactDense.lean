module

public import Bost.Criterion.Gamma.ProperCompact
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)
  {Y : Type w} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [ProperSMul G Y] (θ : CentralAction D Y)

local notation "B" => D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

local instance compactDenseCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem compactlySupported_dense_c0 :
    Dense {f : C₀(Y,ℂ) | HasCompactSupport f} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hK : IsCompact {y : Y | ε/2 ≤ ‖f y‖} := by
    have h : {y : Y | ‖f y‖ < ε/2} ∈ cocompact Y := by
      exact (Metric.tendsto_nhds.mp (ZeroAtInftyContinuousMapClass.zero_at_infty f) (ε/2)
        (half_pos hε)).mono fun y hy => show ‖f y‖ < ε/2 by
          rwa [dist_zero_right] at hy
    obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp h
    refine hK.of_isClosed_subset (isClosed_le continuous_const (map_continuous f).norm) ?_
    intro y hy
    by_contra hyK
    exact (not_lt.mpr hy) (show ‖f y‖ < ε/2 from hsub hyK)
  obtain ⟨φ, hφ1, _, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact hK
    (isClosed_empty (X := Y)) (disjoint_empty _)
  let φc : Y → ℂ := fun y => (φ y : ℂ)
  have hφcc : Continuous φc := Complex.continuous_ofReal.comp φ.continuous
  let g : C₀(Y,ℂ) :=
    ⟨⟨fun y => φc y * f y, hφcc.mul (map_continuous f)⟩, by
      have h := ZeroAtInftyContinuousMapClass.zero_at_infty f
      refine squeeze_zero_norm (fun y => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h)
      change ‖φc y * f y‖ ≤ ‖f y‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ01 y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ01 y).2⟩
  have hg : HasCompactSupport g := by
    change HasCompactSupport fun y => φc y * f y
    exact (hφc.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero).mul_right
  refine ⟨g, hg, ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_
  change ‖f y - φc y * f y‖ ≤ ε/2
  by_cases hy : ε/2 ≤ ‖f y‖
  · have h : φ y = 1 := hφ1 hy
    simp only [φc, h, Complex.ofReal_one, one_mul, sub_self, norm_zero]
    exact (half_pos hε).le
  · have h : f y - φc y * f y = ((1 - φ y : ℝ) : ℂ) * f y := by
      simp only [φc, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hφ01 y).2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hφ01 y).1])).trans
      (not_le.mp hy).le

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [ContinuousSMul G Y] [ProperSMul G Y] in
include θ in
theorem dense_span_compact_action :
    Dense (Submodule.span ℂ {b : B | ∃ h : C₀(Y,ℂ), HasCompactSupport h ∧ ∃ d, (θ.hom h).fst d = b} :
      Set B) := by
  let S : Set B := {b : B | ∃ h : C₀(Y,ℂ), HasCompactSupport h ∧ ∃ d, (θ.hom h).fst d = b}
  let N : Submodule ℂ B := (Submodule.span ℂ S).topologicalClosure
  have h : {x : B | ∃ f d, (θ.hom f).fst d = x} ⊆ (N : Set B) := by
    rintro _ ⟨f, d, rfl⟩
    have hc : Continuous fun f : C₀(Y,ℂ) => (θ.hom f).fst d := by
      have h₁ : Continuous fun f : C₀(Y,ℂ) => θ.hom f :=
        AddMonoidHomClass.continuous_of_bound θ.hom 1 fun x => by
          rw [one_mul]
          exact NonUnitalStarAlgHom.norm_apply_le θ.hom x
      have h₂ : Continuous fun m : 𝓜(ℂ, B) => m.fst d := by
        refine AddMonoidHomClass.continuous_of_bound
          (AddMonoidHom.mk' (fun m : 𝓜(ℂ, B) => m.fst d) fun _ _ => rfl) ‖d‖ fun m => ?_
        refine (m.fst.le_opNorm d).trans_eq ?_
        rw [DoubleCentralizer.norm_fst, mul_comm]
      exact h₂.comp h₁
    refine (compactlySupported_dense_c0 (Y := Y)).induction
      (P := fun f => (θ.hom f).fst d ∈ N) (fun g hg => ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage hc) f
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, hg, d, rfl⟩)
  have h₁ : (Submodule.span ℂ {x : B | ∃ f d, (θ.hom f).fst d = x} : Set B) ⊆ N :=
    Submodule.span_le.mpr h
  intro x
  have h₂ := θ.nondegenerate x
  exact closure_minimal h₁ (Submodule.isClosed_topologicalClosure _) h₂

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [μ.InnerRegular] [SFinite μ] in
theorem tensorL1_add (u : G → ℂ) (hu : Continuous u) (huc : HasCompactSupport u) (b b' : B) :
    tensorL1 μ D u hu huc (b + b') =
        tensorL1 μ D u hu huc b + tensorL1 μ D u hu huc b' := by
  apply Lp.ext
  filter_upwards [tensorL1_ae μ D u hu huc (b+b'), tensorL1_ae μ D u hu huc b,
    tensorL1_ae μ D u hu huc b', Lp.coeFn_add (tensorL1 μ D u hu huc b)
      (tensorL1 μ D u hu huc b')] with g h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.add_apply, h₂, h₃, smul_add]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [μ.InnerRegular] [SFinite μ] in
theorem tensorL1_smul (u : G → ℂ) (hu : Continuous u) (huc : HasCompactSupport u) (c : ℂ) (b : B) :
    tensorL1 μ D u hu huc (c • b) = c • tensorL1 μ D u hu huc b := by
  apply Lp.ext
  filter_upwards [tensorL1_ae μ D u hu huc (c • b), tensorL1_ae μ D u hu huc b,
    Lp.coeFn_smul c (tensorL1 μ D u hu huc b)] with g h₁ h₂ h₃
  rw [h₁, h₃, Pi.smul_apply, h₂, smul_comm]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [μ.InnerRegular] [SFinite μ] in
theorem continuous_tensorL1 (u : G → ℂ) (hu : Continuous u) (huc : HasCompactSupport u) :
    Continuous fun b : B => tensorL1 μ D u hu huc b := by
  have hui : Integrable u μ := hu.integrable_of_hasCompactSupport huc
  refine (LipschitzWith.of_dist_le_mul (K := (∫ g, ‖u g‖ ∂μ).toNNReal) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, L1.norm_eq_integral_norm,
    Real.coe_toNNReal _ (integral_nonneg fun _ => norm_nonneg _), ← integral_mul_const]
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [tensorL1_ae μ D u hu huc a, tensorL1_ae μ D u hu huc b,
    Lp.coeFn_sub (tensorL1 μ D u hu huc a) (tensorL1 μ D u hu huc b)] with g h₁ h₂ h₃
  rw [h₃, Pi.sub_apply, h₁, h₂, ← smul_sub, norm_smul]

end Bost.Criterion.Gamma.Regular
