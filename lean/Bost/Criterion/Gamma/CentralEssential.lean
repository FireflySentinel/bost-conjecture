module

public import Bost.Criterion.Gamma.LeftEssential
public import Bost.Criterion.Gamma.Action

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
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y] (θ : CentralAction D Y)

local notation "B" => D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem central_approx {K : Set B} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : C₀(Y,ℂ), ∀ a ∈ K, ‖(θ.hom f).fst a - a‖ ≤ δ := by
  let : PartialOrder C₀(Y,ℂ) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C₀(Y,ℂ) := CStarAlgebra.spectralOrderedRing _
  have hA := CStarAlgebra.increasingApproximateUnit C₀(Y,ℂ)
  have hb (f : C₀(Y,ℂ)) (hf : ‖f‖ ≤ 1) (a : B) : ‖(θ.hom f).fst a‖ ≤ ‖a‖ := by
    refine ((θ.hom f).fst.le_opNorm a).trans ?_
    rw [DoubleCentralizer.norm_fst]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((NonUnitalStarAlgHom.norm_apply_le θ.hom f).trans hf)
  have htend (a : B) : Tendsto (fun f => (θ.hom f).fst a) (CStarAlgebra.approximateUnit C₀(Y,ℂ))
      (𝓝 a) := by
    let N : Submodule ℂ B :=
      { carrier := {a | Tendsto (fun f => (θ.hom f).fst a) (CStarAlgebra.approximateUnit C₀(Y,ℂ))
          (𝓝 a)}
        add_mem' := fun ha hb => by
          simpa only [Set.mem_ofPred_eq, map_add] using ha.add hb
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, map_zero]
          exact tendsto_const_nhds
        smul_mem' := fun c a ha => by
          simpa only [Set.mem_ofPred_eq, map_smul] using ha.const_smul c }
    have hN : IsClosed (N : Set B) := by
      refine isClosed_of_closure_subset fun a ha => ?_
      change Tendsto _ _ _
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨b, hbN, hab⟩ := Metric.mem_closure_iff.mp ha (ε/3) (by positivity)
      filter_upwards [(Metric.tendsto_nhds.mp hbN) (ε/3) (by positivity), hA.eventually_norm]
        with f hf hfn
      refine (dist_triangle4 _ ((θ.hom f).fst b) b _).trans_lt ?_
      have h₁ : dist ((θ.hom f).fst a) ((θ.hom f).fst b) ≤ dist a b := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact hb f hfn _
      rw [dist_comm b a]
      linarith
    have hs : Submodule.span ℂ {x | ∃ f d, (θ.hom f).fst d = x} ≤ N := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨h, d, rfl⟩
      have h₁ : Tendsto (fun f : C₀(Y,ℂ) => f * h) (CStarAlgebra.approximateUnit C₀(Y,ℂ)) (𝓝 h) :=
        hA.tendsto_mul_right h
      have h₂ : Continuous fun f : C₀(Y,ℂ) => (θ.hom f).fst d := by
        refine AddMonoidHomClass.continuous_of_bound
          (AddMonoidHom.mk' (fun f : C₀(Y,ℂ) => (θ.hom f).fst d) fun a b => by
            rw [map_add]
            rfl) ‖d‖ fun f => ?_
        refine ((θ.hom f).fst.le_opNorm d).trans ?_
        rw [DoubleCentralizer.norm_fst, mul_comm]
        exact mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le θ.hom f) (norm_nonneg _)
      refine ((h₂.tendsto h).comp h₁).congr fun f => ?_
      change (θ.hom (f * h)).fst d = (θ.hom f).fst ((θ.hom h).fst d)
      rw [map_mul]
      rfl
    exact closure_minimal hs hN (θ.nondegenerate a)
  obtain ⟨t, htK, htf, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded
    (δ/3) (by positivity)
  have h₁ : ∀ᶠ f in CStarAlgebra.approximateUnit C₀(Y,ℂ), ∀ a ∈ t,
      ‖(θ.hom f).fst a - a‖ < δ/3 := by
    rw [htf.eventually_all]
    intro a _
    refine (Metric.tendsto_nhds.mp (htend a) (δ/3) (by positivity)).mono fun f hf => ?_
    rwa [dist_eq_norm] at hf
  have := hA.neBot
  obtain ⟨f, hf, hfn⟩ := (h₁.and hA.eventually_norm).exists
  refine ⟨f, fun a ha => ?_⟩
  obtain ⟨b, hbt, hab⟩ := mem_iUnion₂.mp (hcover ha)
  rw [Metric.mem_ball, dist_eq_norm] at hab
  have he : (θ.hom f).fst a - a =
      (θ.hom f).fst (a-b) + ((θ.hom f).fst b - b) + (b - a) := by
    rw [map_sub]
    abel
  rw [he]
  have h₂ : ‖(θ.hom f).fst (a-b)‖ ≤ δ/3 := (hb f hfn _).trans hab.le
  have h₃ : ‖b - a‖ ≤ δ/3 := by rw [norm_sub_rev]; exact hab.le
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith [hf b hbt]

omit [μ.InnerRegular] [SFinite μ] in
include θ in
theorem dense_span_multiply :
    Dense (Submodule.span ℂ {v : Space μ D | ∃ f S, multiplyOp μ D (θ.hom f) S = v} :
      Set (Space μ D)) := by
  let N := (Submodule.span ℂ
    {v : Space μ D | ∃ f S, multiplyOp μ D (θ.hom f) S = v}).topologicalClosure
  have hN : ∀ (g : G → B) (hg : Continuous g) (hc : HasCompactSupport g),
      columnIn μ D (lpOf μ D g hg hc) ∈ N := by
    intro g hg hc
    let ζ := lpOf μ D g hg hc
    let C := tsupport g
    have hC : IsCompact C := hc
    refine (Submodule.isClosed_topologicalClosure _).closure_subset
      (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    let δ := ε / (Real.sqrt (μ.real C) + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨f, hf⟩ := central_approx D θ (hC.image hg) (half_pos hδ)
    refine ⟨multiplyOp μ D (θ.hom f) (columnIn μ D ζ),
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, _, rfl⟩), ?_⟩
    rw [dist_comm, dist_eq_norm, multiplyOp_columnIn, ← map_sub]
    have hb : ∀ᵐ t ∂μ, ‖(multiply μ D (θ.hom f) ζ - ζ : L2) t‖ ≤ C.indicator (fun _ => δ/2) t := by
      filter_upwards [Lp.coeFn_sub (multiply μ D (θ.hom f) ζ) ζ, multiply_ae μ D (θ.hom f) ζ,
        lpOf_ae μ D g hg hc] with t h₁ h₂ h₃
      rw [h₁, Pi.sub_apply, h₂, h₃]
      by_cases ht : t ∈ C
      swap
      · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht, map_zero, sub_zero,
          norm_zero]
      rw [indicator_of_mem ht]
      exact hf _ ⟨t, ht, rfl⟩
    refine (norm_columnIn_le μ D _).trans_lt
      ((norm_lp_le_of_support μ D hC _ (half_pos hδ).le hb).trans_lt ?_)
    have h : δ * (Real.sqrt (μ.real C) + 1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith [Real.sqrt_nonneg (μ.real C)]
  intro S
  have h : ∀ T : Space μ D, T ∈ N := by
    intro T
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)
      (dense_compactly_supported_columns μ D T)
    rintro _ ⟨g, hg, hc, rfl⟩
    exact hN g hg hc
  exact h S

include θ in
theorem dense_span_central_leftOp :
    Dense (Submodule.span ℂ {v : Space μ D | ∃ f x S,
      multiplyOp μ D (θ.hom f) (leftOp μ D x S) = v} : Set (Space μ D)) := by
  let N := (Submodule.span ℂ {v : Space μ D | ∃ f x S,
    multiplyOp μ D (θ.hom f) (leftOp μ D x S) = v}).topologicalClosure
  have h₁ (f : C₀(Y,ℂ)) (S : Space μ D) : multiplyOp μ D (θ.hom f) S ∈ N := by
    have hs : Submodule.span ℂ {v : Space μ D | ∃ x T, leftOp μ D x T = v} ≤
        N.comap (multiplyOp μ D (θ.hom f) : Space μ D →ₗ[ℂ] Space μ D) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, T, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, x, T, rfl⟩)
    exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage
      (multiplyOp μ D (θ.hom f)).continuous) (dense_span_leftOp μ D S)
  have h₂ : Submodule.span ℂ {v : Space μ D | ∃ f S, multiplyOp μ D (θ.hom f) S = v} ≤ N := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, S, rfl⟩
    exact h₁ f S
  intro S
  exact closure_minimal h₂ (Submodule.isClosed_topologicalClosure _) (dense_span_multiply μ D θ S)

end Bost.Criterion.Gamma.Regular
