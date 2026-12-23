module

public import Bost.Criterion.Gamma.DescentCycle
public import Bost.Criterion.Gamma.LeftEssential
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace Filter ContinuousLinearMap Set
open scoped ENNReal ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.External Haar OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

local instance descentEssentialCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

attribute [local irreducible] reducedTrivialObj

def indicatorCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set G}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : E →L[ℂ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := indicatorConstLp 2 hs hμs
      map_add' := fun _ _ => (indicatorConstLp_add).symm
      map_smul' := fun c a => by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := c • a),
          indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := a),
          Lp.coeFn_smul c (indicatorConstLp 2 hs hμs a)] with t h₁ h₂ h₃
        rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂]
        by_cases ht : t ∈ s
        · rw [indicator_of_mem ht, indicator_of_mem ht]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero] }
    (μ.real s ^ (1 / (2:ℝ≥0∞).toReal)) (fun a =>
      (norm_indicatorConstLp_le (p := 2) (hs := hs) (hμs := hμs) (c := a)).trans_eq (mul_comm _ _))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular]
    [SFinite μ] in
theorem indicatorCLM_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set G}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (a : E) :
    (indicatorCLM μ hs hμs a : G → E) =ᵐ[μ] s.indicator fun _ => a :=
  indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := a)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular]
    [SFinite μ] in
theorem lp_two_induction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : Lp E 2 μ → Prop) (hc : IsClosed {ξ | p ξ}) (ha : ∀ ξ η, p ξ → p η → p (ξ+η))
    (hi : ∀ (s : Set G) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (a : E), p (indicatorCLM μ hs hμs a))
    (ξ : Lp E 2 μ) : p ξ := by
  have : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine Lp.induction (p := 2) (by norm_num) (motive := p) (fun c s hs hμs => ?_)
    (fun f g hf hg _ h₁ h₂ => ha _ _ h₁ h₂) hc ξ
  rw [Lp.simpleFunc.coe_indicatorConst]
  exact hi s hs hμs.ne c

theorem essential_descentCycle : Essential (descentCycle μ D Y θ) := by
  let N : Submodule ℂ (Space μ D) := (Submodule.span ℂ (Set.range fun p :
    ((spaceObj ℂ Y).tensor (reducedTrivialObj μ G D)).alg.carrier × Space μ D =>
      (show Space μ D from (descentCycle μ D Y θ).representation p.1 p.2))).topologicalClosure
  have hN : IsClosed (N : Set (Space μ D)) := Submodule.isClosed_topologicalClosure _
  have h₁ (h : C₀(Y,ℂ)) (z : reducedCarrier μ D) (x : Space μ D) :
      multiplyOp μ D (θ.hom h) (leftOp μ D z x) ∈ N :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨(External.shrinkUp (minimalElementary h (toTrivial μ D z)), x), descentCycle_elementary μ D Y θ h z x⟩)
  have h₂ (h : C₀(Y,ℂ)) (w : Space μ D) : multiplyOp μ D (θ.hom h) w ∈ N := by
    have hle : Submodule.span ℂ {v : Space μ D | ∃ x S, leftOp μ D x S = v} ≤
        N.comap (multiplyOp μ D (θ.hom h)).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨z, x, rfl⟩
      exact h₁ h z x
    exact closure_minimal (SetLike.coe_subset_coe.mpr hle)
      (hN.preimage (multiplyOp μ D (θ.hom h)).continuous) (dense_span_leftOp μ D w)
  have h₃ (s : Set G) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (d : D.alg.carrier) :
      columnIn μ D (indicatorCLM μ hs hμs d) ∈ N := by
    let L : D.alg.carrier →L[ℂ] Space μ D := (columnIn μ D).comp (indicatorCLM μ hs hμs)
    have hle : Submodule.span ℂ {x : D.alg.carrier | ∃ f d, (θ.hom f).fst d = x} ≤
        N.comap L.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨f, e, rfl⟩
      change columnIn μ D (indicatorCLM μ hs hμs ((θ.hom f).fst e)) ∈ N
      have he : columnIn μ D (indicatorCLM μ hs hμs ((θ.hom f).fst e)) =
          multiplyOp μ D (θ.hom f) (columnIn μ D (indicatorCLM μ hs hμs e)) := by
        rw [multiplyOp_columnIn]
        refine congrArg (columnIn μ D) (Lp.ext ?_)
        filter_upwards [indicatorCLM_ae μ hs hμs ((θ.hom f).fst e),
          multiply_ae μ D (θ.hom f) (indicatorCLM μ hs hμs e),
          indicatorCLM_ae μ hs hμs e] with t h₄ h₅ h₆
        rw [h₄, h₅, h₆]
        by_cases ht : t ∈ s
        · rw [indicator_of_mem ht, indicator_of_mem ht]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, map_zero]
      rw [he]
      exact h₂ f _
    exact closure_minimal (SetLike.coe_subset_coe.mpr hle) (hN.preimage L.continuous)
      (θ.nondegenerate d)
  have h₄ (ξ : Lp D.alg.carrier 2 μ) : columnIn μ D ξ ∈ N := by
    refine lp_two_induction μ (fun ξ => columnIn μ D ξ ∈ N) (hN.preimage (columnIn μ D).continuous)
      (fun ξ η hξ hη => ?_) h₃ ξ
    rw [map_add]
    exact N.add_mem hξ hη
  intro y
  exact isClosed_property (p := fun y : Space μ D => y ∈ N) (denseRange_columnIn μ D) hN h₄ y

end Bost.Criterion.Gamma.Regular
