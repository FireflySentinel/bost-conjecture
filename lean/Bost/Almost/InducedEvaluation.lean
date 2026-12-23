module

public import Bost.Almost.InducedAverage
public import Bost.Analytic.BanachApproximateSurjection

@[expose] public section

noncomputable section
open scoped Pointwise BoundedContinuousFunction ZeroAtInfty
open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (J : Subgroup G) {B : Type*} [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ J B}
  (E : EquivariantHilbertModule β)

def inducedSectionNorm (v : InducedSections J E) : C₀(G ⧸ J,ℝ) where
  toFun := Quotient.lift (fun g => ‖v.val g‖) fun g h he => by
    let j : J := ⟨g⁻¹*h,QuotientGroup.eq.1 (Quotient.sound he)⟩
    have hh : h = g*(j:G) := (mul_inv_cancel_left g h).symm
    rw [hh,inducedSection_apply_mul J E,LinearIsometryEquiv.norm_map]
  continuous_toFun := (QuotientGroup.isQuotientMap_mk J).continuous_iff.mpr v.val.continuous.norm
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨K,hK,h⟩ := inducedSection_vanishes J E v ε hε
    filter_upwards [hK.compl_mem_cocompact] with q hq
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    change |‖v.val g‖-0| < ε
    rw [sub_zero,abs_of_nonneg (norm_nonneg _)]
    exact h g hq

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
omit [IsTopologicalGroup G] in
@[simp] theorem inducedSectionNorm_apply (v : InducedSections J E) (g : G) : inducedSectionNorm J E v (QuotientGroup.mk g) = ‖v.val g‖ := rfl

def inducedScalarCutoff (φ : C(G ⧸ J,ℝ)) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1) (v : InducedSections J E) : InducedSections J E := by
  let u : G →ᵇ E.hilbert.V := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g => ((φ (QuotientGroup.mk g):ℝ):ℂ) • v.val g)
    ((Complex.continuous_ofReal.comp (φ.continuous.comp QuotientGroup.continuous_mk)).smul v.val.continuous)
    ‖v‖ (fun g => by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hφ _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ _).2).trans (inducedSection_norm_apply_le J E v g))
  refine ⟨u,⟨fun g k => ?_,(inducedSection_vanishes J E v).mono (fun g => ?_)⟩⟩
  · change ((φ (QuotientGroup.mk (g*k)):ℝ):ℂ) • v.val (g*k) = E.act k⁻¹ (((φ (QuotientGroup.mk g):ℝ):ℂ) • v.val g)
    rw [QuotientGroup.mk_mul_of_mem g k.property,inducedSection_apply_mul J E,map_smul]
  · change ‖((φ (QuotientGroup.mk g):ℝ):ℂ) • v.val g‖ ≤ ‖v.val g‖
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hφ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ _).2

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
omit [IsTopologicalGroup G] in
@[simp] theorem inducedScalarCutoff_apply (φ : C(G ⧸ J,ℝ)) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1) (v : InducedSections J E) (g : G) :
    (inducedScalarCutoff J E φ hφ v).val g = ((φ (QuotientGroup.mk g):ℝ):ℂ) • v.val g := rfl

def inducedSectionEval (g : G) : InducedSections J E →L[ℂ] E.hilbert.V :=
  (BoundedContinuousFunction.evalCLM ℂ g).comp (inducedSections J E).subtypeL

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
@[simp] theorem inducedSectionEval_apply (g : G) (v : InducedSections J E) : inducedSectionEval J E g v = v.val g := rfl

variable [MeasurableSpace J] [BorelSpace J] [E.StronglyContinuous]
  (μ : Measure J) [IsHaarMeasure μ] (hJ : IsClosed (J : Set G))

include μ hJ in
theorem inducedSectionEval_approx (a : E.hilbert.V) : ∃ v : InducedSections J E,
    ‖a-inducedSectionEval J E 1 v‖ ≤ (1/2:ℝ)*‖a‖ ∧ ‖v‖ ≤ 2*‖a‖ := by
  by_cases ha : a = 0
  · subst a; exact ⟨0,by simp⟩
  have hn := norm_pos_iff.mpr ha
  obtain ⟨f,hf,hclose⟩ := exists_closedSectionAverage_base_close E μ hJ a (ε := ‖a‖/4) (by positivity)
  let v := inducedAverageSection E μ hJ f hf
  have hclose' : ‖v.val 1-a‖ < ‖a‖/4 := hclose
  let U : Set (G ⧸ J) := {q | inducedSectionNorm J E v q < 2*‖a‖}
  have hU : IsOpen U := isOpen_lt (inducedSectionNorm J E v).continuous continuous_const
  have h1 : (QuotientGroup.mk (1:G):G ⧸ J) ∈ U := by
    change ‖v.val 1‖ < 2*‖a‖
    linarith [norm_le_norm_sub_add (v.val 1) a]
  let : IsClosed (J : Set G) := hJ
  obtain ⟨φ,hφ1,hφ0,hφK,hφ⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (QuotientGroup.mk (1:G):G ⧸ J))) hU.isClosed_compl
    (disjoint_singleton_left.mpr (by simpa using h1))
  let w := inducedScalarCutoff J E φ hφ v
  refine ⟨w,?_,?_⟩
  · change ‖a-((φ (QuotientGroup.mk (1:G)):ℝ):ℂ) • v.val 1‖ ≤ _
    have he : φ (QuotientGroup.mk (1:G)) = 1 := hφ1 (mem_singleton _)
    rw [he,Complex.ofReal_one,one_smul,norm_sub_rev]
    linarith
  · apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro g
    change ‖((φ (QuotientGroup.mk g):ℝ):ℂ) • v.val g‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hφ _).1]
    by_cases hg : (QuotientGroup.mk g:G ⧸ J) ∈ U
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hφ _).2).trans (show ‖v.val g‖ < 2*‖a‖ from hg).le
    · have he : φ (QuotientGroup.mk g) = 0 := hφ0 hg
      rw [he,zero_mul]; positivity

include μ hJ in
theorem inducedSectionEval_surjective : Function.Surjective (inducedSectionEval J E 1) := by
  intro a
  let T := inducedSectionEval J E 1
  have h : ∀ y, ∃ x, ‖x‖ ≤ ‖y‖ ∧ ‖y-((2:ℂ) • T) x‖ ≤ 1/2*‖y‖ := by
    intro y
    obtain ⟨v,hv,hvn⟩ := inducedSectionEval_approx J E μ hJ y
    refine ⟨(1/2:ℂ) • v,?_,?_⟩
    · rw [norm_smul, norm_div,norm_one,Complex.norm_ofNat]; linarith
    · rw [_root_.smul_apply,map_smul,smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]
      exact hv
  obtain ⟨x,hx,-⟩ := Bost.Analytic.exists_preimage_of_approx ((2:ℂ) • T) h a
  refine ⟨(2:ℂ) • x,?_⟩
  change T ((2:ℂ) • x) = a
  rw [map_smul]
  exact hx


include μ hJ in
theorem inducedSectionEval_surjective_at (g : G) : Function.Surjective (inducedSectionEval J E g) := by
  intro a
  obtain ⟨v,hv⟩ := inducedSectionEval_surjective J E μ hJ a
  refine ⟨inducedSectionTranslate J E g v,?_⟩
  change v.val (g⁻¹*g) = a
  rw [inv_mul_cancel]
  exact hv

end Bost.Lafforgue.Dirac
