module

public import Bost.Almost.InducedEvaluation
public import Bost.Almost.InducedHilbert
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open Bost.Analytic
open scoped BoundedContinuousFunction

namespace Bost.Lafforgue.Dirac


variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) {B : Type*} [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ K B} (E : EquivariantHilbertModule β)

abbrev inducedBasePoint : G ⧸ K := QuotientGroup.mk (1 : G)

def inducedBaseVanishing : Submodule ℂ (InducedSections K E) :=
  Submodule.span ℂ {v | ∃ (f : C(G ⧸ K,ℝ)) (hf : ∀ q, f q ∈ Icc (0:ℝ) 1),
    f (inducedBasePoint K) = 0 ∧ ∃ w, inducedScalarCutoff K E f hf w = v}

theorem inducedBaseVanishing_le : inducedBaseVanishing K E ≤ (inducedSectionEval K E 1).toLinearMap.ker := by
  apply Submodule.span_le.mpr
  rintro v ⟨f,hf,hf0,w,rfl⟩
  change ((f (inducedBasePoint K):ℝ):ℂ) • w.val 1 = 0
  rw [hf0,Complex.ofReal_zero,zero_smul]

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [IsClosed (K : Set G)]

omit [T2Space G] in
theorem inducedBaseVanishing_closure :
    (inducedBaseVanishing K E).topologicalClosure = (inducedSectionEval K E 1).toLinearMap.ker := by
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ (inducedBaseVanishing_le K E) (inducedSectionEval K E 1).isClosed_ker
  · intro w hw
    have hw0 : w.val 1 = 0 := hw
    change w ∈ closure (inducedBaseVanishing K E : Set (InducedSections K E))
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let U : Set (G ⧸ K) := {q | ε/2 ≤ inducedSectionNorm K E w q}
    have hUc : IsClosed U := isClosed_le continuous_const (inducedSectionNorm K E w).continuous
    have hUo : inducedBasePoint K ∉ U := by
      change ¬ ε/2 ≤ ‖w.val 1‖
      rw [hw0,norm_zero]
      exact not_le.mpr (half_pos hε)
    obtain ⟨T,hT,hW⟩ := inducedSection_vanishes K E w (ε/2) (half_pos hε)
    have hU : IsCompact U := hT.of_isClosed_subset hUc (fun q hq => by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
      by_contra h
      exact (not_le.mpr (hW g h)) hq)
    obtain ⟨f,hf1,hf0,_,hf⟩ := exists_continuous_one_zero_of_isCompact hU isClosed_singleton (disjoint_singleton_right.mpr hUo)
    let v := inducedScalarCutoff K E f hf w
    refine ⟨v,Submodule.subset_span ⟨f,hf,hf0 (mem_singleton _),w,rfl⟩,?_⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro g
    change ‖w.val g - ((f (QuotientGroup.mk g):ℝ):ℂ) • w.val g‖ ≤ ε/2
    by_cases hq : QuotientGroup.mk g ∈ U
    · have hfq : f (QuotientGroup.mk g) = 1 := hf1 hq
      rw [hfq,Complex.ofReal_one,one_smul,sub_self,norm_zero]
      exact (half_pos hε).le
    · have h : ‖w.val g‖ < ε/2 := lt_of_not_ge hq
      calc
        _ = ‖((1-f (QuotientGroup.mk g):ℝ):ℂ) • w.val g‖ := by
          rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
        _ = (1-f (QuotientGroup.mk g))*‖w.val g‖ := by
          rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hf _).2)]
        _ ≤ ‖w.val g‖ := mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (hf _).1)
        _ ≤ ε/2 := h.le

variable [MeasurableSpace K] [BorelSpace K] [E.StronglyContinuous] (μ : Measure K) [μ.IsHaarMeasure]

def inducedBaseFibreEval : ((InducedSections K E) ⧸ (inducedBaseVanishing K E).topologicalClosure) →L[ℂ] E.hilbert.V :=
  ((inducedBaseVanishing K E).topologicalClosure).liftQL (inducedSectionEval K E 1)
    (le_of_eq (inducedBaseVanishing_closure K E))

include μ in
theorem inducedBaseFibreEval_bijective : Function.Bijective (inducedBaseFibreEval K E) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    exact Submodule.ker_liftQ_eq_bot' _ _ (inducedBaseVanishing_closure K E)
  · intro x
    obtain ⟨w,hw⟩ := inducedSectionEval_surjective K E μ ‹IsClosed (K : Set G)› x
    exact ⟨Submodule.Quotient.mk w,hw⟩

def inducedBaseFibreEquiv : ((InducedSections K E) ⧸ (inducedBaseVanishing K E).topologicalClosure) ≃L[ℂ] E.hilbert.V := by
  let P := (inducedBaseVanishing K E).topologicalClosure
  let A := inducedBaseFibreEval K E
  let e := LinearEquiv.ofBijective A.toLinearMap (inducedBaseFibreEval_bijective K E μ)
  refine { e with continuous_toFun := A.continuous, continuous_invFun := ?_ }
  apply e.toEquiv.continuous_symm_iff.mpr
  change IsOpenMap A
  apply IsOpenMap.of_comp (f := P.mkQL) P.mkQL.continuous P.mkQ_surjective
  change IsOpenMap (inducedSectionEval K E 1)
  exact (inducedSectionEval K E 1).isOpenMap (inducedSectionEval_surjective K E μ ‹IsClosed (K : Set G)›)

include μ in
@[simp] theorem inducedBaseFibreEquiv_mk (x : InducedSections K E) :
    inducedBaseFibreEquiv K E μ (Submodule.Quotient.mk x) = x.val 1 := rfl

include μ in
theorem inducedBaseFibreEquiv_action (k : K) (x : InducedSections K E) :
    inducedBaseFibreEquiv K E μ (Submodule.Quotient.mk (inducedSectionAction K E (k:G) x)) =
      E.act k (inducedBaseFibreEquiv K E μ (Submodule.Quotient.mk x)) := by
  simp only [inducedBaseFibreEquiv_mk]
  change x.val ((k:G)⁻¹ * 1) = E.act k (x.val 1)
  rw [mul_one,← one_mul ((k:G)⁻¹)]
  exact (inducedSection_apply_mul K E x 1 k⁻¹).trans (congrArg (fun j : K => E.act j (x.val 1)) (inv_inv k))

variable [β.PreservesStar]

include μ in
theorem inducedBaseFibreEquiv_right (b : Induced K β) (x : InducedSections K E) :
    inducedBaseFibreEquiv K E μ (Submodule.Quotient.mk (inducedRight K E b x)) =
      E.hilbert.right (inducedEval K (β := β) 1 b)
        (inducedBaseFibreEquiv K E μ (Submodule.Quotient.mk x)) := rfl

include μ in
theorem inducedBaseFibreEquiv_inner (x y : InducedSections K E) :
    inducedEval K (β := β) 1 (inducedInner K E x y) =
      E.hilbert.inner (inducedBaseFibreEquiv K E μ (Submodule.Quotient.mk x))
        (inducedBaseFibreEquiv K E μ (Submodule.Quotient.mk y)) := rfl

end Bost.Lafforgue.Dirac
