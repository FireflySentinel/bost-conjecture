module

public import Bost.Analytic.GradedHomomorphismIdentity
public import Bost.Analytic.GradedKasparovProduct
public import Bost.Analytic.HilbertModuleApproximateUnit

@[expose] public noncomputable section

open ContinuousLinearMap Topology

namespace Bost.Analytic.GradedHomomorphismIdentity

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    {κA : CoefficientGrading α} {κB : CoefficientGrading β}
    {c : GradedKasparovCycle κB κB}
    (h : GradedHomomorphismIdentity κB c)
    (d : GradedKasparovCycle κA κB)

local notation "M" => d.E.hilbert
local notation "N" => c.E.hilbert

local instance : PartialOrder B := CStarAlgebra.spectralOrder B
local instance : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B

def rightCreation : (M).V →L[ℂ] ((N).V →L[ℂ] (M).V) :=
  ((ContinuousLinearMap.compL ℂ (N).V B (M).V).flip
    h.map.toLinearIsometry.toContinuousLinearMap).comp (M).right.flip

@[simp] theorem rightCreation_apply (x : (M).V) (y : (N).V) :
    h.rightCreation d x y = (M).right (h.map y) x := rfl

private theorem rightCreation_mem_mixed (x : (M).V) :
    h.rightCreation d x ∈ (N).mixedCompactOperators (M) := by
  let Q := (N).mixedCompactOperators (M)
  apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage
    (h.rightCreation d).continuous) ((M).mem_closure_right_range x)
  rintro _ ⟨b,rfl⟩
  let y := h.map.symm (star b)
  have he : h.rightCreation d ((M).right b x) = (N).mixedRankOne (M) x y := by
    apply ContinuousLinearMap.ext
    intro z
    change (M).right (h.map z) ((M).right b x) = (M).right ((N).inner y z) x
    rw [← (M).right_mul,← h.inner y z]
    simp only [y,h.map.apply_symm_apply,star_star]
  change h.rightCreation d ((M).right b x) ∈ Q
  rw [he]
  exact (N).mixedRankOne_mem_compact (M) x y

theorem rightProduct (hd : star d.operator = d.operator) :
    GradedCycleProductWith κB d c d (h.rightCreation d) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x x' y y'
    rw [rightCreation_apply,rightCreation_apply,(M).inner_right,(M).inner_right_left,← h.inner,
      h.representation,mul_assoc]
  · intro x
    apply closure_mono _ ((M).mem_closure_right_range x)
    rintro _ ⟨b,rfl⟩
    refine Submodule.subset_span ⟨(x,h.map.symm b),?_⟩
    change h.rightCreation d x (h.map.symm b) = (M).right b x
    rw [rightCreation_apply,h.map.apply_symm_apply]
  · intro a x y
    simp only [rightCreation_apply,(d.representation_star a).rightLinear]
  · intro x y
    rw [rightCreation_apply,d.grading_right,rightCreation_apply,h.grading]
  · intro g x y
    rw [rightCreation_apply,d.E.act_right,rightCreation_apply,h.equivariant]
  · intro x
    have he : (h.rightCreation d x).comp c.operator.val = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      rw [comp_apply,h.operator,map_zero,zero_apply]
    rw [he,zero_sub]
    have hcomp : d.operator.val.comp (h.rightCreation d (d.grading x)) =
        h.rightCreation d (d.operator.val (d.grading x)) := by
      apply ContinuousLinearMap.ext
      intro y
      rw [comp_apply,rightCreation_apply,rightCreation_apply,((M).isAdjoint_star d.operator).rightLinear]
    rw [hcomp]
    exact ((N).mixedCompactOperators (M)).neg_mem (h.rightCreation_mem_mixed d _)
  · have hdA := (M).isAdjoint_star d.operator
    rw [hd] at hdA
    refine ⟨d.operator,fun x y => ?_,fun a => ⟨0,Submodule.zero_mem _,?_⟩⟩
    · simp only [rightCreation_apply,hdA.rightLinear]
    · intro v
      let w := d.operator.val (d.representation (star a) v)
      obtain ⟨b,hb⟩ := (M).inner_positive w
      refine ⟨(Real.sqrt 2 : ℂ) • b, ?_⟩
      simp only [add_zero,mul_apply_eq_comp,add_apply]
      have hRep : (M).IsAdjoint (d.representation (star a)) (d.representation a) := by
        simpa only [star_star] using d.representation_star (star a)
      rw [← hRep v, (M).inner_add]
      have hw := hdA (d.representation (star a) v) w
      change (M).inner (d.representation (star a) v) (d.operator.val w) +
        (M).inner (d.representation (star a) v) (d.operator.val w) = _
      simp only [← hw]
      change (M).inner w w + (M).inner w w = _
      rw [hb,star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,smul_smul,
        ← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : 0 ≤ (2:ℝ))]
      norm_num [two_smul]

end Bost.Analytic.GradedHomomorphismIdentity

namespace Bost.Analytic

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    {κA : CoefficientGrading α} {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
    {x : GradedKasparovCycle κA κB} {y : GradedKasparovCycle κB κC} {z : GradedKasparovCycle κA κC}
    {T : x.E.hilbert.V →L[ℂ] y.E.hilbert.V →L[ℂ] z.E.hilbert.V}

theorem gradedProduct_subsingleton (h : GradedCycleProductWith κB x y z T)
    (hZero : Subsingleton x.E.hilbert.V ∨ Subsingleton y.E.hilbert.V) :
    Subsingleton z.E.hilbert.V := by
  have ht (a : x.E.hilbert.V) (b : y.E.hilbert.V) : T a b = 0 := by
    rcases hZero with ha | hb
    · have ha' := @Subsingleton.elim _ ha a 0
      rw [ha',map_zero,zero_apply]
    · rw [@Subsingleton.elim _ hb b 0,map_zero]
  have hSpan :
      Submodule.span ℂ (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact (Submodule.mem_bot ℂ).mpr (ht a b)
  have hc : IsClosed ((⊥ : Submodule ℂ z.E.hilbert.V) : Set z.E.hilbert.V) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({0} : Set z.E.hilbert.V))
  have hzero (x : z.E.hilbert.V) : x = 0 :=
    (Submodule.mem_bot ℂ).mp (closure_minimal hSpan hc (h.2.1 x))
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end Bost.Analytic
