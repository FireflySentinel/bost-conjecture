module

public import Bost.Analytic.GradedKasparovProduct
public import Bost.Analytic.GradedHomotopy
public import Bost.KK.Fiber.EvalHom

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Graded

open Analytic Bost.KK.Fiber

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β} {κC : CoefficientGrading γ}

def gradedEvalPullback (d : GradedKasparovCycle κB κC) (t : I) :
    GradedKasparovCycle (κB.sectionGrading (J:=I)) κC where
  E := d.E
  countablyGenerated := d.countablyGenerated
  grading := d.grading
  grading_square := d.grading_square
  grading_right := d.grading_right
  grading_inner := d.grading_inner
  grading_equivariant := d.grading_equivariant
  representation := d.representation.comp (evalCoefficientHom t).toNonUnitalAlgHom
  representation_star b := d.representation_star (b t)
  representation_bound b := (d.representation_bound (b t)).trans (b.norm_coe_le_norm t)
  representation_grade b x := d.representation_grade (b t) x
  representation_equivariant g b := d.representation_equivariant g (b t)
  operator := d.operator
  operator_odd := d.operator_odd
  compact_commutator b := d.compact_commutator (b t)
  compact_square b := d.compact_square (b t)
  compact_adjoint b := d.compact_adjoint (b t)
  compact_equivariance g b := d.compact_equivariance g (b t)
  continuous_domain := by
    let : β.StronglyContinuous := d.continuous_domain
    refine ⟨fun b => ?_⟩
    let f : C(G × I,B) := ⟨fun z => β z.1 (b z.2),
      β.continuous_uncurry.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))⟩
    exact f.curry.continuous
  continuous_codomain := d.continuous_codomain
  continuous_module := d.continuous_module
  continuous_equivariance_defect b := d.continuous_equivariance_defect (b t)

variable {P : GradedKasparovCycle κA (κB.sectionGrading (J:=I))} {c : GradedKasparovCycle κA κB}
  {d : GradedKasparovCycle κB κC} {e : GradedKasparovCycle κA κC} {t : I}
  (ev : GradedFiberEvaluation P t c)
  {T : P.E.hilbert.V →L[ℂ] (d.E.hilbert.V →L[ℂ] e.E.hilbert.V)}

include ev in
theorem gradedFiberProductLeft
    (h : GradedCycleProductWith (κB.sectionGrading (J:=I)) P (gradedEvalPullback d t) e T) :
    ∃ U, GradedCycleProductWith κB c d e U := by
  obtain ⟨hI,hD,hR,hΓ,hG,hK,F,hF,hPos⟩ := h
  have hnorm (x : P.E.hilbert.V) : ‖T x‖ ≤ ‖ev.map x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    have hsq : ‖T x y‖ ^ 2 = ‖d.E.hilbert.inner y (d.representation (c.E.hilbert.inner (ev.map x) (ev.map x)) y)‖ := by
      rw [← e.E.hilbert.inner_norm]
      have hh := hI x x y y
      change e.E.hilbert.inner (T x y) (T x y) =
        d.E.hilbert.inner y (d.representation (P.E.hilbert.inner x x t) y) at hh
      rw [← ev.inner x x] at hh
      exact congrArg norm hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [hsq, mul_pow, ← c.E.hilbert.inner_norm]
    calc ‖d.E.hilbert.inner y (d.representation (c.E.hilbert.inner (ev.map x) (ev.map x)) y)‖
      ≤ ‖y‖ * ‖d.representation (c.E.hilbert.inner (ev.map x) (ev.map x)) y‖ := d.E.hilbert.inner_bound _ _
      _ ≤ ‖y‖ * (‖c.E.hilbert.inner (ev.map x) (ev.map x)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((d.representation _).le_of_opNorm_le (d.representation_bound _) _) (norm_nonneg _)
      _ = ‖c.E.hilbert.inner (ev.map x) (ev.map x)‖ * ‖y‖ ^ 2 := by ring
  let U : c.E.hilbert.V →L[ℂ] (d.E.hilbert.V →L[ℂ] e.E.hilbert.V) :=
    LinearMap.extendOfNorm T.toLinearMap ev.map.toLinearMap
  have hU (x : P.E.hilbert.V) : U (ev.map x) = T x :=
    LinearMap.extendOfNorm_eq ev.dense ⟨1,fun x => by rw [one_mul]; exact hnorm x⟩ x
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, ?_, F, ?_, hPos⟩
  · intro x x' y y'
    let R : B →L[ℂ] (d.E.hilbert.V →L[ℂ] d.E.hilbert.V) :=
      LinearMap.mkContinuous
        { toFun := d.representation
          map_add' := map_add d.representation
          map_smul' := map_smul d.representation } 1
        (fun b => (d.representation_bound b).trans_eq (one_mul _).symm)
    refine ev.dense.induction_on₂ (isClosed_eq
      (e.E.hilbert.continuous_pairing.comp (((U.flip y).continuous.comp continuous_fst).prodMk
        ((U.flip y').continuous.comp continuous_snd)))
      ((d.E.hilbert.innerCLM y).continuous.comp ((R.flip y').continuous.comp
        c.E.hilbert.continuous_pairing))) (fun a b => ?_) x x'
    change e.E.hilbert.inner (U (ev.map a) y) (U (ev.map b) y') = _
    rw [hU, hU, ev.inner]
    exact hI a b y y'
  · apply hD.mono
    apply Submodule.span_mono
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact ⟨(ev.map x,y),congrArg (fun L : d.E.hilbert.V →L[ℂ] e.E.hilbert.V => L y) (hU x)⟩
  · intro a x y
    refine ev.dense.induction_on x (isClosed_eq
      ((e.representation a).continuous.comp (U.flip y).continuous)
      ((U.flip y).continuous.comp (c.representation a).continuous)) fun v => ?_
    change e.representation a (U (ev.map v) y) = U (c.representation a (ev.map v)) y
    rw [hU, ← ev.representation, hU]
    exact hR a v y
  · intro x y
    refine ev.dense.induction_on x (isClosed_eq
      (e.grading.continuous.comp (U.flip y).continuous)
      ((U.flip (d.grading y)).continuous.comp c.grading.continuous)) fun v => ?_
    change e.grading (U (ev.map v) y) = U (c.grading (ev.map v)) (d.grading y)
    rw [hU, ← ev.grading, hU]
    exact hΓ v y
  · intro g x y
    refine ev.dense.induction_on x (isClosed_eq
      ((e.E.act g).continuous.comp (U.flip y).continuous)
      ((U.flip (d.E.act g y)).continuous.comp (c.E.act g).continuous)) fun v => ?_
    change e.E.act g (U (ev.map v) y) = U (c.E.act g (ev.map v)) (d.E.act g y)
    rw [hU, ← ev.action, hU]
    exact hG g v y
  · intro x
    refine ev.dense.induction_on x ((Submodule.isClosed_topologicalClosure _).preimage
      ((U.continuous.clm_comp continuous_const).sub (continuous_const.clm_comp
        (U.continuous.comp c.grading.continuous)))) fun v => ?_
    change (U (ev.map v)).comp d.operator.val - e.operator.val.comp (U (c.grading (ev.map v))) ∈ _
    rw [hU, ← ev.grading, hU]
    exact hK v
  · intro x y
    refine ev.dense.induction_on x (isClosed_eq
      (F.val.continuous.comp (U.flip y).continuous)
      ((U.flip y).continuous.comp c.operator.val.continuous)) fun v => ?_
    change F.val (U (ev.map v) y) = U (c.operator.val (ev.map v)) y
    rw [hU, ← ev.operator, hU]
    exact hF v y

end Bost.KK.Graded
