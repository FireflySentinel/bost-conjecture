module

public import Bost.Analytic.GradedKasparovProduct
public import Bost.KK.Graded.FiberCycle
public import Bost.KK.Fiber.MixedCompact

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Graded

open Analytic Statement Bost.KK.RealCStar Bost.KK.Fiber

universe w
variable {G : Type*} [Group G] [TopologicalSpace G]
  {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [Fact (IsCStar ℂ C)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κA : CoefficientGrading α} {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  {c : GradedKasparovCycle.{w,_,_,_} κA κB}
  {D : GradedKasparovCycle.{w,_,_,_} κB (κC.sectionGrading (J := I))}
  {E : GradedKasparovCycle.{w,_,_,_} κA (κC.sectionGrading (J := I))}
  {t : I} {d : GradedKasparovCycle.{w,_,_,_} κB κC}
  (ev : GradedFiberEvaluation D t d)
  {T : c.E.hilbert.V →L[ℂ] (D.E.hilbert.V →L[ℂ] E.E.hilbert.V)}
  (hI : ∀ x x' y y', E.E.hilbert.inner (T x y) (T x' y') =
    D.E.hilbert.inner y (D.representation (c.E.hilbert.inner x x') y'))


local notation "e" => E.gradedFiberCycle t
local notation "q" => E.gradedFiberEvaluation t

include hI in
theorem gradedProductNorm (x : c.E.hilbert.V) (y : D.E.hilbert.V) :
    ‖(q).map (T x y)‖ ≤ ‖x‖ * ‖ev.map y‖ := by
  have hh : ‖(q).map (T x y)‖ ^ 2 =
      ‖d.E.hilbert.inner (ev.map y) (d.representation (c.E.hilbert.inner x x) (ev.map y))‖ := by
    rw [← (e).E.hilbert.inner_norm, (q).inner, hI, ← ev.inner, ev.representation]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hh, mul_pow, ← c.E.hilbert.inner_norm]
  calc ‖d.E.hilbert.inner (ev.map y) (d.representation (c.E.hilbert.inner x x) (ev.map y))‖
      ≤ ‖ev.map y‖ * ‖d.representation (c.E.hilbert.inner x x) (ev.map y)‖ := d.E.hilbert.inner_bound _ _
    _ ≤ ‖ev.map y‖ * (‖c.E.hilbert.inner x x‖ * ‖ev.map y‖) :=
      mul_le_mul_of_nonneg_left ((d.representation _).le_of_opNorm_le (d.representation_bound _) _) (norm_nonneg _)
    _ = ‖c.E.hilbert.inner x x‖ * ‖ev.map y‖ ^ 2 := by ring

def gradedProductCreationAux (x : c.E.hilbert.V) : d.E.hilbert.V →L[ℂ] (e).E.hilbert.V :=
  LinearMap.extendOfNorm ((q).map.comp (T x)).toLinearMap ev.map.toLinearMap

include hI in
theorem gradedProductCreationAux_apply (x : c.E.hilbert.V) (y : D.E.hilbert.V) :
    gradedProductCreationAux (E := E) ev (T := T) x (ev.map y) = (q).map (T x y) :=
  LinearMap.extendOfNorm_eq ev.dense ⟨‖x‖, gradedProductNorm ev hI x⟩ y

include hI in
theorem gradedNorm_productCreationAux (x : c.E.hilbert.V) :
    ‖gradedProductCreationAux (E := E) ev (T := T) x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  refine ev.dense.induction_on y (isClosed_le (gradedProductCreationAux (E := E) ev (T := T) x).continuous.norm
    (continuous_const.mul continuous_norm)) fun y => ?_
  rw [gradedProductCreationAux_apply ev hI]
  exact gradedProductNorm ev hI x y

def gradedProductCreation : c.E.hilbert.V →L[ℂ] (d.E.hilbert.V →L[ℂ] (e).E.hilbert.V) :=
  LinearMap.mkContinuous
    { toFun := gradedProductCreationAux ev (T := T)
      map_add' x x' := ContinuousLinearMap.ext fun v => ev.dense.induction_on v
        (isClosed_eq (gradedProductCreationAux ev (T := T) (x + x')).continuous
          ((gradedProductCreationAux ev (T := T) x + gradedProductCreationAux ev (T := T) x').continuous))
        (fun y => by
          rw [add_apply, gradedProductCreationAux_apply ev hI, gradedProductCreationAux_apply ev hI, gradedProductCreationAux_apply ev hI,
            map_add, add_apply, map_add])
      map_smul' r x := ContinuousLinearMap.ext fun v => ev.dense.induction_on v
        (isClosed_eq (gradedProductCreationAux ev (T := T) (r • x)).continuous
          ((r • gradedProductCreationAux ev (T := T) x).continuous))
        (fun y => by
          rw [smul_apply, gradedProductCreationAux_apply ev hI, gradedProductCreationAux_apply ev hI,
            map_smul, smul_apply, map_smul]
          rfl) } 1
    (fun x => by rw [one_mul]; exact gradedNorm_productCreationAux ev hI x)

@[simp] theorem gradedProductCreation_apply (x : c.E.hilbert.V) (y : D.E.hilbert.V) :
    gradedProductCreation ev hI x (ev.map y) = (q).map (T x y) :=
  gradedProductCreationAux_apply ev hI x y

theorem gradedProductCreation_inner (x x' : c.E.hilbert.V) (y y' : d.E.hilbert.V) :
    (e).E.hilbert.inner (gradedProductCreation ev hI x y) (gradedProductCreation ev hI x' y') =
      d.E.hilbert.inner y (d.representation (c.E.hilbert.inner x x') y') := by
  refine ev.dense.induction_on₂ (isClosed_eq
    ((e).E.hilbert.continuous_pairing.comp (((gradedProductCreation ev hI x).continuous.comp continuous_fst).prodMk
      ((gradedProductCreation ev hI x').continuous.comp continuous_snd)))
    (d.E.hilbert.continuous_pairing.comp (continuous_fst.prodMk
      ((d.representation _).continuous.comp continuous_snd)))) (fun u v => ?_) y y'
  rw [gradedProductCreation_apply, gradedProductCreation_apply, (q).inner, hI, ← ev.inner, ev.representation]

theorem gradedProductCreation_dense
    (hD : Dense (Submodule.span ℂ (Set.range fun p : c.E.hilbert.V × D.E.hilbert.V => T p.1 p.2) :
      Set E.E.hilbert.V)) :
    Dense (Submodule.span ℂ (Set.range fun p : c.E.hilbert.V × d.E.hilbert.V =>
      gradedProductCreation ev hI p.1 p.2) : Set (e).E.hilbert.V) := by
  let S := (Submodule.span ℂ (Set.range fun p : c.E.hilbert.V × d.E.hilbert.V => gradedProductCreation ev hI p.1 p.2))
  let Q := S.topologicalClosure
  have hs : Submodule.span ℂ (Set.range fun p : c.E.hilbert.V × D.E.hilbert.V => T p.1 p.2) ≤
      Q.comap (q).map.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨x,y⟩, rfl⟩
    change (q).map (T x y) ∈ Q
    rw [← gradedProductCreation_apply ev hI x y]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,ev.map y),rfl⟩)
  have hm : ∀ x, (q).map x ∈ Q := fun x => closure_minimal hs
    ((Submodule.isClosed_topologicalClosure _).preimage (q).map.continuous) (hD x)
  exact fun y => (q).dense.induction_on y (Submodule.isClosed_topologicalClosure _) hm

theorem gradedProductCreation_rep (hR : ∀ a x y, E.representation a (T x y) = T (c.representation a x) y)
    (a : A) (x : c.E.hilbert.V) (y : d.E.hilbert.V) :
    (e).representation a (gradedProductCreation ev hI x y) = gradedProductCreation ev hI (c.representation a x) y := by
  refine ev.dense.induction_on y (isClosed_eq
    (((e).representation a).continuous.comp (gradedProductCreation ev hI x).continuous)
    (gradedProductCreation ev hI (c.representation a x)).continuous) fun v => ?_
  rw [gradedProductCreation_apply, gradedProductCreation_apply, ← (q).representation, hR]

theorem gradedProductCreation_grade (hΓ : ∀ x y, E.grading (T x y) = T (c.grading x) (D.grading y))
    (x : c.E.hilbert.V) (y : d.E.hilbert.V) :
    (e).grading (gradedProductCreation ev hI x y) = gradedProductCreation ev hI (c.grading x) (d.grading y) := by
  refine ev.dense.induction_on y (isClosed_eq
    ((e).grading.continuous.comp (gradedProductCreation ev hI x).continuous)
    ((gradedProductCreation ev hI (c.grading x)).continuous.comp d.grading.continuous)) fun v => ?_
  rw [gradedProductCreation_apply, ← ev.grading, gradedProductCreation_apply, ← (q).grading, hΓ]

theorem gradedProductCreation_action (hG : ∀ g x y, E.E.act g (T x y) = T (c.E.act g x) (D.E.act g y))
    (g : G) (x : c.E.hilbert.V) (y : d.E.hilbert.V) :
    (e).E.act g (gradedProductCreation ev hI x y) = gradedProductCreation ev hI (c.E.act g x) (d.E.act g y) := by
  refine ev.dense.induction_on y (isClosed_eq
    (((e).E.act g).continuous.comp (gradedProductCreation ev hI x).continuous)
    ((gradedProductCreation ev hI (c.E.act g x)).continuous.comp (d.E.act g).continuous)) fun v => ?_
  rw [gradedProductCreation_apply, ← ev.action, gradedProductCreation_apply, ← (q).action, hG]

theorem gradedProductCreation_amp (P : E.E.hilbert.adjointable)
    (hP : ∀ x y, P.val (T x y) = T (c.operator.val x) y)
    (x : c.E.hilbert.V) (y : d.E.hilbert.V) :
    (fiberOperator E.E.hilbert t P).val (gradedProductCreation ev hI x y) = gradedProductCreation ev hI (c.operator.val x) y := by
  refine ev.dense.induction_on y (isClosed_eq
    ((fiberOperator E.E.hilbert t P).val.continuous.comp (gradedProductCreation ev hI x).continuous)
    (gradedProductCreation ev hI (c.operator.val x)).continuous) fun v => ?_
  rw [gradedProductCreation_apply, gradedProductCreation_apply]
  change (fiberOperator E.E.hilbert t P).val (evaluation E.E.hilbert t (T x v)) =
    evaluation E.E.hilbert t (T (c.operator.val x) v)
  rw [fiberOperator_apply, hP]

abbrev gradedFiberAmp (E : GradedKasparovCycle κA (κC.sectionGrading (J := I))) (t : I)
    (P : E.E.hilbert.adjointable) : (E.gradedFiberCycle t).E.hilbert.adjointable :=
  fiberOperator E.E.hilbert t P

theorem gradedFiberAmp_apply (P : E.E.hilbert.adjointable) (x : E.E.hilbert.V) :
    (gradedFiberAmp E t P).val ((q).map x) = (q).map (P.val x) :=
  fiberOperator_apply E.E.hilbert t P x

theorem gradedFiberProductPositive (P : E.E.hilbert.adjointable) (a : A)
    (hPos : ∃ k ∈ E.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := E.E.hilbert)
      (E.representation a * (P.val * E.operator.val + E.operator.val * P.val) * E.representation (star a) + k)) :
    ∃ k ∈ (e).E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := (e).E.hilbert)
      ((e).representation a * ((gradedFiberAmp E t P).val * (e).operator.val +
        (e).operator.val * (gradedFiberAmp E t P).val) * (e).representation (star a) + k) := by
  obtain ⟨k, hk, hp⟩ := hPos
  let kA : E.E.hilbert.adjointable := ⟨k, E.E.hilbert.compactOperators_le_adjointable hk⟩
  let S : (e).E.hilbert.V →L[ℂ] (e).E.hilbert.V := (e).representation a *
    ((gradedFiberAmp E t P).val * (e).operator.val + (e).operator.val * (gradedFiberAmp E t P).val) *
    (e).representation (star a) + (gradedFiberAmp E t kA).val
  refine ⟨(gradedFiberAmp E t kA).val, fiberOperator_compact E.E.hilbert t (T := kA) hk, ?_⟩
  change ∀ v, IsPos ((e).E.hilbert.inner v (S v))
  intro v
  refine (q).dense.induction_on v ((RealCStar.isClosed_isPos (Fact.out : IsCStar ℂ C)).preimage
    ((e).E.hilbert.continuous_pairing.comp (continuous_id.prodMk S.continuous))) fun x => ?_
  have hS : S ((q).map x) = (q).map ((E.representation a *
      (P.val * E.operator.val + E.operator.val * P.val) * E.representation (star a) + k) x) := by
    change (e).representation a
        ((gradedFiberAmp E t P).val ((e).operator.val ((e).representation (star a) ((q).map x))) +
          (e).operator.val ((gradedFiberAmp E t P).val ((e).representation (star a) ((q).map x)))) +
        (gradedFiberAmp E t kA).val ((q).map x) =
      (q).map (E.representation a (P.val (E.operator.val (E.representation (star a) x)) +
        E.operator.val (P.val (E.representation (star a) x))) + k x)
    simp only [← (q).representation, ← (q).operator, gradedFiberAmp_apply, ← map_add]
    rfl
  rw [hS, (q).inner]
  obtain ⟨b,hb⟩ := hp x
  exact ⟨b t, congrArg (fun f : C(I,C) => f t) hb⟩

include ev in
theorem gradedFiberProductRight
    (h : GradedCycleProductWith κB c D E T) :
    ∃ U, GradedCycleProductWith κB c d (e) U := by
  obtain ⟨hI,hD,hR,hΓ,hG,hK,P,hP,hPos⟩ := h
  refine ⟨gradedProductCreation ev hI,gradedProductCreation_inner ev hI,
    gradedProductCreation_dense ev hI hD,gradedProductCreation_rep ev hI hR,
    gradedProductCreation_grade ev hI hΓ,gradedProductCreation_action ev hI hG,?_,
    fiberOperator E.E.hilbert t P,gradedProductCreation_amp ev hI P hP,
    fun a => gradedFiberProductPositive (E := E) (t := t) P a (hPos a)⟩
  intro x
  apply mixedCompact_of_evaluation ev.map (q).map ev.dense (q).dense ev.inner (q).inner ev.right (q).right (hK x)
  intro y
  rw [sub_apply,comp_apply,comp_apply,← ev.operator,gradedProductCreation_apply,gradedProductCreation_apply,
    ← (q).operator,sub_apply,comp_apply,comp_apply,map_sub]

end Bost.KK.Graded
