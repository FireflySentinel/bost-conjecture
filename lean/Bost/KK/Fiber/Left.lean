module

public import Bost.KK.Fiber.EvalHom

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Fiber

open Analytic

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B]


variable {G A C : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {P : KasparovCycle α (sectionAction (J := I) β)} {c : KasparovCycle α β}
  {d : KasparovCycle β γ} {e : KasparovCycle α γ} {t : I}
  (ev : KasparovFiberEvaluation P t c)

local notation "d'" => d.pullback (evalCoefficientHom t) (fun f => ContinuousMap.norm_coe_le_norm f t) (fun _ _ => rfl)

section

variable (U : c.E.hilbert.V →L[𝕜] (d.E.hilbert.V →L[𝕜] e.E.hilbert.V))
  {T : P.E.hilbert.V →L[𝕜] (d.E.hilbert.V →L[𝕜] e.E.hilbert.V)}
  (hU : ∀ x : P.E.hilbert.V, U (ev.map x) = T x)

omit [CStarRing A] in
include hU in
private theorem fiberCreation_inner
    (hI : ∀ x x' y y', e.E.hilbert.inner (T x y) (T x' y') =
      d.E.hilbert.inner y (d.representation (P.E.hilbert.inner x x' t) y'))
    (x x' : c.E.hilbert.V) (y y' : d.E.hilbert.V) :
    e.E.hilbert.inner (U x y) (U x' y') =
      d.E.hilbert.inner y (d.representation (c.E.hilbert.inner x x') y') := by
  let R : B →L[𝕜] (d.E.hilbert.V →L[𝕜] d.E.hilbert.V) :=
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
  rw [hU a,hU b,ev.inner]
  exact hI a b y y'

omit [CStarRing A] in
include hU in
private theorem fiberCreation_action
    (hG : ∀ g x y, e.E.act g (T x y) = T (P.E.act g x) (d.E.act g y))
    (g : G) (x : c.E.hilbert.V) (y : d.E.hilbert.V) :
    e.E.act g (U x y) = U (c.E.act g x) (d.E.act g y) := by
  refine ev.dense.induction_on x (isClosed_eq
    ((e.E.act g).continuous.comp (U.flip y).continuous)
    ((U.flip (d.E.act g y)).continuous.comp (c.E.act g).continuous)) fun v => ?_
  rw [hU v,← ev.action g v,hU (P.E.act g v)]
  exact hG g v y

omit [CStarRing A] in
include hU in
private theorem fiberCreation_connection
    (hK : ∀ x, (T x).comp d.operator.val - e.operator.val.comp (T (P.grading.val x)) ∈
      d.E.hilbert.mixedCompactOperators e.E.hilbert)
    (x : c.E.hilbert.V) :
    (U x).comp d.operator.val - e.operator.val.comp (U (c.grading.val x)) ∈
      d.E.hilbert.mixedCompactOperators e.E.hilbert := by
  refine ev.dense.induction_on x ((Submodule.isClosed_topologicalClosure _).preimage
    ((U.continuous.clm_comp continuous_const).sub (continuous_const.clm_comp
      (U.continuous.comp c.grading.val.continuous)))) fun v => ?_
  rw [hU v,← ev.grading v,hU (P.grading.val v)]
  exact hK v

omit [CStarRing A] in
include hU in
private theorem fiberCreation_operator (F : e.E.hilbert.adjointable)
    (hF : ∀ x y, F.val (T x y) = T (P.operator.val x) y)
    (x : c.E.hilbert.V) (y : d.E.hilbert.V) :
    F.val (U x y) = U (c.operator.val x) y := by
  refine ev.dense.induction_on x (isClosed_eq
    (F.val.continuous.comp (U.flip y).continuous)
    ((U.flip y).continuous.comp c.operator.val.continuous)) fun v => ?_
  rw [hU v,← ev.operator v,hU (P.operator.val v)]
  exact hF v y

end

omit [CStarRing A] in
include ev in
theorem fiberProductLeft (h : KasparovCycle.IsKasparovProduct P d' e)
    (hc : star c.operator = c.operator) : KasparovCycle.IsKasparovProduct c d e := by
  obtain ⟨-, hd, he, T, hI, hD, hR, hΓ, hG, hK, F, hF, hPos⟩ := h
  have hnorm (x : P.E.hilbert.V) : ‖T x‖ ≤ ‖ev.map x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    have hsq : ‖T x y‖ ^ 2 = ‖d.E.hilbert.inner y (d.representation (c.E.hilbert.inner (ev.map x) (ev.map x)) y)‖ := by
      rw [← e.E.hilbert.inner_norm, hI, ev.inner]
      rfl
    apply le_of_sq_le_sq _ (by positivity)
    rw [hsq, mul_pow, ← c.E.hilbert.inner_norm]
    calc ‖d.E.hilbert.inner y (d.representation (c.E.hilbert.inner (ev.map x) (ev.map x)) y)‖
      ≤ ‖y‖ * ‖d.representation (c.E.hilbert.inner (ev.map x) (ev.map x)) y‖ := d.E.hilbert.inner_bound _ _
      _ ≤ ‖y‖ * (‖c.E.hilbert.inner (ev.map x) (ev.map x)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((d.representation _).le_of_opNorm_le (d.representation_bound _) _) (norm_nonneg _)
      _ = ‖c.E.hilbert.inner (ev.map x) (ev.map x)‖ * ‖y‖ ^ 2 := by ring
  let U : c.E.hilbert.V →L[𝕜] (d.E.hilbert.V →L[𝕜] e.E.hilbert.V) :=
    LinearMap.extendOfNorm T.toLinearMap ev.map.toLinearMap
  have hU (x : P.E.hilbert.V) : U (ev.map x) = T x :=
    LinearMap.extendOfNorm_eq ev.dense ⟨1,fun x => by rw [one_mul]; exact hnorm x⟩ x
  refine ⟨hc,hd,he,U,fiberCreation_inner (d:=d) (e:=e) ev U hU hI,?_,?_,?_,
    fiberCreation_action (d:=d) (e:=e) ev U hU hG,
    fiberCreation_connection (d:=d) (e:=e) ev U hU hK,F,
    fiberCreation_operator (d:=d) (e:=e) ev U hU F hF,hPos⟩
  · apply hD.mono
    apply Submodule.span_mono
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact ⟨(ev.map x,y),congrArg (fun L : d.E.hilbert.V →L[𝕜] e.E.hilbert.V => L y) (hU x)⟩
  · intro a x y
    refine ev.dense.induction_on x (isClosed_eq
      ((e.representation a).continuous.comp (U.flip y).continuous)
      ((U.flip y).continuous.comp (c.representation a).continuous)) fun v => ?_
    change e.representation a (U (ev.map v) y) = U (c.representation a (ev.map v)) y
    rw [hU, ← ev.representation, hU]
    exact hR a v y
  · intro x y
    refine ev.dense.induction_on x (isClosed_eq
      (e.grading.val.continuous.comp (U.flip y).continuous)
      ((U.flip (d.grading.val y)).continuous.comp c.grading.val.continuous)) fun v => ?_
    change e.grading.val (U (ev.map v) y) = U (c.grading.val (ev.map v)) (d.grading.val y)
    rw [hU, ← ev.grading, hU]
    exact hΓ v y
end Bost.KK.Fiber
