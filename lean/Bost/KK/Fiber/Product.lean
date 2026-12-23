module

public import Bost.KK.Fiber.ContinuousKasparovCycle
public import Bost.KK.Relations
public import Bost.KK.Fiber.MixedCompact

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Fiber

open Analytic Statement RealCStar

universe w
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  {A B C : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {c : ContinuousKasparovCycle.{_, 0, _, _, w} α β}
  {D : ContinuousKasparovCycle.{_, 0, _, _, w} β (sectionAction (J := I) γ)}
  {E : ContinuousKasparovCycle.{_, 0, _, _, w} α (sectionAction (J := I) γ)}
  {t : I} {d : ContinuousKasparovCycle.{_, 0, _, _, w} β γ}
  (ev : KasparovFiberEvaluation D.toKasparovCycle t d.toKasparovCycle)
  {T : c.E.hilbert.V →L[𝕜] (D.E.hilbert.V →L[𝕜] E.E.hilbert.V)}
  (hI : ∀ x x' y y', E.E.hilbert.inner (T x y) (T x' y') =
    D.E.hilbert.inner y (D.representation (c.E.hilbert.inner x x') y'))


local notation "e" => fiberCycle E t
local notation "q" => fiberEvaluation E t

omit [CStarRing A] in
include hI in
theorem productNorm (x : c.E.hilbert.V) (y : D.E.hilbert.V) :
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

def productCreationAux (x : c.E.hilbert.V) : d.E.hilbert.V →L[𝕜] (e).E.hilbert.V :=
  LinearMap.extendOfNorm ((q).map.comp (T x)).toLinearMap ev.map.toLinearMap

omit [CStarRing A] in
include hI in
theorem productCreationAux_apply (x : c.E.hilbert.V) (y : D.E.hilbert.V) :
    productCreationAux (E := E) ev (T := T) x (ev.map y) = (q).map (T x y) :=
  LinearMap.extendOfNorm_eq ev.dense ⟨‖x‖, productNorm ev hI x⟩ y

omit [CStarRing A] in
include hI in
theorem norm_productCreationAux (x : c.E.hilbert.V) :
    ‖productCreationAux (E := E) ev (T := T) x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  refine ev.dense.induction_on y (isClosed_le (productCreationAux (E := E) ev (T := T) x).continuous.norm
    (continuous_const.mul continuous_norm)) fun y => ?_
  rw [productCreationAux_apply ev hI]
  exact productNorm ev hI x y

def productCreation : c.E.hilbert.V →L[𝕜] (d.E.hilbert.V →L[𝕜] (e).E.hilbert.V) :=
  LinearMap.mkContinuous
    { toFun := productCreationAux ev (T := T)
      map_add' x x' := ContinuousLinearMap.ext fun v => ev.dense.induction_on v
        (isClosed_eq (productCreationAux ev (T := T) (x + x')).continuous
          ((productCreationAux ev (T := T) x + productCreationAux ev (T := T) x').continuous))
        (fun y => by
          rw [add_apply, productCreationAux_apply ev hI, productCreationAux_apply ev hI, productCreationAux_apply ev hI,
            map_add, add_apply, map_add])
      map_smul' r x := ContinuousLinearMap.ext fun v => ev.dense.induction_on v
        (isClosed_eq (productCreationAux ev (T := T) (r • x)).continuous
          ((r • productCreationAux ev (T := T) x).continuous))
        (fun y => by
          rw [smul_apply, productCreationAux_apply ev hI, productCreationAux_apply ev hI,
            map_smul, smul_apply, map_smul]
          rfl) } 1
    (fun x => by rw [one_mul]; exact norm_productCreationAux ev hI x)

omit [CStarRing A] in
@[simp] theorem productCreation_apply (x : c.E.hilbert.V) (y : D.E.hilbert.V) :
    productCreation ev hI x (ev.map y) = (q).map (T x y) :=
  productCreationAux_apply ev hI x y

omit [CStarRing A] in
theorem productCreation_inner (x x' : c.E.hilbert.V) (y y' : d.E.hilbert.V) :
    (e).E.hilbert.inner (productCreation ev hI x y) (productCreation ev hI x' y') =
      d.E.hilbert.inner y (d.representation (c.E.hilbert.inner x x') y') := by
  refine ev.dense.induction_on₂ (isClosed_eq
    ((e).E.hilbert.continuous_pairing.comp (((productCreation ev hI x).continuous.comp continuous_fst).prodMk
      ((productCreation ev hI x').continuous.comp continuous_snd)))
    (d.E.hilbert.continuous_pairing.comp (continuous_fst.prodMk
      ((d.representation _).continuous.comp continuous_snd)))) (fun u v => ?_) y y'
  rw [productCreation_apply, productCreation_apply, (q).inner, hI, ← ev.inner, ev.representation]

omit [CStarRing A] in
theorem productCreation_dense
    (hD : Dense (Submodule.span 𝕜 (Set.range fun p : c.E.hilbert.V × D.E.hilbert.V => T p.1 p.2) :
      Set E.E.hilbert.V)) :
    Dense (Submodule.span 𝕜 (Set.range fun p : c.E.hilbert.V × d.E.hilbert.V =>
      productCreation ev hI p.1 p.2) : Set (e).E.hilbert.V) := by
  let S := (Submodule.span 𝕜 (Set.range fun p : c.E.hilbert.V × d.E.hilbert.V => productCreation ev hI p.1 p.2))
  let Q := S.topologicalClosure
  have hs : Submodule.span 𝕜 (Set.range fun p : c.E.hilbert.V × D.E.hilbert.V => T p.1 p.2) ≤
      Q.comap (q).map.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨x,y⟩, rfl⟩
    change (q).map (T x y) ∈ Q
    rw [← productCreation_apply ev hI x y]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,ev.map y),rfl⟩)
  have hm : ∀ x, (q).map x ∈ Q := fun x => closure_minimal hs
    ((Submodule.isClosed_topologicalClosure _).preimage (q).map.continuous) (hD x)
  exact fun y => (q).dense.induction_on y (Submodule.isClosed_topologicalClosure _) hm

omit [CStarRing A] in
theorem productCreation_rep (hR : ∀ a x y, E.representation a (T x y) = T (c.representation a x) y)
    (a : A) (x : c.E.hilbert.V) (y : d.E.hilbert.V) :
    (e).representation a (productCreation ev hI x y) = productCreation ev hI (c.representation a x) y := by
  refine ev.dense.induction_on y (isClosed_eq
    (((e).representation a).continuous.comp (productCreation ev hI x).continuous)
    (productCreation ev hI (c.representation a x)).continuous) fun v => ?_
  rw [productCreation_apply, productCreation_apply, ← (q).representation, hR]

omit [CStarRing A] in
theorem productCreation_grade (hΓ : ∀ x y, E.grading.val (T x y) = T (c.grading.val x) (D.grading.val y))
    (x : c.E.hilbert.V) (y : d.E.hilbert.V) :
    (e).grading.val (productCreation ev hI x y) = productCreation ev hI (c.grading.val x) (d.grading.val y) := by
  refine ev.dense.induction_on y (isClosed_eq
    ((e).grading.val.continuous.comp (productCreation ev hI x).continuous)
    ((productCreation ev hI (c.grading.val x)).continuous.comp d.grading.val.continuous)) fun v => ?_
  rw [productCreation_apply, ← ev.grading, productCreation_apply, ← (q).grading, hΓ]

omit [CStarRing A] in
theorem productCreation_action (hG : ∀ g x y, E.E.act g (T x y) = T (c.E.act g x) (D.E.act g y))
    (g : G) (x : c.E.hilbert.V) (y : d.E.hilbert.V) :
    (e).E.act g (productCreation ev hI x y) = productCreation ev hI (c.E.act g x) (d.E.act g y) := by
  refine ev.dense.induction_on y (isClosed_eq
    (((e).E.act g).continuous.comp (productCreation ev hI x).continuous)
    ((productCreation ev hI (c.E.act g x)).continuous.comp (d.E.act g).continuous)) fun v => ?_
  rw [productCreation_apply, ← ev.action, productCreation_apply, ← (q).action, hG]

omit [CStarRing A] in
theorem productCreation_amp (P : E.E.hilbert.adjointable)
    (hP : ∀ x y, P.val (T x y) = T (c.operator.val x) y)
    (x : c.E.hilbert.V) (y : d.E.hilbert.V) :
    (fiberOperator E.E.hilbert t P).val (productCreation ev hI x y) = productCreation ev hI (c.operator.val x) y := by
  refine ev.dense.induction_on y (isClosed_eq
    ((fiberOperator E.E.hilbert t P).val.continuous.comp (productCreation ev hI x).continuous)
    (productCreation ev hI (c.operator.val x)).continuous) fun v => ?_
  rw [productCreation_apply, productCreation_apply]
  change (fiberOperator E.E.hilbert t P).val (evaluation E.E.hilbert t (T x v)) =
    evaluation E.E.hilbert t (T (c.operator.val x) v)
  rw [fiberOperator_apply, hP]

abbrev fiberAmp (E : ContinuousKasparovCycle α (sectionAction (J := I) γ)) (t : I)
    (P : E.E.hilbert.adjointable) : (fiberModule E.E.hilbert t).adjointable :=
  fiberOperator E.E.hilbert t P

omit [CStarRing A] in
theorem fiberAmp_apply (P : E.E.hilbert.adjointable) (x : E.E.hilbert.V) :
    (fiberAmp E t P).val (evaluation E.E.hilbert t x) = evaluation E.E.hilbert t (P.val x) :=
  fiberOperator_apply E.E.hilbert t P x

local notation "Mₜ" => fiberModule E.E.hilbert t
local notation "ρₜ" => fiberRepresentation t E.toKasparovCycle
local notation "Fₜ" => Subtype.val (fiberAmp E t E.operator)
local notation "νₜ" => evaluation E.E.hilbert t

omit [CStarRing A] in
theorem fiberProductPositive (P : E.E.hilbert.adjointable) (a : A)
    (hPos : ∃ k ∈ E.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := E.E.hilbert)
      (E.representation a * (P.val * E.operator.val + E.operator.val * P.val) * E.representation (star a) + k)) :
    ∃ k ∈ (Mₜ).compactOperators, KasparovCycle.IsPositiveOperator (M := Mₜ)
      (ρₜ a * ((fiberAmp E t P).val * Fₜ + Fₜ * (fiberAmp E t P).val) * ρₜ (star a) + k) := by
  obtain ⟨k, hk, hp⟩ := hPos
  let kA : E.E.hilbert.adjointable := ⟨k, E.E.hilbert.compactOperators_le_adjointable hk⟩
  let S : (Mₜ).V →L[𝕜] (Mₜ).V := ρₜ a * ((fiberAmp E t P).val * Fₜ +
    Fₜ * (fiberAmp E t P).val) * ρₜ (star a) + (fiberAmp E t kA).val
  refine ⟨(fiberAmp E t kA).val, fiberOperator_compact E.E.hilbert t hk, ?_⟩
  change ∀ v, IsPos ((Mₜ).inner v (S v))
  intro v
  refine (dense_evaluation E.E.hilbert t).induction_on v
    ((RealCStar.isClosed_isPos (Fact.out : IsCStar 𝕜 C)).preimage
      ((Mₜ).continuous_pairing.comp (continuous_id.prodMk S.continuous))) fun x => ?_
  have hS : S (νₜ x) = νₜ ((E.representation a *
      (P.val * E.operator.val + E.operator.val * P.val) * E.representation (star a) + k) x) := by
    change ρₜ a ((fiberAmp E t P).val (Fₜ (ρₜ (star a) (νₜ x))) +
        Fₜ ((fiberAmp E t P).val (ρₜ (star a) (νₜ x)))) + (fiberAmp E t kA).val (νₜ x) =
      νₜ (E.representation a (P.val (E.operator.val (E.representation (star a) x)) +
        E.operator.val (P.val (E.representation (star a) x))) + k x)
    simp only [fiberRep_apply,fiberAmp_apply,← map_add (νₜ)]
    rfl
  rw [hS,evaluation_inner]
  obtain ⟨b,hb⟩ := hp x
  exact ⟨b t, congrArg (fun f : C(I,C) => f t) hb⟩

omit [CStarRing A] in
private theorem productCreation_connection_eval (x : c.E.hilbert.V) (y : D.E.hilbert.V) :
    ((productCreation ev hI x).comp d.operator.val -
      (e).operator.val.comp (productCreation ev hI (c.grading.val x))) (ev.map y) =
      (q).map (((T x).comp D.operator.val - E.operator.val.comp (T (c.grading.val x))) y) := by
  have left : productCreation ev hI x (d.operator.val (ev.map y)) =
      (q).map (T x (D.operator.val y)) :=
    (congrArg (fun z : d.E.hilbert.V => productCreation ev hI x z) (ev.operator y).symm).trans
      (productCreation_apply ev hI x (D.operator.val y))
  have right : (e).operator.val (productCreation ev hI (c.grading.val x) (ev.map y)) =
      (q).map (E.operator.val (T (c.grading.val x) y)) :=
    (congrArg (fun z : (e).E.hilbert.V => (e).operator.val z)
      (productCreation_apply ev hI (c.grading.val x) y)).trans
      ((q).operator (T (c.grading.val x) y)).symm
  exact (congrArg₂ (fun a b : (e).E.hilbert.V => a - b) left right).trans ((map_sub (q).map _ _).symm)

omit [CStarRing A] in
theorem productCreation_connection
    (hK : ∀ x, (T x).comp D.operator.val - E.operator.val.comp (T (c.grading.val x)) ∈
      D.E.hilbert.mixedCompactOperators E.E.hilbert) (x : c.E.hilbert.V) :
    (productCreation ev hI x).comp d.operator.val -
      (e).operator.val.comp (productCreation ev hI (c.grading.val x)) ∈
      d.E.hilbert.mixedCompactOperators (e).E.hilbert :=
  mixedCompact_of_evaluation (P := D.E.hilbert) (Q := E.E.hilbert) (M := d.E.hilbert)
    (N := (e).E.hilbert) (t := t) ev.map (q).map ev.dense (q).dense ev.inner (q).inner ev.right (q).right
    (hK x) (productCreation_connection_eval ev hI x)

omit [CStarRing A] in
include ev in
theorem fiberProductRight
    (h : KasparovCycle.IsKasparovProduct c.toKasparovCycle D.toKasparovCycle E.toKasparovCycle)
    (hd : star d.operator = d.operator) :
    KasparovCycle.IsKasparovProduct c.toKasparovCycle d.toKasparovCycle (e).toKasparovCycle := by
  obtain ⟨hc, -, he, T, hI, hD, hR, hΓ, hG, hK, P, hP, hPos⟩ := h
  exact ⟨hc, hd, fiberSA E t he, productCreation ev hI, productCreation_inner ev hI,
    productCreation_dense ev hI hD, productCreation_rep ev hI hR, productCreation_grade ev hI hΓ,
    productCreation_action ev hI hG, productCreation_connection ev hI hK,
    fiberOperator E.E.hilbert t P, productCreation_amp ev hI P hP,
    fun a => fiberProductPositive (E := E) (t := t) P a (hPos a)⟩

end Bost.KK.Fiber
