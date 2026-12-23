module

public import Bost.Almost.InducedModule
public import Bost.Analytic.HilbertModuleCompact

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open Set Topology Filter
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) {B : Type*} [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ K B}
    [β.PreservesStar] (E : EquivariantHilbertModule β)

structure InducedOperatorField where
  operator : G → E.hilbert.V →L[ℂ] E.hilbert.V
  continuous_apply : Continuous fun z : G × E.hilbert.V => operator z.1 z.2
  normBound : ℝ
  normBound_nonneg : 0 ≤ normBound
  norm_le : ∀ g, ‖operator g‖ ≤ normBound
  covariance : ∀ (g : G) (k : K) x, operator (g*k) (E.act k⁻¹ x) = E.act k⁻¹ (operator g x)

namespace InducedOperatorField

variable {K E} (T : InducedOperatorField K E)

def mapSection (x : InducedSections K E) : InducedSections K E := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g => T.operator g (x.val g)) (T.continuous_apply.comp (continuous_id.prodMk x.val.continuous))
    (T.normBound*‖x‖) (fun g => ((T.operator g).le_opNorm _).trans
      (mul_le_mul (T.norm_le g) (inducedSection_norm_apply_le K E x g) (norm_nonneg _) T.normBound_nonneg))
  refine ⟨f,⟨fun g k => ?_,((inducedSection_vanishes K E x).const_mul T.normBound T.normBound_nonneg
    (fun _ => norm_nonneg _)).mono fun g => ?_⟩⟩
  · change T.operator (g*k) (x.val (g*k)) = E.act k⁻¹ (T.operator g (x.val g))
    rw [inducedSection_apply_mul K E,T.covariance]
  · exact ((T.operator g).le_opNorm _).trans (mul_le_mul_of_nonneg_right (T.norm_le g) (norm_nonneg _))

omit [β.PreservesStar] in
omit [IsTopologicalGroup G] in
@[simp] theorem mapSection_apply (x : InducedSections K E) (g : G) :
    (T.mapSection x).val g = T.operator g (x.val g) := rfl

def toCLM : InducedSections K E →L[ℂ] InducedSections K E :=
  LinearMap.mkContinuous
    { toFun := T.mapSection
      map_add' x y := Subtype.ext (BoundedContinuousFunction.ext fun g => map_add (T.operator g) (x.val g) (y.val g))
      map_smul' c x := Subtype.ext (BoundedContinuousFunction.ext fun g => map_smul (T.operator g) c (x.val g)) }
    T.normBound (fun x => (BoundedContinuousFunction.norm_le (mul_nonneg T.normBound_nonneg (norm_nonneg _))).mpr
      (fun g => ((T.operator g).le_opNorm _).trans (mul_le_mul (T.norm_le g) (inducedSection_norm_apply_le K E x g)
        (norm_nonneg _) T.normBound_nonneg)))

omit [β.PreservesStar] in
omit [IsTopologicalGroup G] in
@[simp] theorem toCLM_apply (x : InducedSections K E) (g : G) :
    (T.toCLM x).val g = T.operator g (x.val g) := rfl

omit [β.PreservesStar] in
omit [IsTopologicalGroup G] in
theorem toCLM_norm_le : ‖T.toCLM‖ ≤ T.normBound :=
  ContinuousLinearMap.opNorm_le_bound _ T.normBound_nonneg fun x =>
    (BoundedContinuousFunction.norm_le (mul_nonneg T.normBound_nonneg (norm_nonneg _))).mpr
      (fun g => ((T.operator g).le_opNorm _).trans (mul_le_mul (T.norm_le g) (inducedSection_norm_apply_le K E x g)
        (norm_nonneg _) T.normBound_nonneg))

omit [IsTopologicalGroup G] in
theorem toCLM_isAdjoint (S : InducedOperatorField K E) (h : ∀ g, E.hilbert.IsAdjoint (T.operator g) (S.operator g)) :
    (inducedHilbertModule K E).IsAdjoint T.toCLM S.toCLM := by
  intro x y
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro g
  exact h g (x.val g) (y.val g)

def toAdjointable (S : InducedOperatorField K E) (h : ∀ g, E.hilbert.IsAdjoint (T.operator g) (S.operator g)) :
    (inducedHilbertModule K E).adjointable :=
  ⟨T.toCLM,S.toCLM,T.toCLM_isAdjoint S h⟩

end InducedOperatorField

def inducedRankOneField (x y : InducedSections K E) : InducedOperatorField K E where
  operator g := E.hilbert.rankOne (x.val g) (y.val g)
  continuous_apply := by
    have hL : Continuous fun z : G × E.hilbert.V => E.hilbert.inner (y.val z.1) z.2 :=
      E.hilbert.continuous_pairing.comp ((y.val.continuous.comp continuous_fst).prodMk continuous_snd)
    exact (E.hilbert.right.continuous.comp hL).clm_apply (x.val.continuous.comp continuous_fst)
  normBound := ‖x‖*‖y‖
  normBound_nonneg := by positivity
  norm_le g := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    rw [E.hilbert.rankOne_apply]
    calc
      ‖E.hilbert.right (E.hilbert.inner (y.val g) z) (x.val g)‖ ≤ ‖E.hilbert.inner (y.val g) z‖ * ‖x.val g‖ := E.hilbert.right_bound _ _
      _ ≤ (‖y.val g‖ * ‖z‖) * ‖x.val g‖ := mul_le_mul_of_nonneg_right (E.hilbert.inner_bound _ _) (norm_nonneg _)
      _ = (‖x.val g‖ * ‖y.val g‖)*‖z‖ := by ring
      _ ≤ (‖x‖*‖y‖)*‖z‖ := by gcongr; exact inducedSection_norm_apply_le K E x g; exact inducedSection_norm_apply_le K E y g
  covariance g k z := by
    change E.hilbert.right (E.hilbert.inner (y.val (g*k)) (E.act k⁻¹ z)) (x.val (g*k)) =
      E.act k⁻¹ (E.hilbert.right (E.hilbert.inner (y.val g) z) (x.val g))
    rw [inducedSection_apply_mul K E,inducedSection_apply_mul K E,E.act_inner,E.act_right]

omit [IsTopologicalGroup G] in
@[simp] theorem inducedRankOneField_toCLM (x y : InducedSections K E) :
    (inducedRankOneField K E x y).toCLM = (inducedHilbertModule K E).rankOne x y :=
  ContinuousLinearMap.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

end Bost.Lafforgue.Dirac
