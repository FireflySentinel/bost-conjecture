module

public import Bost.Analytic.KasparovGroupConjugation
public import Bost.Analytic.KasparovConjugateRestriction
public import Bost.LocallyCompact.HaarDescentCompactKernel
public import Bost.LocallyCompact.KasparovContinuousOperatorPath
public import Mathlib.Tactic.Group

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Analytic.ContinuousKasparovCycle


variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : ContinuousKasparovCycle α β)

omit [IsTopologicalGroup G] in
private theorem translateGroup (g h : G) (T : c.E.hilbert.V →L[ℂ] c.E.hilbert.V) :
    c.E.translateMap (g * h) T = c.E.translateMap g (c.E.translateMap h T) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [c.E.translateMap_apply, mul_inv_rev, c.E.act_mul]

theorem continuous_translatedDefect (u : G) (a : A) :
    Continuous (fun g => (c.E.translateMap g (c.E.translateMap u c.operator.val) -
      c.E.translateMap u c.operator.val) * c.representation a) := by
  let d (g : G) := (c.E.translateMap g c.operator.val - c.operator.val) * c.representation (α u⁻¹ a)
  have hd : Continuous d := c.continuous_equivariance_defect _
  have hg : Continuous fun g : G => u⁻¹ * g * u := (continuous_const.mul continuous_id).mul continuous_const
  refine ((c.E.translateMap u).continuous.comp (hd.comp hg)).congr ?_
  intro g
  change c.E.translateMap u ((c.E.translateMap (u⁻¹ * g * u) c.operator.val - c.operator.val)
    * c.representation (α u⁻¹ a)) = _
  rw [c.E.translateMap_mul, map_sub, c.representation_equivariant, ← α.mul_apply, mul_inv_cancel,
    α.one_apply, ← c.translateGroup, show u * (u⁻¹ * g * u) = g * u by group, c.translateGroup]

def conjugatedCycle (u : G) : ContinuousKasparovCycle α β where
  toKasparovCycle := c.toKasparovCycle.ofOperator (c.toKasparovCycle.conjugatedOperator u)
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect a := by
    change Continuous (fun g => (c.E.translateMap g (c.toKasparovCycle.conjugatedOperator u).val.val -
      (c.toKasparovCycle.conjugatedOperator u).val.val) * c.representation a)
    rw [c.toKasparovCycle.conjugatedOperator_apply]
    exact c.continuous_translatedDefect u a

variable [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(I, B)]

def conjugatedOperatorHomotopy (u : G) : ContinuousKasparovHomotopy c (c.conjugatedCycle u) := by
  let P := c.toKasparovCycle.conjugatedOperatorPath u
  have hb (a : A) : Continuous fun z : G × I =>
      (c.E.translateMap z.1 (P z.2).val.val - (P z.2).val.val) * c.representation a := by
    let T (g : G) := (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a
    let U (g : G) := (c.E.translateMap g (c.E.translateMap u c.operator.val) -
      c.E.translateMap u c.operator.val) * c.representation a
    have hT : Continuous T := c.continuous_equivariance_defect a
    have hU : Continuous U := c.continuous_translatedDefect u a
    have hdiff : Continuous (fun g => U g - T g) := by
      simp only [sub_eq_add_neg]
      exact hU.add hT.neg
    let t (z : G × I) : ℂ := (z.2.val : ℝ)
    have ht : Continuous t := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
    refine ((hT.comp continuous_fst).add (ht.smul (hdiff.comp continuous_fst))).congr ?_
    intro z
    change T z.1 + t z • (U z.1 - T z.1) =
      (c.E.translateMap z.1 (c.operator.val + t z • (c.E.translateMap u c.operator.val - c.operator.val)) -
        (c.operator.val + t z • (c.E.translateMap u c.operator.val - c.operator.val))) * c.representation a
    simp only [T, U, map_add, map_smul, map_sub, sub_mul, add_mul, smul_mul_assoc, smul_sub]
    abel
  let Q := c.realizeContinuousOperatorPath P hb
  refine ⟨Q, ?_, ?_⟩
  · change KasparovFiberEvaluation (c.toKasparovCycle.realizeOperatorHomotopy P) 0 c.toKasparovCycle
    simpa only [P.source, KasparovCycle.ofOperator_operatorPoint] using
      c.toKasparovCycle.realizeOperatorEvaluation P 0
  · change KasparovFiberEvaluation (c.toKasparovCycle.realizeOperatorHomotopy P) 1
      (c.toKasparovCycle.ofOperator (c.toKasparovCycle.conjugatedOperator u))
    simpa only [P.target] using c.toKasparovCycle.realizeOperatorEvaluation P 1

section Restriction

variable {J : Type*} [Group J] [TopologicalSpace J] (q : J →* G) (hq : Continuous q) (u : G)

include hq in
theorem continuous_conjugateGroupHom : Continuous (conjugateGroupHom u q) :=
  (continuous_const.mul hq).mul continuous_const

variable [α.PreservesStar] [β.PreservesStar]

def transportContinuousConjugateRestriction :
    ContinuousKasparovCycle (α.pullbackGroup (conjugateGroupHom u q)) (β.pullbackGroup (conjugateGroupHom u q)) where
  toKasparovCycle := c.toKasparovCycle.transportConjugateRestriction u q
  continuous_domain := c.continuous_domain.pullbackGroup _ (continuous_conjugateGroupHom q hq u)
  continuous_codomain := c.continuous_codomain.pullbackGroup _ (continuous_conjugateGroupHom q hq u)
  continuous_module := ⟨fun x => (c.continuous_module.continuous_orbit x).comp hq⟩
  continuous_equivariance_defect a := by
    let d := c.toKasparovCycle.transportConjugateRestriction u q
    have ht (j : J) : d.E.translateMap j d.operator.val = c.E.translateMap (q j) c.operator.val := by
      apply ContinuousLinearMap.ext
      intro x
      change c.E.act (q j) (c.operator.val (c.E.act (q j⁻¹) x)) =
        c.E.act (q j) (c.operator.val (c.E.act (q j)⁻¹ x))
      rw [map_inv]
    apply ((c.continuous_equivariance_defect (α u⁻¹ a)).comp hq).congr
    intro j
    change (c.E.translateMap (q j) c.operator.val - c.operator.val) * c.representation (α u⁻¹ a) =
      ((show c.E.hilbert.V →L[ℂ] c.E.hilbert.V from d.E.translateMap j d.operator.val) - c.operator.val) *
        c.representation (α u⁻¹ a)
    rw [ht]

def continuousConjugateRestrictionHomotopy :
    ContinuousKasparovHomotopy (c.pullbackGroup _ (continuous_conjugateGroupHom q hq u))
      (c.transportContinuousConjugateRestriction q hq u) := by
  let q' := conjugateGroupHom u q
  let H := (c.conjugatedOperatorHomotopy u).pullbackGroup q' (continuous_conjugateGroupHom q hq u)
  let P := c.toKasparovCycle.conjugateRestrictionHomotopy u q
  exact ⟨H.pathCycle, P.start, P.finish⟩

end Restriction

end Bost.Analytic.ContinuousKasparovCycle
