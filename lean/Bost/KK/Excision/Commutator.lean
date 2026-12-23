module

public import Bost.KK.Excision.Symmetry
public import Bost.Analytic.KasparovCompactIdeal

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap Bost.Analytic
open scoped CStarAlgebra ComplexOrder

namespace Bost.KK.Excision.Core

universe u

variable {J A Q : Type u} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra Q] (E : Core J A Q) [PartialOrder J] [StarOrderedRing J]

theorem compact_of_isAdjoint {T S : E.module.V →L[ℂ] E.module.V}
    (hT : T ∈ E.module.compactOperators) (h : E.module.IsAdjoint T S) :
    S ∈ E.module.compactOperators := by
  let T' : E.module.adjointable := ⟨T, S, h⟩
  have hs : (star T').val = S := (E.module.isAdjoint_star T').unique h
  have hm := E.module.star_mem_compactIdeal (T := T') ((E.module.mem_compactIdeal _).mpr hT)
  rw [E.module.mem_compactIdeal, hs] at hm
  exact hm

theorem right_single (z : Unitization ℂ Q) (j b : J) :
    E.single z (j * b) = E.module.right b (E.single z j) := by
  rw [single_apply, single_apply, state_right]
  refine congrArg E.state (Prod.ext (MulZeroClass.zero_mul b).symm ?_)
  change Finsupp.single z (j * b) =
    Finsupp.mapRange.linearMap ((LinearMap.mul ℂ J).flip b) (Finsupp.single z j)
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  rfl

theorem rightLinear_incJ : E.RightLinear E.incJ := fun j b => (E.right_incJ b j).symm

theorem rightLinear_isoW (t : ℝ) : E.RightLinear (E.isoW t) := fun j b => (E.right_isoW t b j).symm

theorem rightLinear_rep (c : A × Q) {T : J →L[ℂ] E.module.V} (hT : E.RightLinear T) :
    E.RightLinear ((E.rep c).val.comp T) := fun j b => by
  change (E.rep c).val (T (j * b)) = E.module.right b ((E.rep c).val (T j))
  have h : E.module.IsAdjoint (E.rep c).val (star (E.rep c)).val := E.module.isAdjoint_star _
  rw [hT, h.rightLinear]

def defect (q : Q) : J →L[ℂ] E.module.V :=
  E.single (q : Unitization ℂ Q) - E.incH.comp (E.act (E.lift q))

theorem defect_apply (q : Q) (j : J) :
    E.defect q j = E.single (q : Unitization ℂ Q) j - E.incH (E.act (E.lift q) j) := rfl

theorem rightLinear_defect (q : Q) : E.RightLinear (E.defect q) := fun j b => by
  rw [defect_apply, defect_apply, map_sub, right_single, act_right, ← E.right_incH]

theorem defect_small (q : Q) : E.Small (E.defect q) := by
  have hp : E.p (E.lift (star q * q) - star (E.lift q) * E.lift q) = 0 := by
    rw [map_sub, E.proj_lift, map_mul, map_star, E.proj_lift, sub_self]
  let n : J := E.down _ hp
  have hn : E.i n = E.lift (star q * q) - star (E.lift q) * E.lift q := E.i_down _ _
  have hin (j k : J) : E.module.inner (E.defect q j) (E.defect q k) = star j * (n * k) := by
    have hl : E.lift (star q) = star (E.lift q) := E.lift_star q
    have h1 : E.module.inner (E.single (q : Unitization ℂ Q) j) (E.single (q : Unitization ℂ Q) k) =
        star j * E.act (E.lift (star q * q)) k := by
      rw [single_apply, single_apply, state_inner, pair_apply, star_zero, MulZeroClass.zero_mul,
        zero_add, pairS_single, ← Unitization.inr_star, ← Unitization.inr_mul, mult_inr]
    have h2 : E.module.inner (E.single (q : Unitization ℂ Q) j) (E.incH (E.act (E.lift q) k)) =
        star j * E.act (star (E.lift q) * E.lift q) k := by
      have h : E.incH (E.act (E.lift q) k) = E.single 1 (E.act (E.lift q) k) := rfl
      rw [h, single_apply, single_apply, state_inner, pair_apply, star_zero, MulZeroClass.zero_mul,
        zero_add, pairS_single, _root_.mul_one, ← Unitization.inr_star, mult_inr, hl, ← act_mul]
    have h3 : E.module.inner (E.incH (E.act (E.lift q) j)) (E.single (q : Unitization ℂ Q) k) =
        star j * E.act (star (E.lift q) * E.lift q) k := by
      rw [inner_incH]
      have h : E.adjH (E.single (q : Unitization ℂ Q) k) = E.act (E.lift q) k := by
        rw [single_apply, adjH_state, compH, Finsupp.lsum_single, ContinuousLinearMap.coe_coe,
          mult_inr]
      rw [h, star_act, ← act_mul]
    have h4 : E.module.inner (E.incH (E.act (E.lift q) j)) (E.incH (E.act (E.lift q) k)) =
        star j * E.act (star (E.lift q) * E.lift q) k := by
      rw [inner_incH, adjH_incH, star_act, ← act_mul]
    rw [defect_apply, defect_apply, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3,
      h4, sub_self, sub_zero, ← mul_sub, ← sub_apply, ← map_sub, ← hn, act_incl]
  have hu := CStarAlgebra.increasingApproximateUnit J
  have hne : Tendsto (fun e => ‖n * e - n‖) (CStarAlgebra.approximateUnit J) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hu.tendsto_mul_left n)
  have hb : Tendsto (fun e => Real.sqrt (2 * ‖n * e - n‖)) (CStarAlgebra.approximateUnit J)
      (𝓝 0) := by
    simpa using (hne.const_mul 2).sqrt
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb)
  filter_upwards [hu.eventually_norm] with e he
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun k => ?_
  have hs : (E.defect q).comp (ContinuousLinearMap.mul ℂ J e) k - E.defect q k =
      E.defect q (e * k - k) := by
    rw [map_sub]
    rfl
  rw [sub_apply, hs]
  let w := e * k - k
  have hw : ‖w‖ ≤ 2 * ‖k‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h : ‖e * k‖ ≤ ‖k‖ := (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (_root_.one_mul _))
    linarith
  have hnw : ‖n * w‖ ≤ ‖n * e - n‖ * ‖k‖ := by
    have h : n * w = (n * e - n) * k := by
      rw [show w = e * k - k from rfl, mul_sub, sub_mul, _root_.mul_assoc]
    rw [h]
    exact norm_mul_le _ _
  apply le_of_sq_le_sq _ (by positivity)
  change ‖E.defect q w‖ ^ 2 ≤ _
  rw [← E.module.inner_norm, hin, mul_pow, Real.sq_sqrt (by positivity)]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  refine (mul_le_mul hw hnw (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem small_incJ_act {a : A} (h : ∃ k, E.i k = a) : E.Small (E.incJ.comp (E.act a)) := by
  obtain ⟨k, rfl⟩ := h
  have he : E.act (E.i k) = ContinuousLinearMap.mul ℂ J k :=
    ContinuousLinearMap.ext fun j => E.act_incl k j
  rw [he]
  exact E.small_comp_mul _ _

theorem small_incH_act {a : A} (h : ∃ k, E.i k = a) : E.Small (E.incH.comp (E.act a)) := by
  obtain ⟨k, rfl⟩ := h
  have he : E.act (E.i k) = ContinuousLinearMap.mul ℂ J k :=
    ContinuousLinearMap.ext fun j => E.act_incl k j
  rw [he]
  exact E.small_comp_mul _ _

def gap (c : A × Q) (t : ℝ) (b : A) : J →L[ℂ] E.module.V :=
  (E.rep c).val.comp (E.isoW t) - (E.isoW t).comp (E.act b)

theorem gap_eq (c : A × Q) (t : ℝ) (b : A) :
    E.gap c t b = (coef (-t) : ℂ) • E.incJ.comp (E.act (c.1 - b)) +
      (coef t : ℂ) • (E.defect c.2 + E.incH.comp (E.act (E.lift c.2 - b))) := by
  refine ContinuousLinearMap.ext fun j => ?_
  simp only [gap, isoW, defect, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul, map_sub, rep_incJ, rep_incH]
  module

theorem rightLinear_gap (c : A × Q) (t : ℝ) (b : A) : E.RightLinear (E.gap c t b) := fun j k => by
  rw [gap, _root_.sub_apply, _root_.sub_apply, map_sub,
    E.rightLinear_rep c (E.rightLinear_isoW t) j k]
  refine congrArg _ ?_
  change E.isoW t (E.act b (j * k)) = E.module.right k (E.isoW t (E.act b j))
  rw [act_right, E.right_isoW]

structure Good (c : A × Q) (t : ℝ) (b : A) : Prop where
  left : coef (-t) = 0 ∨ ∃ k, E.i k = c.1 - b
  right : coef t = 0 ∨ ∃ k, E.i k = E.lift c.2 - b

theorem gap_small {c : A × Q} {t : ℝ} {b : A} (h : E.Good c t b) : E.Small (E.gap c t b) := by
  rw [gap_eq]
  refine E.small_add ?_ ?_
  · rcases h.left with h0 | hk
    · rw [h0, Complex.ofReal_zero, zero_smul]
      exact E.small_zero
    · exact E.small_smul _ (E.small_incJ_act hk)
  · rcases h.right with h0 | hk
    · rw [h0, Complex.ofReal_zero, zero_smul]
      exact E.small_zero
    · exact E.small_smul _ (E.small_add (E.defect_small _) (E.small_incH_act hk))

def gapAdj (c : A × Q) (t : ℝ) (b : A) : E.module.V →L[ℂ] J :=
  (E.adjW t).comp (E.rep c).val - (E.act b).comp (E.adjW t)

theorem rep_adjoint (c : A × Q) :
    E.module.IsAdjoint (E.rep c).val (E.rep (star c)).val := by
  have h : star (E.rep c) = E.rep (star c) := (map_star E.rep c).symm
  rw [← h]
  exact E.module.isAdjoint_star _

theorem inner_gap (c : A × Q) (t : ℝ) (b : A) (j : J) (v : E.module.V) :
    E.module.inner (E.gap (star c) t (star b) j) v = star j * E.gapAdj c t b v := by
  have h1 : E.module.inner ((E.rep (star c)).val (E.isoW t j)) v =
      star j * E.adjW t ((E.rep c).val v) := by
    have h := E.rep_adjoint (star c) (E.isoW t j) v
    rw [star_star] at h
    rw [h, inner_isoW]
  have h2 : E.module.inner (E.isoW t (E.act (star b) j)) v =
      star j * E.act b (E.adjW t v) := by
    rw [inner_isoW, star_act, star_star]
  change E.module.inner ((E.rep (star c)).val (E.isoW t j) - E.isoW t (E.act (star b) j)) v =
    star j * (E.adjW t ((E.rep c).val v) - E.act b (E.adjW t v))
  rw [inner_sub_left, h1, h2, mul_sub]

theorem commutator_compact {c : A × Q} {t : ℝ} {b : A} (h : E.Good c t b)
    (h' : E.Good (star c) t (star b)) :
    (E.symm t).comp (E.rep c).val - (E.rep c).val.comp (E.symm t) ∈ E.module.compactOperators := by
  have hD : (E.gap c t b).comp (E.adjW t) ∈ E.module.compactOperators :=
    E.comp_mem_compact _ (E.isoW t) _ (E.rightLinear_gap _ _ _) (E.gap_small h)
      (E.inner_isoW t)
  have hD' : (E.gap (star c) t (star b)).comp (E.adjW t) ∈ E.module.compactOperators :=
    E.comp_mem_compact _ (E.isoW t) _ (E.rightLinear_gap _ _ _) (E.gap_small h')
      (E.inner_isoW t)
  have hW : (E.isoW t).comp (E.gapAdj c t b) ∈ E.module.compactOperators := by
    refine E.compact_of_isAdjoint hD' fun v w => ?_
    change E.module.inner (E.gap (star c) t (star b) (E.adjW t v)) w =
      E.module.inner v (E.isoW t (E.gapAdj c t b w))
    rw [inner_gap, ← E.module.inner_star (E.isoW t (E.gapAdj c t b w)) v, inner_isoW,
      StarMul.star_mul, star_star]
  have he : (E.symm t).comp (E.rep c).val - (E.rep c).val.comp (E.symm t) =
      (-2 : ℂ) • ((E.isoW t).comp (E.gapAdj c t b) - (E.gap c t b).comp (E.adjW t)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [symm, proj, gap, gapAdj, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, id_apply, map_sub, map_smul]
    module
  rw [he]
  exact E.module.compactOperators.smul_mem _ (E.module.compactOperators.sub_mem hW hD)

omit [PartialOrder J] [StarOrderedRing J] in
theorem good_left (c : A × Q) : E.Good c (-1) c.1 where
  left := Or.inr ⟨0, by rw [map_zero, sub_self]⟩
  right := Or.inl (by rw [coef, show ((1 : ℝ) + -1) / 2 = 0 by ring, Real.sqrt_zero])

omit [PartialOrder J] [StarOrderedRing J] in
theorem good_right (c : A × Q) : E.Good c 1 (E.lift c.2) where
  left := Or.inl (by rw [coef, show ((1 : ℝ) + -1) / 2 = 0 by ring, Real.sqrt_zero])
  right := Or.inr ⟨0, by rw [map_zero, sub_self]⟩

omit [PartialOrder J] [StarOrderedRing J] in
theorem good_middle (c : A × Q) (t : ℝ) (h : E.p c.1 = c.2) : E.Good c t (E.lift c.2) where
  left := Or.inr ((E.exact _).mp (by rw [map_sub, E.proj_lift, h, sub_self]))
  right := Or.inr ⟨0, by rw [map_zero, sub_self]⟩

theorem symm_commutator_compact (c : A × Q) {t : ℝ} (h : t = -1 ∨ t = 1 ∨ E.p c.1 = c.2) :
    (E.symm t).comp (E.rep c).val - (E.rep c).val.comp (E.symm t) ∈ E.module.compactOperators := by
  rcases h with h | h | h
  · subst h
    exact E.commutator_compact (E.good_left c) (E.good_left (star c))
  · subst h
    refine E.commutator_compact (E.good_right c) ?_
    have hs : star (E.lift c.2) = E.lift (star c).2 := (E.lift_star c.2).symm
    rw [hs]
    exact E.good_right (star c)
  · have hs : E.p (star c).1 = (star c).2 := by
      change E.p (star c.1) = star c.2
      rw [map_star, h]
    have he : star (E.lift c.2) = E.lift (star c).2 := (E.lift_star c.2).symm
    refine E.commutator_compact (E.good_middle c t h) ?_
    rw [he]
    exact E.good_middle (star c) t hs

theorem symm_commute_of_gap_zero {c : A × Q} {t : ℝ} {b : A} (h : E.gap c t b = 0)
    (h' : E.gap (star c) t (star b) = 0) :
    (E.symm t).comp (E.rep c).val = (E.rep c).val.comp (E.symm t) := by
  have ha : E.gapAdj c t b = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv := E.inner_gap c t b (E.gapAdj c t b v) v
    have h0 : E.module.inner (E.gap (star c) t (star b) (E.gapAdj c t b v)) v = 0 := by
      rw [h', zero_apply, ← E.module.inner_star, show E.module.inner v 0 = 0 from
        map_zero (E.module.innerCLM v), star_zero]
    rw [h0] at hv
    exact star_mul_self_eq_zero.mp hv.symm
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := DFunLike.congr_fun h (E.adjW t v)
  have h2 := DFunLike.congr_fun ha v
  simp only [gap, gapAdj, _root_.sub_apply, ContinuousLinearMap.comp_apply, zero_apply,
    sub_eq_zero] at h1 h2
  simp only [symm, proj, ContinuousLinearMap.comp_apply, _root_.sub_apply, id_apply,
    _root_.smul_apply, map_sub, map_smul]
  rw [h1, h2]

theorem symm_commute_left (c : A × Q) :
    (E.symm (-1)).comp (E.rep c).val = (E.rep c).val.comp (E.symm (-1)) := by
  have h (d : A × Q) : E.gap d (-1) d.1 = 0 := by
    have h0 : coef (-1) = 0 := by
      rw [coef, show ((1 : ℝ) + -1) / 2 = 0 by ring, Real.sqrt_zero]
    rw [gap_eq, h0, sub_self, map_zero, ContinuousLinearMap.comp_zero, smul_zero,
      Complex.ofReal_zero, zero_smul, add_zero]
  exact E.symm_commute_of_gap_zero (h c) (h (star c))

theorem symm_commute_right (a : A) :
    (E.symm 1).comp (E.rep (a, 0)).val = (E.rep (a, 0)).val.comp (E.symm 1) := by
  have h (x : A) : E.gap (x, 0) 1 0 = 0 := by
    have h0 : coef (-1) = 0 := by
      rw [coef, show ((1 : ℝ) + -1) / 2 = 0 by ring, Real.sqrt_zero]
    have hd : E.defect 0 = 0 := by
      refine ContinuousLinearMap.ext fun j => ?_
      have h1 : E.single ((0 : Q) : Unitization ℂ Q) j = 0 := by
        rw [Unitization.inr_zero, map_zero, zero_apply]
      have h2 : E.act (E.lift 0) j = 0 := by rw [map_zero, map_zero, zero_apply]
      rw [defect_apply, h1, h2, map_zero, sub_zero, zero_apply]
    rw [gap_eq, h0, Complex.ofReal_zero, zero_smul, zero_add]
    change (coef 1 : ℂ) • (E.defect 0 + E.incH.comp (E.act (E.lift 0 - 0))) = 0
    rw [hd, map_zero, sub_zero, map_zero, ContinuousLinearMap.comp_zero, add_zero, smul_zero]
  have hs : star ((a, 0) : A × Q) = (star a, 0) := Prod.ext rfl (star_zero Q)
  exact E.symm_commute_of_gap_zero (h a) (by rw [hs, star_zero]; exact h (star a))

end Bost.KK.Excision.Core
