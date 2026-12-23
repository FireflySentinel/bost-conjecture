module

public import Bost.KK.Excision.Action
public import Bost.Analytic.HilbertModuleCompact
public import Bost.Analytic.HilbertModuleComplete
public import Bost.Analytic.HilbertModuleMixedCompact

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap Bost.Analytic
open scoped CStarAlgebra ComplexOrder

namespace Bost.KK.Excision.Core

universe u v

variable {J A Q : Type u} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra Q] (E : Core J A Q) [PartialOrder J] [StarOrderedRing J]

theorem inner_add_left (a b c : E.module.V) :
    E.module.inner (a + b) c = E.module.inner a c + E.module.inner b c := by
  rw [← E.module.inner_star, E.module.inner_add, star_add, E.module.inner_star,
    E.module.inner_star]

theorem inner_smul_left (r : ℂ) (a b : E.module.V) :
    E.module.inner (r • a) b = star r • E.module.inner a b := by
  rw [← E.module.inner_star, E.module.inner_smul, star_smul, E.module.inner_star]

theorem inner_sub_left (a b c : E.module.V) :
    E.module.inner (a - b) c = E.module.inner a c - E.module.inner b c := by
  rw [sub_eq_add_neg, inner_add_left, ← neg_one_smul ℂ b, inner_smul_left, star_neg, star_one,
    neg_one_smul, ← sub_eq_add_neg]

theorem inner_sub_right (a b c : E.module.V) :
    E.module.inner a (b - c) = E.module.inner a b - E.module.inner a c :=
  map_sub (E.module.innerCLM a) b c

theorem eq_of_inner_left (v w : E.module.V)
    (h : ∀ z, E.module.inner v z = E.module.inner w z) : v = w :=
  E.eq_of_inner_state v w fun _ => h _

def coef (s : ℝ) : ℝ := Real.sqrt ((1 + s) / 2)

theorem coef_sq {s : ℝ} (h : -1 ≤ s) : coef s ^ 2 = (1 + s) / 2 :=
  Real.sq_sqrt (by linarith)

theorem continuous_coef : Continuous coef := Real.continuous_sqrt.comp (by fun_prop)

def isoW (t : ℝ) : J →L[ℂ] E.module.V :=
  (coef (-t) : ℂ) • E.incJ + (coef t : ℂ) • E.incH

def adjW (t : ℝ) : E.module.V →L[ℂ] J :=
  (coef (-t) : ℂ) • E.adjJ + (coef t : ℂ) • E.adjH

theorem inner_isoW (t : ℝ) (j : J) (v : E.module.V) :
    E.module.inner (E.isoW t j) v = star j * E.adjW t v := by
  simp only [isoW, adjW, _root_.add_apply, _root_.smul_apply, inner_add_left, inner_smul_left,
    inner_incJ, inner_incH, mul_add, mul_smul_comm, RCLike.star_def, Complex.conj_ofReal]

theorem adjW_isoW {t : ℝ} (h₁ : -1 ≤ t) (h₂ : t ≤ 1) (j : J) : E.adjW t (E.isoW t j) = j := by
  simp only [isoW, adjW, _root_.add_apply, _root_.smul_apply, map_add, map_smul, adjJ_incJ,
    adjJ_incH, adjH_incJ, adjH_incH, smul_zero, add_zero, zero_add, smul_smul, ← add_smul,
    ← pow_two]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, coef_sq (by linarith : -1 ≤ -t), coef_sq h₁,
    show (1 + -t) / 2 + (1 + t) / 2 = 1 by ring, Complex.ofReal_one, one_smul]

theorem right_isoW (t : ℝ) (b j : J) : E.module.right b (E.isoW t j) = E.isoW t (j * b) := by
  simp only [isoW, _root_.add_apply, _root_.smul_apply, map_add, map_smul, right_incJ,
    right_incH]

def proj (t : ℝ) : E.module.V →L[ℂ] E.module.V := (E.isoW t).comp (E.adjW t)

theorem inner_proj (t : ℝ) (v w : E.module.V) :
    E.module.inner (E.proj t v) w = E.module.inner v (E.proj t w) := by
  change E.module.inner (E.isoW t (E.adjW t v)) w = E.module.inner v (E.isoW t (E.adjW t w))
  rw [inner_isoW, ← E.module.inner_star (E.isoW t (E.adjW t w)) v, inner_isoW,
    StarMul.star_mul, star_star]

theorem proj_proj {t : ℝ} (h₁ : -1 ≤ t) (h₂ : t ≤ 1) (v : E.module.V) :
    E.proj t (E.proj t v) = E.proj t v := by
  change E.isoW t (E.adjW t (E.isoW t (E.adjW t v))) = E.isoW t (E.adjW t v)
  rw [E.adjW_isoW h₁ h₂]

def symm (t : ℝ) : E.module.V →L[ℂ] E.module.V :=
  ContinuousLinearMap.id ℂ E.module.V - (2 : ℂ) • E.proj t

theorem symm_apply (t : ℝ) (v : E.module.V) : E.symm t v = v - (2 : ℂ) • E.proj t v := rfl

theorem inner_symm (t : ℝ) (v w : E.module.V) :
    E.module.inner (E.symm t v) w = E.module.inner v (E.symm t w) := by
  rw [symm_apply, symm_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    E.module.inner_smul, inner_proj, show star (2 : ℂ) = 2 from map_ofNat (starRingEnd ℂ) 2]

theorem symm_symm {t : ℝ} (h₁ : -1 ≤ t) (h₂ : t ≤ 1) (v : E.module.V) :
    E.symm t (E.symm t v) = v := by
  simp only [symm_apply, map_sub, map_smul, E.proj_proj h₁ h₂]
  module

def symmAdj (t : ℝ) : E.module.adjointable := ⟨E.symm t, E.symm t, E.inner_symm t⟩

theorem norm_symm_le {t : ℝ} (h₁ : -1 ≤ t) (h₂ : t ≤ 1) : ‖E.symm t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← E.module.inner_norm, ← E.module.inner_norm, inner_symm, E.symm_symm h₁ h₂]

theorem continuous_symm : Continuous E.symm := by
  have h1 : Continuous fun t : ℝ => (coef (-t) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_coef.comp continuous_neg)
  have h2 : Continuous fun t : ℝ => (coef t : ℂ) := Complex.continuous_ofReal.comp continuous_coef
  have hW : Continuous E.isoW := (h1.smul continuous_const).add (h2.smul continuous_const)
  have ha : Continuous E.adjW := (h1.smul continuous_const).add (h2.smul continuous_const)
  exact continuous_const.sub ((hW.clm_comp ha).const_smul (2 : ℂ))

def Small (T : J →L[ℂ] E.module.V) : Prop :=
  Tendsto (fun e => T.comp (ContinuousLinearMap.mul ℂ J e)) (CStarAlgebra.approximateUnit J) (𝓝 T)

def RightLinear (T : J →L[ℂ] E.module.V) : Prop := ∀ j b, T (j * b) = E.module.right b (T j)

omit [PartialOrder J] [StarOrderedRing J] in
theorem norm_mul_clm_le (j : J) : ‖ContinuousLinearMap.mul ℂ J j‖ ≤ ‖j‖ :=
  ContinuousLinearMap.opNorm_mul_apply_le ℂ J j

theorem small_comp_mul (T : J →L[ℂ] E.module.V) (m : J) :
    E.Small (T.comp (ContinuousLinearMap.mul ℂ J m)) := by
  have hu := CStarAlgebra.increasingApproximateUnit J
  have h : Tendsto (fun e => ContinuousLinearMap.mul ℂ J (m * e)) (CStarAlgebra.approximateUnit J)
      (𝓝 (ContinuousLinearMap.mul ℂ J m)) :=
    ((ContinuousLinearMap.mul ℂ J).continuous.tendsto m).comp (hu.tendsto_mul_left m)
  refine (((ContinuousLinearMap.compL ℂ J J E.module.V T).continuous.tendsto _).comp h).congr
    fun e => ContinuousLinearMap.ext fun k => ?_
  change T (m * e * k) = T (m * (e * k))
  rw [_root_.mul_assoc]

theorem small_add {S T : J →L[ℂ] E.module.V} (hS : E.Small S) (hT : E.Small T) :
    E.Small (S + T) := by
  refine (Tendsto.add hS hT).congr fun e => ?_
  rw [ContinuousLinearMap.add_comp]

theorem small_smul (c : ℂ) {T : J →L[ℂ] E.module.V} (hT : E.Small T) : E.Small (c • T) := by
  refine (Tendsto.const_smul hT c).congr fun e => ?_
  rw [ContinuousLinearMap.smul_comp]

theorem small_zero : E.Small 0 :=
  tendsto_const_nhds.congr fun _ => (ContinuousLinearMap.zero_comp _).symm

theorem comp_mem_compact (T T' : J →L[ℂ] E.module.V) (Ta' : E.module.V →L[ℂ] J)
    (hT : E.RightLinear T) (hs : E.Small T)
    (ha : ∀ j v, E.module.inner (T' j) v = star j * Ta' v) :
    T.comp Ta' ∈ E.module.compactOperators := by
  have hm (m : J) : (T.comp (ContinuousLinearMap.mul ℂ J m)).comp Ta' ∈
      E.module.compactOperators := by
    let Φ : J →L[ℂ] (E.module.V →L[ℂ] E.module.V) :=
      ((ContinuousLinearMap.compL ℂ E.module.V J E.module.V).flip Ta').comp
        (((ContinuousLinearMap.compL ℂ J J E.module.V) T).comp (ContinuousLinearMap.mul ℂ J))
    have hΦ : Submodule.span ℂ (Set.range fun p : J × J => p.1 * star p.2) ≤
        E.module.compactOperators.comap Φ.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨a, b⟩, rfl⟩
      have he : Φ (a * star b) = E.module.rankOne (T a) (T' b) := by
        refine ContinuousLinearMap.ext fun v => ?_
        change T (a * star b * Ta' v) = E.module.rankOne (T a) (T' b) v
        rw [E.module.rankOne_apply, ha, _root_.mul_assoc, hT]
      change Φ (a * star b) ∈ E.module.compactOperators
      rw [he]
      exact E.module.rankOne_mem_compact _ _
    have hu := CStarAlgebra.increasingApproximateUnit J
    have hmem : m ∈ closure (Submodule.span ℂ (Set.range fun p : J × J => p.1 * star p.2) :
        Set J) := by
      refine mem_closure_of_tendsto (hu.tendsto_mul_left m) ?_
      filter_upwards [hu.eventually_star_eq] with e he
      exact Submodule.subset_span ⟨(m, e), congrArg (m * ·) he⟩
    exact closure_minimal (fun x hx => hΦ hx)
      (E.module.isClosed_compactOperators.preimage Φ.continuous) hmem
  refine E.module.isClosed_compactOperators.mem_of_tendsto
    ((((ContinuousLinearMap.compL ℂ E.module.V J E.module.V).flip Ta').continuous.tendsto _).comp
      hs) (Eventually.of_forall hm)

end Bost.KK.Excision.Core
