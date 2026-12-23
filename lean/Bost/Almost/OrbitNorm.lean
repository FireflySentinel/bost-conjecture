module

public import Bost.Analytic.WeightedAction
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Bost.Analytic.WeightedAction

variable {G E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (L : ContinuousLength G) (U : G →* (E ≃L[ℂ] E)) {C : ℝ} (hC : 0 ≤ C)
  (hU : ∀ g v, ‖U g v‖ ≤ C * L.weight g * ‖v‖)

include hU in
theorem orbitNorm_point_le (v : E) (g : G) :
    ‖(Real.exp (-L g) : ℂ) • U g v‖ ≤ C * ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-L g) * ‖U g v‖ ≤ Real.exp (-L g) * (C * L.weight g * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hU g v) (Real.exp_pos _).le
    _ = C * ‖v‖ := by
      unfold ContinuousLength.weight
      rw [show Real.exp (-L g) * (C * Real.exp (L g) * ‖v‖) =
        (Real.exp (-L g) * Real.exp (L g)) * (C * ‖v‖) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

def orbitNormVector (v : E) : lp (fun _ : G => E) ∞ :=
  ⟨fun g => (Real.exp (-L g) : ℂ) • U g v, by
    refine memℓp_infty ⟨C * ‖v‖, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact orbitNorm_point_le L U hU v g⟩

@[simp] theorem orbitNormVector_apply (v : E) (g : G) :
    orbitNormVector L U hU v g = (Real.exp (-L g) : ℂ) • U g v := rfl

def orbitNormEmbedding : E →L[ℂ] lp (fun _ : G => E) ∞ :=
  LinearMap.mkContinuous
    { toFun := orbitNormVector L U hU
      map_add' v w := lp.ext (funext fun g => by
        simp only [orbitNormVector_apply, map_add, smul_add, lp.coeFn_add, Pi.add_apply])
      map_smul' a v := lp.ext (funext fun g => by
        simp only [orbitNormVector_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        exact smul_comm _ _ _) }
    C (fun v => lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg _)) (orbitNorm_point_le L U hU v))

@[simp] theorem orbitNormEmbedding_apply (v : E) (g : G) :
    orbitNormEmbedding L U hC hU v g = (Real.exp (-L g) : ℂ) • U g v := rfl

@[simp] theorem orbitNormEmbedding_one (v : E) : orbitNormEmbedding L U hC hU v 1 = v := by
  rw [orbitNormEmbedding_apply, L.one, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul, map_one] ; rfl

abbrev OrbitNormSpace := (orbitNormEmbedding L U hC hU).range

def orbitNormEquiv : E ≃L[ℂ] OrbitNormSpace L U hC hU :=
  ContinuousLinearEquiv.equivOfInverse (orbitNormEmbedding L U hC hU).rangeRestrict
    ((lp.evalCLM ℂ (fun _ : G => E) ∞ 1).comp (OrbitNormSpace L U hC hU).subtypeL)
    (orbitNormEmbedding_one L U hC hU)
    (fun y => by
      obtain ⟨x, hx⟩ := y.property
      apply Subtype.ext
      change orbitNormEmbedding L U hC hU (y.val 1) = y.val
      let f := orbitNormEmbedding L U hC hU
      let eval := lp.evalCLM ℂ (fun _ : G => E) ∞ 1
      change f x = y.val at hx
      exact (congrArg (fun z => f (eval z)) hx.symm).trans
        ((congrArg f (orbitNormEmbedding_one L U hC hU x)).trans hx))

theorem orbitNormEquiv_lower (v : E) : ‖v‖ ≤ ‖orbitNormEquiv L U hC hU v‖ := by
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (orbitNormEmbedding L U hC hU v) (1 : G)
  rwa [orbitNormEmbedding_one] at h

theorem isClosed_orbitNormSpace [CompleteSpace E] :
    IsClosed (OrbitNormSpace L U hC hU : Set (lp (fun _ : G => E) ∞)) := by
  have h : AntilipschitzWith 1 (orbitNormEmbedding L U hC hU) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact orbitNormEquiv_lower L U hC hU (x - y)
  exact h.isClosed_range (orbitNormEmbedding L U hC hU).uniformContinuous

instance [CompleteSpace E] : CompleteSpace (OrbitNormSpace L U hC hU) :=
  (isClosed_orbitNormSpace L U hC hU).completeSpace_coe

theorem orbitNormEquiv_growth (g : G) (v : E) :
    ‖orbitNormEquiv L U hC hU (U g v)‖ ≤ L.weight g * ‖orbitNormEquiv L U hC hU v‖ := by
  change ‖orbitNormEmbedding L U hC hU (U g v)‖ ≤ L.weight g * ‖orbitNormEmbedding L U hC hU v‖
  refine lp.norm_le_of_forall_le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun k => ?_
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (orbitNormEmbedding L U hC hU v) (k * g)
  rw [orbitNormEmbedding_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h ⊢
  have hm : U k (U g v) = U (k * g) v := by rw [map_mul] ; rfl
  rw [hm]
  calc
    Real.exp (-L k) * ‖U (k * g) v‖ ≤
        Real.exp (L g - L (k * g)) * ‖U (k * g) v‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [L.mul_le k g])) (norm_nonneg _)
    _ = L.weight g * (Real.exp (-L (k * g)) * ‖U (k * g) v‖) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_assoc] ; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

def orbitNormAction (hcont : ∀ v, Continuous fun g => U g v) :
    WeightedAction (𝕜 := ℂ) L (OrbitNormSpace L U hC hU) where
  action :=
    { toFun := fun g => ((orbitNormEquiv L U hC hU).symm.trans (U g)).trans (orbitNormEquiv L U hC hU)
      map_one' := ContinuousLinearEquiv.ext (by
        funext v
        let e := orbitNormEquiv L U hC hU
        change e (U 1 (e.symm v)) = v
        rw [map_one]
        exact e.apply_symm_apply v)
      map_mul' := fun g h => ContinuousLinearEquiv.ext (by
        funext v
        let e := orbitNormEquiv L U hC hU
        change e (U (g * h) (e.symm v)) = e (U g (e.symm (e (U h (e.symm v)))))
        rw [e.symm_apply_apply, map_mul] ; rfl) }
  continuous_orbit v := (orbitNormEquiv L U hC hU).continuous.comp (hcont ((orbitNormEquiv L U hC hU).symm v))
  growth g v := (orbitNormEquiv_growth L U hC hU g ((orbitNormEquiv L U hC hU).symm v)).trans_eq (by simp)

end Bost.Analytic.WeightedAction
