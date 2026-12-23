module

public import Bost.Almost.OrbitNorm
public import Bost.Lafforgue.Homotopy.FieldPair
public import Bost.Almost.GraphInterpolationCore

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap Bost.Analytic
open scoped unitInterval ENNReal

namespace Bost.Lafforgue

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] (L : ContinuousLength G)
    (UL : I → G →* (E ≃L[ℂ] E)) (V : G →* (E ≃L[ℂ] E))
    (a : I → E →L[ℂ] E)
    (hUV : ∀ t g x, UL t g (a t x)=a t (V g x))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hU : ∀ t g x, ‖UL t g x‖ ≤ C*‖x‖) (hV : ∀ g x, ‖V g x‖ ≤ C*‖x‖)
    (ha : ∀ t, ‖a t‖ ≤ D) (haC : ∀ x, Continuous fun t => a t x)
    (hVC : ∀ x, Continuous fun g => V g x)

omit [CompleteSpace E] in
include hC hU in
theorem orbitInterpolation_growth (t : I) (g : G) (x : E) : ‖UL t g x‖ ≤ C*L.weight g*‖x‖ := by
  refine (hU t g x).trans ?_
  have h : 1 ≤ L.weight g := Real.one_le_exp_iff.mpr (L.nonneg g)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC h) (norm_nonneg _)

abbrev orbitInterpolationFiber (t : I) :=
  WeightedAction.OrbitNormSpace L (UL t) hC (orbitInterpolation_growth L UL hC hU t)

def orbitInterpolationEmb (t : I) : E →L[ℂ] orbitInterpolationFiber L UL hC hU t :=
  (WeightedAction.orbitNormEquiv L (UL t) hC (orbitInterpolation_growth L UL hC hU t)).toContinuousLinearMap.comp (a t)

def orbitInterpolationAmbient (t : I) : E →L[ℂ] lp (fun _ : G => E) ∞ :=
  (WeightedAction.orbitNormEmbedding L (UL t) hC (orbitInterpolation_growth L UL hC hU t)).comp (a t)

omit [CompleteSpace E] in
include hUV in
@[simp] theorem orbitInterpolationAmbient_apply (t : I) (x : E) (g : G) :
    orbitInterpolationAmbient L UL a hC hU t x g=(Real.exp (-L g):ℂ) • a t (V g x) := by
  change (Real.exp (-L g):ℂ) • UL t g (a t x)=(Real.exp (-L g):ℂ) • a t (V g x)
  rw [hUV]

omit [CompleteSpace E] in
include haC ha hD in
private theorem orbitInterpolation_jointContinuous : Continuous fun z : I × E => a z.1 z.2 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε/(2*(D+1)) := by positivity
  have h₁ := Metric.tendsto_nhds.mp (continuous_snd.tendsto z) (ε/(2*(D+1))) hδ
  have h₂ := Metric.tendsto_nhds.mp ((haC z.2).comp continuous_fst |>.tendsto z) (ε/2) (half_pos hε)
  filter_upwards [h₁,h₂] with w hw₁ hw₂
  rw [dist_eq_norm] at hw₁ hw₂ ⊢
  change ‖w.2-z.2‖ < _ at hw₁
  change ‖a w.1 z.2-a z.1 z.2‖ < _ at hw₂
  have he : a w.1 w.2-a z.1 z.2=a w.1 (w.2-z.2)+(a w.1 z.2-a z.1 z.2) := by rw [map_sub]; abel
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  have hh : ‖a w.1 (w.2-z.2)‖ ≤ D*‖w.2-z.2‖ := ((a w.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha w.1) (norm_nonneg _))
  have hlt : D*‖w.2-z.2‖ < ε/2 := by
    calc _ ≤ (D+1)*‖w.2-z.2‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
         _ < (D+1)*(ε/(2*(D+1))) := mul_lt_mul_of_pos_left hw₁ (by linarith)
         _ = ε/2 := by field_simp
  linarith

omit [CompleteSpace E] in
include hUV hV ha haC hD hVC in
theorem orbitInterpolationAmbient_continuous (hprop : ∀ R : ℝ, IsCompact {g : G | L g ≤ R}) (x : E) :
    Continuous fun t => orbitInterpolationAmbient L UL a hC hU t x := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := 2*D*C*‖x‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let R := Real.log (1+2*M/ε)
  have hR : Real.exp (-R)*M < ε/2 := by
    have hpos : 0 < 1+2*M/ε := by positivity
    rw [Real.exp_neg,show Real.exp R = 1+2*M/ε from Real.exp_log hpos,inv_mul_eq_div]
    rw [div_lt_iff₀ hpos]
    field_simp [hε.ne']
    nlinarith
  have hU₀ : ∀ᶠ u in 𝓝 t, ∀ g : G, L g ≤ R → ‖a u (V g x)-a t (V g x)‖ < ε/2 := by
    have hc : Continuous fun z : I × G => a z.1 (V z.2 x)-a t (V z.2 x) :=
      ((orbitInterpolation_jointContinuous a hD ha haC).comp (continuous_fst.prodMk ((hVC x).comp continuous_snd))).sub
        ((a t).continuous.comp ((hVC x).comp continuous_snd))
    refine (hprop R).eventually_forall_of_forall_eventually fun g hg => ?_
    have hh := (hc.norm.tendsto (t,g)).eventually (Iio_mem_nhds (show ‖a t (V g x)-a t (V g x)‖ < ε/2 by rw [sub_self,norm_zero]; positivity))
    exact hh
  filter_upwards [hU₀] with u hu
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (show 0 ≤ ε/2 by positivity) fun g => ?_) (half_lt_self hε)
  rw [lp.coeFn_sub,Pi.sub_apply,orbitInterpolationAmbient_apply L UL V a hUV hC hU,
    orbitInterpolationAmbient_apply L UL V a hUV hC hU,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  by_cases hg : L g ≤ R
  · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (L.nonneg g)))).trans (hu g hg).le
  · have h₁ : ‖a u (V g x)-a t (V g x)‖ ≤ M := by
      refine (norm_sub_le _ _).trans ?_
      have h₁ : ‖a u (V g x)‖ ≤ D*‖V g x‖ := ((a u).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha u) (norm_nonneg _))
      have h₂ : ‖a t (V g x)‖ ≤ D*‖V g x‖ := ((a t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha t) (norm_nonneg _))
      exact (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (hV g x) hD))
        (h₂.trans (mul_le_mul_of_nonneg_left (hV g x) hD))).trans_eq (by dsimp only [M]; ring)
    exact ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith : -L g ≤ -R)) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)).trans hR.le

include hUV hV ha haC hD hVC in
abbrev orbitInterpolationField (hprop : ∀ R : ℝ, IsCompact {g : G | L g ≤ R}) : BanachField I where
  Fiber := fun t => ↥(orbitInterpolationFiber L UL hC hU t)
  Core := E
  emb t := (orbitInterpolationEmb L UL a hC hU t).toLinearMap
  continuous_norm x := (orbitInterpolationAmbient_continuous L UL V a hUV hC hD hU hV ha haC hVC hprop x).norm

end Bost.Lafforgue
