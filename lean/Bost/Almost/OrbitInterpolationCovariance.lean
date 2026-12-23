module

public import Bost.Almost.OrbitInterpolationField
public import Bost.Almost.FieldCovariance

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
    (hprop : ∀ R : ℝ, IsCompact {g : G | L g ≤ R})

local notation "e" => (fun t : I => WeightedAction.orbitNormEquiv L (UL t) hC (orbitInterpolation_growth L UL hC hU t))
local notation "F" => orbitInterpolationField L UL V a hUV hC hD hU hV ha haC hVC hprop

omit [CompleteSpace E] in
theorem orbitInterpolationEquiv_norm (t : I) (x : E) : ‖e t x‖ ≤ C*‖x‖ := by
  change ‖WeightedAction.orbitNormEmbedding L (UL t) hC (orbitInterpolation_growth L UL hC hU t) x‖ ≤ _
  exact lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg x))
    (WeightedAction.orbitNorm_point_le L (UL t) (orbitInterpolation_growth L UL hC hU t) x)

variable (hUL : ∀ t x, Continuous fun g => UL t g x)

def orbitInterpolationFiberAction (t : I) : WeightedAction (𝕜 := ℂ) L (orbitInterpolationFiber L UL hC hU t) :=
  WeightedAction.orbitNormAction L (UL t) hC (orbitInterpolation_growth L UL hC hU t) (hUL t)

omit [CompleteSpace E] in
include hUV in
theorem orbitInterpolationFiberAction_core (t : I) (g : G) (x : E) :
    (orbitInterpolationFiberAction L UL hC hU hUL t).action g (orbitInterpolationEmb L UL a hC hU t x)=
      orbitInterpolationEmb L UL a hC hU t (V g x) := by
  change e t (UL t g ((e t).symm (e t (a t x))))=e t (a t (V g x))
  rw [(e t).symm_apply_apply,hUV]

include hUV hD hV ha haC hVC hprop in
def orbitInterpolationActionData : (F).ActionData L where
  fiber := orbitInterpolationFiberAction L UL hC hU hUL
  core g c := ⟨V g c, fun t => orbitInterpolationFiberAction_core L UL V a hUV hC hU hUL t g c⟩
  orbit c g₀ ε hε := by
    change E at c
    let δ := ε/(C*D+1)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have h := Metric.tendsto_nhds.mp ((hVC c).tendsto g₀) δ hδ
    filter_upwards [h] with g hg
    intro t
    change ‖(orbitInterpolationFiberAction L UL hC hU hUL t).action g (orbitInterpolationEmb L UL a hC hU t c)-
      (orbitInterpolationFiberAction L UL hC hU hUL t).action g₀ (orbitInterpolationEmb L UL a hC hU t c)‖ ≤ ε
    rw [orbitInterpolationFiberAction_core L UL V a hUV hC hU hUL,
      orbitInterpolationFiberAction_core L UL V a hUV hC hU hUL,← map_sub]
    change ‖e t (a t (V g c-V g₀ c))‖ ≤ ε
    rw [dist_eq_norm] at hg
    refine (orbitInterpolationEquiv_norm L UL hC hU t _).trans ?_
    calc
      _ ≤ C*(D*‖V g c-V g₀ c‖) := mul_le_mul_of_nonneg_left
        (((a t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha t) (norm_nonneg _))) hC
      _ ≤ (C*D+1)*δ := by rw [← mul_assoc]; exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hg.le (norm_nonneg _) (by positivity)
      _ = ε := by dsimp only [δ]; field_simp

end Bost.Lafforgue
