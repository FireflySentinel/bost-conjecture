module
public import Bost.KK.BottOscillatorPointwisePositive
public import Bost.KK.BottOscillatorResolvent
public import Bost.KK.BottResolventPositive
@[expose] public section
noncomputable section
open scoped InnerProductSpace Topology
open ContinuousLinearMap Filter MeasureTheory
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

section Correction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

local notation "T" => H →L[𝕜] H
local instance : NormedSpace ℝ T := NormedSpace.restrictScalars ℝ 𝕜 T

def integralCorrection (Q : ℝ → T) : T :=
  ((128:ℝ):𝕜) • (((2/Real.pi:ℝ):𝕜) • ∫ t in Set.Ioi 0, Q t)

end Correction

local notation "Op" => ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜
local instance : NormedSpace ℝ Op := NormedSpace.restrictScalars ℝ 𝕜 Op

theorem actualQFamily_integrable : Integrable (actualQFamily 𝕜) := by
  let : SecondCountableTopologyEither ℝ Op := secondCountableTopologyEither_of_left ℝ Op
  refine integrable_inv_one_add_sq.mono' (continuous_actualQFamily 𝕜).aestronglyMeasurable ?_
  apply ae_of_all
  intro t
  exact (actualQ_norm 𝕜 (lam t) (lam_pos t)).trans_eq (by rw [lam_sq])

def radialCorrection : Op := integralCorrection 𝕜 (actualQFamily 𝕜)

theorem radialCorrection_compact : IsCompactOperator (radialCorrection 𝕜) := by
  have h := BottResolvent.integral_compact (actualQFamily 𝕜) (actualQFamily_integrable 𝕜)
    (continuous_actualQFamily 𝕜) (fun t => actualQ_compact 𝕜 (lam t) (lam_pos t))
  exact (h.smul ((2/Real.pi:ℝ):𝕜)).smul ((128:ℝ):𝕜)

private theorem actual_family_resolvent_positive (t : ℝ) :
    (radialActual 𝕜 * actualRFamily 𝕜 t + actualRFamily 𝕜 t * radialActual 𝕜 +
      ((128:ℝ):𝕜) • actualQFamily 𝕜 t).IsPositive := by
  unfold actualRFamily actualQFamily
  exact actual_resolvent_positive 𝕜 (lam t) (lam_pos t)

private theorem corrected_transform_positive (P F K : Op) (Q R : ℝ → Op)
    (hQ : Continuous Q) (hR : Continuous R) (hiQ : Integrable Q)
    (hF : ∀ x, Tendsto (fun b : ℝ => BottResolvent.cutoff R b x) atTop (𝓝 (F x)))
    (hpos : ∀ t, (P*R t+R t*P+((128:ℝ):𝕜) • Q t).IsPositive)
    (hK : K = integralCorrection 𝕜 Q) :
    (P*F+F*P+K).IsPositive := by
  subst hK
  exact BottResolvent.bounded_transform_positive P Q R F 128 hQ hR hiQ hF hpos

theorem actual_transform_positive :
    (radialActual 𝕜 * actualTransform 𝕜+actualTransform 𝕜 * radialActual 𝕜+radialCorrection 𝕜).IsPositive :=
  corrected_transform_positive 𝕜 (radialActual 𝕜) (actualTransform 𝕜) (radialCorrection 𝕜)
    (actualQFamily 𝕜) (actualRFamily 𝕜) (continuous_actualQFamily 𝕜) (continuous_actualRFamily 𝕜)
    (actualQFamily_integrable 𝕜) (cutoff_strong_actual 𝕜) (actual_family_resolvent_positive 𝕜) rfl

end Bost.KK.BottOscillator
