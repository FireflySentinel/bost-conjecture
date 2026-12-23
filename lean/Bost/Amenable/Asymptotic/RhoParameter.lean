module

public import Definitions.Statement.OpenCube
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Asymptotic

open Statement

def rhoParameter (x : openCube 1) : ℝ := (x.val 0 : ℝ) / (1 - x.val 0)

theorem openCube_one_coord (x : openCube 1) : 0 < (x.val 0 : ℝ) ∧ (x.val 0 : ℝ) < 1 := by
  have h : ¬ ∃ i, x.val i = 0 ∨ x.val i = 1 := x.property
  rw [Fin.exists_fin_one, not_or] at h
  exact ⟨unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr h.1),
    unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr h.2)⟩

theorem rhoParameter_pos (x : openCube 1) : 0 < rhoParameter x :=
  div_pos (openCube_one_coord x).1 (sub_pos.mpr (openCube_one_coord x).2)

theorem continuous_rhoParameter : Continuous rhoParameter := by
  have h : Continuous fun x : openCube 1 => (x.val 0 : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val)
  exact h.div (continuous_const.sub h) fun x => (sub_pos.mpr (openCube_one_coord x).2).ne'

def rhoTime (x : openCube 1) : Set.Ici (1 : ℝ) := ⟨max 1 (rhoParameter x), le_max_left _ _⟩

theorem continuous_rhoTime : Continuous rhoTime :=
  (continuous_const.max continuous_rhoParameter).subtype_mk _

theorem tendsto_rhoDefect {J : Type*} [SeminormedAddCommGroup J] (d : openCube 1 → J) (C : ℝ)
    (h0 : ∀ x, ‖d x‖ ≤ min 1 (rhoParameter x) * C) (e : Set.Ici (1 : ℝ) → J)
    (he : Tendsto e atTop (𝓝 0)) (h1 : ∀ x, 1 ≤ rhoParameter x → d x = e (rhoTime x)) :
    Tendsto d (cocompact (openCube 1)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp he ε hε)
  let δ := ε / (|C| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let T₀ : ℝ := max (1 : ℝ) (t₀ : ℝ) + 1
  have hcont : Continuous fun y : Fin 1 → I => (y 0 : ℝ) :=
    continuous_subtype_val.comp (continuous_apply 0)
  let K' : Set (Fin 1 → I) := {y | δ / (1 + δ) ≤ (y 0 : ℝ) ∧ (y 0 : ℝ) ≤ T₀ / (1 + T₀)}
  have hK' : IsCompact K' :=
    ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)).isCompact
  have hT₀ : 0 < T₀ := by
    change 0 < max (1 : ℝ) (t₀ : ℝ) + 1
    linarith [le_max_left (1 : ℝ) t₀]
  have hsub : K' ⊆ openCube 1 := by
    intro y hy
    change ¬ ∃ i, y i = 0 ∨ y i = 1
    rintro ⟨i, hi⟩
    rw [Subsingleton.elim i 0] at hi
    rcases hi with h | h
    · have h' := hy.1
      rw [h, Icc.coe_zero] at h'
      exact not_lt.mpr h' (div_pos hδ (by linarith))
    · have h' := hy.2
      rw [h, Icc.coe_one] at h'
      exact not_lt.mpr h' ((div_lt_one (by linarith)).mpr (by linarith))
  have hc : IsCompact ((Subtype.val : openCube 1 → (Fin 1 → I)) ⁻¹' K') :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK' (by rwa [Subtype.range_coe])
  filter_upwards [hc.compl_mem_cocompact] with x hx
  rw [dist_zero_right]
  have hx01 := openCube_one_coord x
  have h1x : 0 < 1 - (x.val 0 : ℝ) := sub_pos.mpr hx01.2
  have hcases : (x.val 0 : ℝ) < δ / (1 + δ) ∨ T₀ / (1 + T₀) < (x.val 0 : ℝ) := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact hx h
  rcases hcases with h | h
  · have hu : rhoParameter x < δ := by
      rw [rhoParameter, div_lt_iff₀ h1x]
      have h' := (lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ)).mp h
      nlinarith
    refine (h0 x).trans_lt ?_
    have h4 : min 1 (rhoParameter x) ≤ δ := (min_le_right _ _).trans hu.le
    have hm : 0 ≤ min 1 (rhoParameter x) := le_min zero_le_one (rhoParameter_pos x).le
    refine (mul_le_mul_of_nonneg_left (le_abs_self C) hm).trans_lt ?_
    refine (mul_le_mul_of_nonneg_right h4 (abs_nonneg C)).trans_lt ?_
    have h5 : δ * (|C| + 1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  · have hu : T₀ < rhoParameter x := by
      rw [rhoParameter, lt_div_iff₀ h1x]
      have h' := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + T₀)).mp h
      nlinarith
    have hu1 : 1 ≤ rhoParameter x := by
      have : (1 : ℝ) ≤ T₀ := by
        change (1 : ℝ) ≤ max (1 : ℝ) (t₀ : ℝ) + 1
        linarith [le_max_left (1 : ℝ) t₀]
      linarith
    rw [h1 x hu1]
    have ht : t₀ ≤ rhoTime x := by
      change (t₀ : ℝ) ≤ max 1 (rhoParameter x)
      refine le_trans ?_ (le_max_right _ _)
      have : (t₀ : ℝ) ≤ T₀ := by
        change (t₀ : ℝ) ≤ max (1 : ℝ) (t₀ : ℝ) + 1
        linarith [le_max_right (1 : ℝ) t₀]
      linarith
    have h := ht₀ _ ht
    rwa [dist_zero_right] at h

end Bost.Asymptotic
