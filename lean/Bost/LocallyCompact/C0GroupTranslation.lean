module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

noncomputable section
open Filter Set Topology
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {G V : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [NormedAddCommGroup V]

def c0GroupTranslate (g : G) (f : C₀(G, V)) : C₀(G, V) :=
  f.comp (Homeomorph.mulLeft g⁻¹).toCocompactMap

@[simp] theorem c0GroupTranslate_apply (g : G) (f : C₀(G, V)) (x : G) : c0GroupTranslate g f x = f (g⁻¹ * x) := rfl

@[simp] theorem c0GroupTranslate_one (f : C₀(G, V)) : c0GroupTranslate 1 f = f := by
  ext x
  simp

theorem c0GroupTranslate_mul (g h : G) (f : C₀(G, V)) :
    c0GroupTranslate (g * h) f = c0GroupTranslate g (c0GroupTranslate h f) := by
  ext x
  simp [mul_inv_rev, mul_assoc]

theorem isometry_c0GroupTranslate (g : G) : Isometry (c0GroupTranslate (V := V) g) := by
  apply Isometry.of_dist_eq
  intro f h
  rw [dist_eq_norm, dist_eq_norm]
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg (f - h))).mpr
    intro x
    exact (f - h).toBCF.norm_coe_le_norm (g⁻¹ * x)
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg (c0GroupTranslate g f - c0GroupTranslate g h))).mpr
    intro x
    have hx := (c0GroupTranslate g f - c0GroupTranslate g h).toBCF.norm_coe_le_norm (g * x)
    change ‖f x - h x‖ ≤ ‖(c0GroupTranslate g f - c0GroupTranslate g h).toBCF‖
    simpa only [ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.sub_apply,
      c0GroupTranslate_apply, inv_mul_cancel_left] using hx

private theorem continuousAt_one_c0GroupTranslate (f : C₀(G, V)) : ContinuousAt (fun g : G => c0GroupTranslate g f) 1 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hf := Metric.tendsto_nhds.mp (zero_at_infty f) (ε / 4) (by positivity)
  obtain ⟨K, hK, htail⟩ := hasBasis_cocompact.mem_iff.mp hf
  have hnear : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ K, ‖f (g⁻¹ * x) - f x‖ < ε / 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have h : ContinuousAt (fun z : G × G => ‖f (z.1⁻¹ * z.2) - f z.2‖) (1, x) :=
      (((f.continuous.comp (continuous_fst.inv.mul continuous_snd)).sub
        (f.continuous.comp continuous_snd)).norm).continuousAt
    apply h.eventually_lt continuousAt_const
    simp [half_pos hε]
  have hnear' : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ K, ‖f (g * x) - f x‖ < ε / 2 := by
    have hinv : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by
      simpa only [inv_one] using (continuous_inv.continuousAt (x := (1 : G))).tendsto
    filter_upwards [hinv.eventually hnear] with g hg
    simpa only [inv_inv] using hg
  filter_upwards [hnear, hnear'] with g hg hg'
  rw [c0GroupTranslate_one, dist_eq_norm]
  have hb : ‖c0GroupTranslate g f - f‖ ≤ ε / 2 := by
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro x
    change ‖f (g⁻¹ * x) - f x‖ ≤ ε / 2
    by_cases hx : x ∈ K
    · exact (hg x hx).le
    by_cases hy : g⁻¹ * x ∈ K
    · have hh := (hg' (g⁻¹ * x) hy).le
      simpa only [mul_inv_cancel_left, norm_sub_rev] using hh
    · have ht₁ : ‖f x‖ < ε / 4 := by simpa only [mem_ofPred_eq, dist_zero_right] using htail hx
      have ht₂ : ‖f (g⁻¹ * x)‖ < ε / 4 := by simpa only [mem_ofPred_eq, dist_zero_right] using htail hy
      exact (norm_sub_le _ _).trans (by linarith)
  exact hb.trans_lt (half_lt_self hε)

theorem continuous_c0GroupTranslate (f : C₀(G, V)) : Continuous (fun g : G => c0GroupTranslate g f) := by
  rw [continuous_iff_continuousAt]
  intro g
  have hg : ContinuousAt (fun h : G => g⁻¹ * h) g := (continuous_const.mul continuous_id).continuousAt
  have ht : ContinuousAt (fun h : G => c0GroupTranslate (g⁻¹ * h) f) g := by
    apply ContinuousAt.comp_of_eq (continuousAt_one_c0GroupTranslate f) hg
    exact inv_mul_cancel g
  have hc := (isometry_c0GroupTranslate (V := V) g).continuous.continuousAt.comp ht
  change ContinuousAt (fun h : G => c0GroupTranslate g (c0GroupTranslate (g⁻¹ * h) f)) g at hc
  simpa only [← c0GroupTranslate_mul, mul_inv_cancel_left] using hc

end Bost.Analytic
