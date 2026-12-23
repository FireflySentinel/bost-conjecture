module

public import Mathlib.MeasureTheory.Group.Pointwise
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped Pointwise

namespace Bost.Amenable.HigsonKasparov.ProperExtension

variable {G A Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [NormedAddCommGroup A] [NormedAddCommGroup Z]

theorem continuous_action_of_measurable_defect (ρ : G → Z → Z)
    (hmul : ∀ g h z, ρ (g * h) z = ρ g (ρ h z)) (hone : ∀ z, ρ 1 z = z)
    (hiso : ∀ g z w, ‖ρ g z - ρ g w‖ = ‖z - w‖) (α : G → A → A)
    (hα : ∀ a, Continuous fun g => α g a) (hα1 : ∀ a, α 1 a = a) (x : A → Z)
    (hx : ∀ a b, ‖x a - x b‖ ≤ ‖a - b‖) (K : Set Z) (hK : IsSeparable K) (a : A)
    (hf : ∀ g, ρ g (x a) - x (α g a) ∈ K)
    (hm : ∀ k : Z, LowerSemicontinuous fun g => ‖ρ g (x a) - x (α g a) - k‖) :
    Tendsto (fun g => ρ g (x a)) (𝓝 1) (𝓝 (x a)) := by
  borelize G
  set f : G → Z := fun g => ρ g (x a) - x (α g a) with hfdef
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨c, hc, hKc⟩ := hK
  have hcne : c.Nonempty := by
    have h1 : f 1 ∈ closure c := hKc (hf 1)
    exact closure_nonempty_iff.mp ⟨_, h1⟩
  obtain ⟨k, hk⟩ := hc.exists_eq_range hcne
  let U : Set G := {g | ‖α g a - a‖ < ε / 8}
  have hU : IsOpen U := isOpen_lt ((hα a).sub continuous_const).norm continuous_const
  have h1U : (1 : G) ∈ U := by
    change ‖α 1 a - a‖ < ε / 8
    rw [hα1, sub_self, norm_zero]
    positivity
  let T (i : ℕ) : Set G := {s | s⁻¹ ∈ U ∧ ‖f s⁻¹ - k i‖ < ε / 8}
  have hTm (i : ℕ) : MeasurableSet (T i) := by
    have h1 : MeasurableSet {g | ‖f g - k i‖ < ε / 8} := (hm (k i)).measurable measurableSet_Iio
    exact ((hU.preimage continuous_inv).measurableSet).inter (measurable_inv h1)
  have hcover : U⁻¹ ⊆ ⋃ i, T i := by
    intro s hs
    have h1 : f s⁻¹ ∈ closure (range k) := by
      rw [← hk]
      exact hKc (hf s⁻¹)
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp h1 (ε / 8) (by positivity)
    exact mem_iUnion.mpr ⟨i, hs, by rwa [← dist_eq_norm]⟩
  have hpos : ∃ i, 0 < (haar : Measure G) (T i) := by
    by_contra h
    push Not at h
    have h0 : (haar : Measure G) (⋃ i, T i) = 0 :=
      measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (h i)
    have h2 : 0 < (haar : Measure G) U⁻¹ :=
      hU.inv.measure_pos _ ⟨1, by simpa only [Set.mem_inv, inv_one] using h1U⟩
    exact h2.ne' (measure_mono_null hcover h0)
  obtain ⟨i, hi⟩ := hpos
  have hS := MeasureTheory.Measure.div_mem_nhds_one_of_haar_pos (haar : Measure G) (T i)
    (hTm i) hi
  filter_upwards [hS] with h hh
  obtain ⟨s, hs', t, ht', rfl⟩ := Set.mem_div.mp hh
  have hinv (q : G) (z : Z) : ρ q (ρ q⁻¹ z) = z := by
    rw [← hmul, mul_inv_cancel, hone]
  have he : ‖ρ (s / t) (x a) - x a‖ = ‖ρ t⁻¹ (x a) - ρ s⁻¹ (x a)‖ := by
    rw [← hiso s (ρ t⁻¹ (x a)) (ρ s⁻¹ (x a)), hinv, div_eq_mul_inv, hmul]
  have hsplit (q : G) : ρ q (x a) = x (α q a) + f q := by
    exact (add_sub_cancel (x (α q a)) (ρ q (x a))).symm
  rw [dist_eq_norm, he, hsplit, hsplit]
  have h1 : ‖x (α t⁻¹ a) - x (α s⁻¹ a)‖ ≤ ε / 4 := by
    refine (hx _ _).trans ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ a _).trans ?_
    rw [norm_sub_rev a]
    have h2 : ‖α t⁻¹ a - a‖ < ε / 8 := ht'.1
    have h3 : ‖α s⁻¹ a - a‖ < ε / 8 := hs'.1
    linarith
  have h4 : ‖f t⁻¹ - f s⁻¹‖ ≤ ε / 4 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (k i) _).trans ?_
    rw [norm_sub_rev (k i)]
    have h5 : ‖f t⁻¹ - k i‖ < ε / 8 := ht'.2
    have h6 : ‖f s⁻¹ - k i‖ < ε / 8 := hs'.2
    linarith
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans_lt ?_
  linarith

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem continuous_twisted_action (ρ : G → Z → Z)
    (hmul : ∀ g h z, ρ (g * h) z = ρ g (ρ h z))
    (hiso : ∀ g z w, ‖ρ g z - ρ g w‖ = ‖z - w‖) (α : G → A → A)
    (hα : ∀ a, Continuous fun g => α g a) (x : A → Z) (hx : ∀ a b, ‖x a - x b‖ ≤ ‖a - b‖)
    (h : ∀ a, Tendsto (fun g => ρ g (x a)) (𝓝 1) (𝓝 (x a))) (a : A) :
    Continuous fun g => ρ g (x (α g⁻¹ a)) := by
  have hc (b : A) : Continuous fun g => ρ g (x b) := by
    refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
      have h2 : Continuous fun g : G => g₀⁻¹ * g := continuous_const.mul continuous_id
      have he : g₀⁻¹ * g₀ = 1 := inv_mul_cancel g₀
      exact he ▸ h2.tendsto g₀
    refine (tendsto_iff_norm_sub_tendsto_zero.mp ((h b).comp h1)).congr fun g => ?_
    change ‖ρ (g₀⁻¹ * g) (x b) - x b‖ = ‖ρ g (x b) - ρ g₀ (x b)‖
    rw [← hiso g₀, ← hmul, mul_inv_cancel_left]
  refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  set b := α g₀⁻¹ a with hb
  have h1 : Tendsto (fun g => ‖α g⁻¹ a - b‖ + ‖ρ g (x b) - ρ g₀ (x b)‖) (𝓝 g₀) (𝓝 (0 + 0)) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (((hα a).comp continuous_inv).tendsto g₀)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp ((hc b).tendsto g₀))
  rw [add_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ρ g (x b)) _).trans (add_le_add ?_ le_rfl)
  rw [hiso]
  exact hx _ _

end Bost.Amenable.HigsonKasparov.ProperExtension
