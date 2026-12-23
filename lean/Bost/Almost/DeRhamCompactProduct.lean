module

public import Bost.Analytic.CompactStrongDual

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap

namespace Bost.Lafforgue

theorem bounded_mul_tendsto_zero {R Z : Type*} [NonUnitalNormedRing R] {l : Filter Z}
    {T S : Z → R} {M : ℝ} (hT : ∀ᶠ z in l, ‖T z‖ ≤ M) (hS : Tendsto S l (𝓝 0)) :
    Tendsto (fun z => T z*S z) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (by simpa only [norm_zero,mul_zero] using hS.norm.const_mul (|M|+1))
  filter_upwards [hT] with z hz
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (hz.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _))

theorem tendsto_zero_mul_bounded {R Z : Type*} [NonUnitalNormedRing R] {l : Filter Z}
    {T S : Z → R} {M : ℝ} (hT : Tendsto T l (𝓝 0)) (hS : ∀ᶠ z in l, ‖S z‖ ≤ M) :
    Tendsto (fun z => T z*S z) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (by simpa only [norm_zero,zero_mul] using hT.norm.mul_const (|M|+1))
  filter_upwards [hS] with z hz
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (hz.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _))

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {l : Filter Z}
    {S T : Z → X →L[ℂ] X} {S₀ T₀ : X →L[ℂ] X} {M : ℝ}

theorem tendsto_compact_mul_strong (hS : Tendsto S l (𝓝 S₀)) (hk : IsCompactOperator S₀)
    (hM : ∀ᶠ z in l, ‖T z‖ ≤ M) (hT : ∀ x, Tendsto (fun z => T z x) l (𝓝 (T₀ x))) :
    Tendsto (fun z => T z*S z) l (𝓝 (T₀*S₀)) := by
  let Δ (z : Z) := T z-T₀
  have hΔ : ∀ᶠ z in l, ‖Δ z‖ ≤ M+‖T₀‖ :=
    hM.mono fun z hz => (norm_sub_le _ _).trans (add_le_add hz le_rfl)
  have hd (x : X) : Tendsto (fun z => Δ z x) l (𝓝 0) := by
    simpa only [Δ,sub_apply,sub_self] using (hT x).sub_const (T₀ x)
  have h₁ : Tendsto (fun z => Δ z*S₀) l (𝓝 0) := compact_strong_left S₀ hk Δ hΔ hd
  have h₂ := bounded_mul_tendsto_zero hM (show Tendsto (fun z => S z-S₀) l (𝓝 0) by
    simpa only [sub_self] using hS.sub_const S₀)
  have h := h₂.add h₁
  rw [zero_add] at h
  have he (z : Z) : T z*(S z-S₀)+Δ z*S₀ = T z*S z-T₀*S₀ := by
    dsimp only [Δ]
    rw [mul_sub,sub_mul,sub_add_sub_cancel]
  have he' := h.congr' (Eventually.of_forall he)
  exact (tendsto_sub_nhds_zero_iff.mp he')

theorem tendsto_compact_mul_dualStrong (hS : Tendsto S l (𝓝 S₀)) (hk : IsCompactOperator S₀)
    (hM : ∀ᶠ z in l, ‖T z‖ ≤ M)
    (hT : ∀ x, Tendsto (fun z => compactDualMap (T z) x) l (𝓝 (compactDualMap T₀ x))) :
    Tendsto (fun z => S z*T z) l (𝓝 (S₀*T₀)) := by
  let Δ (z : Z) := T z-T₀
  have hΔ : ∀ᶠ z in l, ‖Δ z‖ ≤ M+‖T₀‖ :=
    hM.mono fun z hz => (norm_sub_le _ _).trans (add_le_add hz le_rfl)
  have hd (x : StrongDual ℂ X) : Tendsto (fun z => compactDualMap (Δ z) x) l (𝓝 0) := by
    have he (z : Z) : compactDualMap (Δ z) x=compactDualMap (T z) x-compactDualMap T₀ x := by
      ext y
      simp only [compactDualMap_apply,Δ,sub_apply,map_sub]
    simpa only [he,sub_self] using (hT x).sub_const (compactDualMap T₀ x)
  have h₁ : Tendsto (fun z => S₀*Δ z) l (𝓝 0) := compact_strong_right S₀ hk Δ hΔ hd
  have h₂ := tendsto_zero_mul_bounded (show Tendsto (fun z => S z-S₀) l (𝓝 0) by
    simpa only [sub_self] using hS.sub_const S₀) hM
  have h := h₂.add h₁
  rw [zero_add] at h
  have he (z : Z) : (S z-S₀)*T z+S₀*Δ z = S z*T z-S₀*T₀ := by
    dsimp only [Δ]
    rw [sub_mul,mul_sub,sub_add_sub_cancel]
  exact tendsto_sub_nhds_zero_iff.mp (h.congr' (Eventually.of_forall he))

end Bost.Lafforgue
