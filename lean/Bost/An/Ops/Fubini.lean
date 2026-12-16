import Mathlib

/-! # Splitting off the first time variable and first letter -/
noncomputable section
open MeasureTheory Filter
open ENNReal
namespace Bost.An.Ops.Fiber
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {ι : Type*} {m : ℕ}

abbrev Times (m : ℕ) := Fin m → ℝ

def split (f : Times (m+1) → A) (q : ℝ × Times m) : A := f (Fin.cons q.1 q.2)

omit [NormedSpace ℝ A] in
theorem integ_split {f : Times (m+1) → A} (hf : Integrable f) :
    Integrable (split f) (volume.prod volume) := by
  have h := ((volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm _)
  rw [← h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)] at hf
  simp only [Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_zero,Equiv.coe_fn_mk] at hf
  exact hf

theorem int_split {f : Times (m+1) → A} (hf : Integrable f) :
    (∫ u, f u) = ∫ t : ℝ, ∫ u : Times m, split f (t,u) := by
  rw [← integral_prod _ (integ_split hf)]
  rw [← ((volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm _).integral_comp' f]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk]
  rfl

theorem int_empty [CompleteSpace A] (f : Times 0 → A) : (∫ u, f u) = f Fin.elim0 := by
  rw [integral_unique]
  rw [measureReal_def]
  change ((Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) Set.univ).toReal • _ = _
  rw [Measure.pi_empty_univ,ENNReal.toReal_one,one_smul]
  exact congrArg f (Subsingleton.elim _ _)

theorem ae_series [Countable ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Integrable (f i)) (hs : Summable (fun i => ∫ t, ‖f i t‖)) :
    ∀ᵐ t : ℝ, Summable (fun i => f i t) := by
  have he (i : ι) : (∫⁻ t, ‖f i t‖ₑ) = ‖∫ t, ‖f i t‖‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hf i).norm,coe_nnreal_eq,coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun t => abs_nonneg (f i t)))]
    simp only [coe_nnnorm,Real.norm_eq_abs]
  have hm : AEMeasurable (fun t => ∑' i, ‖f i t‖ₑ) volume :=
    AEMeasurable.tsum fun i => (hf i).aestronglyMeasurable.enorm
  have h : (∫⁻ t, ∑' i, ‖f i t‖ₑ) ≠ ∞ := by
    rw [lintegral_tsum (fun i => (hf i).aestronglyMeasurable.enorm),funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  filter_upwards [ae_lt_top' hm h] with t ht
  have hs' := ENNReal.summable_toReal ht.ne
  simp only [toReal_enorm] at hs'
  exact hs'.of_norm

structure Absolute (F : ι → Times m → A) : Prop where
  integ : ∀ i, Integrable (F i)
  summ : Summable (fun i => ∫ u, ‖F i u‖)

namespace Absolute
variable [Countable ι] {F : ι → Times (m+1) → A}

omit [NormedSpace ℝ A] in
theorem ae (hf : Absolute F) :
    ∀ᵐ t : ℝ, Absolute (fun i u => split (F i) (t,u)) := by
  have hs (i : ι) := integ_split (hf.integ i)
  have h (i : ι) := (hs i).norm.integral_prod_left
  have he : Summable (fun i => ∫ t : ℝ, ‖∫ u : Times m, ‖split (F i) (t,u)‖‖) := by
    refine hf.summ.congr fun i => ?_
    rw [int_split (hf.integ i).norm]
    exact integral_congr_ae (Eventually.of_forall fun t =>
      (Real.norm_of_nonneg (integral_nonneg (fun u => norm_nonneg (split (F i) (t,u))))).symm)
  filter_upwards [ae_series h he,ae_all_iff.mpr (fun i => (hs i).prod_right_ae)]
    with t h₁ h₂
  exact ⟨h₂,h₁⟩

theorem exchange (hf : Absolute F) :
    (∑' i, ∫ u, F i u) = ∫ t : ℝ, ∑' i, ∫ u : Times m, split (F i) (t,u) := by
  have h (i : ι) := (integ_split (hf.integ i)).integral_prod_left
  have he : Summable (fun i => ∫ t : ℝ, ‖∫ u : Times m, split (F i) (t,u)‖) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
      (fun i => ?_) hf.summ
    rw [int_split (hf.integ i).norm]
    exact integral_mono (h i).norm (integ_split (hf.integ i)).norm.integral_prod_left
      (fun _ => norm_integral_le_integral_norm _)
  rw [← integral_tsum_of_summable_integral_norm h he]
  exact tsum_congr fun i => int_split (hf.integ i)

variable {G : ι → Times m → A}

omit [Countable ι] in
theorem summable [CompleteSpace A] (h : Absolute G) : Summable (fun i => ∫ t, G i t) :=
  h.summ.of_norm_bounded fun _ => norm_integral_le_integral_norm _

end Absolute

variable {H : Type*} [Countable H]
abbrev Letters (H : Type*) (m : ℕ) := Fin (m+1) → H

def sectionAt (F : Letters H (m+1) → Times (m+1) → A) (g : H) (w : Letters H m) :=
  F (Fin.cons g w)

variable {F : Letters H (m+1) → Times (m+1) → A}

omit [NormedSpace ℝ A] [Countable H] in
theorem Absolute.first (hf : Absolute F) (g : H) :
    Absolute (sectionAt F g) := by
  refine ⟨fun w => hf.integ _,?_⟩
  exact (hf.summ.comp_injective (Fin.consEquiv (fun _ : Fin (m+2) => H)).injective).prod_factor g

theorem Absolute.roll [CompleteSpace A] (hf : Absolute F) :
    (∑' g, ∫ u, F g u) =
      ∑' a : H, ∫ t : ℝ, ∑' w : Letters H m, ∫ u : Times m, F (Fin.cons a w) (Fin.cons t u) := by
  let e := Fin.consEquiv (fun _ : Fin (m+2) => H)
  rw [← e.tsum_eq (fun g => ∫ u, F g u)]
  refine (hf.summable.comp_injective e.injective).tsum_prod.trans ?_
  exact tsum_congr fun g => (hf.first g).exchange

end Bost.An.Ops.Fiber
