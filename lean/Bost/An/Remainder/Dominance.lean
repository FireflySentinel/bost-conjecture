import Bost.An.Ops.Pack

/-! # A nonnegative majorant for a tree of iterated integrals -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Bost.An.Ops.Fiber
open Node
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {p : H → A} {f : Node H → A} {m : ℕ} {w a : A} {x : Node H}
  {F : Letters H m → Times m → A} {G : Letters H m → Times m → ℝ≥0∞}

theorem measurable_cons : Measurable fun z : ℝ × Times m => (Fin.cons z.1 z.2 : Times (m+1)) := by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm.measurable
  change Measurable fun z => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm z at h
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk] at h
  exact h

theorem lintegral_split {g : Times (m+1) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u, g u) = ∫⁻ t : ℝ, ∫⁻ u : Times m, g (Fin.cons t u) := by
  rw [← lintegral_prod (fun z : ℝ × Times m => g (Fin.cons z.1 z.2))
    (hg.comp measurable_cons).aemeasurable]
  rw [← ((volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm _).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) g]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk]
  rfl

theorem lintegral_empty (g : Times 0 → ℝ≥0∞) : (∫⁻ u, g u) = g Fin.elim0 := by
  rw [lintegral_unique]
  change g _ * (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) Set.univ = _
  rw [Measure.pi_empty_univ,mul_one]
  exact congrArg g (Subsingleton.elim _ _)

variable [Countable H]

omit [Group H] in
theorem roll_major {G : Letters H (m+1) → Times (m+1) → ℝ≥0∞} (hm : ∀ g, Measurable (G g)) :
    (∑' g, ∫⁻ u, G g u) =
      ∑' a : H, ∫⁻ t : ℝ, ∑' w : Letters H m, ∫⁻ u : Times m, G (Fin.cons a w) (Fin.cons t u) := by
  let e := Fin.consEquiv (fun _ : Fin (m+2) => H)
  rw [← e.tsum_eq (fun g => ∫⁻ u, G g u)]
  change (∑' c : H × Letters H m, ∫⁻ u, G (Fin.cons c.1 c.2) u) = _
  rw [ENNReal.tsum_prod (f:=fun g w => ∫⁻ u, G (Fin.cons g w) u)]
  refine tsum_congr fun g => ?_
  have ha (w : Letters H m) : Measurable (fun t : ℝ => ∫⁻ u : Times m, G (Fin.cons g w) (Fin.cons t u)) :=
    Measurable.lintegral_prod_right ((hm _).comp measurable_cons)
  rw [lintegral_tsum (fun i => (ha i).aemeasurable)]
  exact tsum_congr fun w => lintegral_split (hm _)

omit [CompleteSpace A] in
theorem packed_bound (h : Packed p f m x w F) (ha : (tree p).Iter m x f a)
    (hm : ∀ g, Measurable (G g)) (hb : ∀ g u, ‖F g u‖ₑ ≤ G g u) :
    ‖w*a‖ₑ ≤ ∑' g, ∫⁻ u, G g u := by
  induction m generalizing x a w with
  | zero =>
    rw [Packed] at h
    rw [Transition.Iter] at ha
    rw [← ha,← h.tsum_eq]
    let e : H ≃ Letters H 0 := (Equiv.funUnique (Fin 1) H).symm
    rw [← e.tsum_eq (fun g => ∫⁻ u, G g u)]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i => ?_)
    rw [lintegral_empty]
    exact hb _ _
  | succ n ih =>
    rw [Packed] at h
    rw [Transition.Iter] at ha
    obtain ⟨b,⟨hi,hs⟩,he⟩ := ha
    rw [roll_major hm,← (hs.mul_left w).tsum_eq]
    conv_lhs => rw [← (Equiv.mulLeft x.c).tsum_eq]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun g => ?_)
    change ‖w * (p (x.c⁻¹ * (x.c*g)) * ∫ t in Set.Ioi (x.v x.l), b (x.c*g) t)‖ₑ ≤ _
    erw [inv_mul_cancel_left,← mul_assoc,← integral_const_mul_of_integrable (hi (x.c*g))]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := Set.Ioi (x.v x.l))) le_rfl)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine ih (h.2 g t ht) (he (x.c*g) t ht) (G:=fun r u => G (Fin.cons g r) (Fin.cons t u))
      (fun r => ?_) (fun _ _ => hb _ _)
    exact ((hm _).comp measurable_cons).comp (measurable_const.prodMk measurable_id)

end Bost.An.Ops.Fiber
