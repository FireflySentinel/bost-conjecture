import Bost.An.Rows.Budget

/-! # A measurable scalar majorant on the simplex -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N m : ℕ}
  (d : Scale L a M N ε) (B : H → ℝ≥0∞) (c : ℝ≥0∞)

def majorant (g : Fin (m+1) → H) :=
  (simplex m).indicator fun u => ∑ _ : ↥(choices m), d.envelope B g u * c

theorem envelope_measurable (g : Fin (m+1) → H) : Measurable (d.envelope B g) := by
  unfold envelope major
  exact measurable_const.mul
    (measurable_const.mul (continuous_density d.n d.ρ m).measurable.ennreal_ofReal)

theorem majorant_measurable (g : Fin (m+1) → H) : Measurable (d.majorant B c g) := by
  refine Measurable.indicator ?_ (measurable_simplex m)
  exact Finset.measurable_fun_sum _ fun _ _ => (d.envelope_measurable B g).mul measurable_const

theorem majorant_integral (g : Fin (m+1) → H) (hc : c ≠ ⊤) :
    (∫⁻ u, d.majorant B c g u) = d.costG B g * c := by
  rw [majorant,lintegral_indicator (measurable_simplex m),costG,Finset.sum_mul,
    lintegral_finsetSum (f:=fun _ : ↥(choices m) => fun u => d.envelope B g u * c) Finset.univ
      (fun _ _ => (d.envelope_measurable B g).mul measurable_const)]
  exact Finset.sum_congr rfl fun _ _ => lintegral_mul_const' _ _ hc

variable {B c}
theorem majorant_sum (h : Moment L a M B) (hc : c ≠ ⊤) (m : ℕ) :
    (∑' g : Fin (m+1) → H, ∫⁻ u, d.majorant B c g u) ≤ ENNReal.ofReal (d.rate m) * c := by
  simp only [d.majorant_integral B c _ hc,ENNReal.tsum_mul_right]
  exact mul_le_mul' (d.costs h m) le_rfl

end Bost.An.Rows.Scale
