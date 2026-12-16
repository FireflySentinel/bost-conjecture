import Bost.An.Rows.Budget

/-! # Summation within a single degree -/
noncomputable section
open MeasureTheory Filter
open scoped unitInterval ENNReal
namespace Bost.An.Rows
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {L : WordLen H} {a M ε : ℝ} {N m : ℕ}

theorem integral_of_family {U V : Type*} [TopologicalSpace U] [FirstCountableTopology U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set U}
    {f : U → (Fin m → ℝ) → V} (hs : IsCompact s)
    (h : ContinuousOn (Function.uncurry f) (s ×ˢ simplex m)) :
    ContinuousOn (fun z => ∫ u in simplex m, f z u) s := by
  obtain ⟨b,hb⟩ := (hs.prod (compact_simplex m)).exists_bound_of_continuousOn h
  refine continuousOn_of_dominated (bound:=fun _ => b) ?_ ?_
    (integrableOn_const (compact_simplex m).measure_ne_top) ?_
  · intro z hz
    have hc : ContinuousOn (f z) (simplex m) := h.comp
      (continuous_const.prodMk continuous_id).continuousOn fun u hu => ⟨hz,hu⟩
    exact (hc.integrableOn_compact (compact_simplex m)).aestronglyMeasurable
  · intro z hz
    filter_upwards [ae_restrict_mem (measurable_simplex m)] with u hu
    exact hb (z,u) ⟨hz,hu⟩
  · filter_upwards [ae_restrict_mem (measurable_simplex m)] with u hu
    exact h.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz,hu⟩

omit [Group H] in
theorem enorm_smul_prod (p : H → A) (g : Fin (m+1) → H) (k : ℝ) (v : A) :
    ‖k • (product p g * v)‖ₑ ≤ letters (fun i => ‖p i‖ₑ) g * ‖k‖ₑ * ‖v‖ₑ := by
  refine enorm_smul_le.trans ((mul_le_mul' le_rfl (enorm_mul_le' _ _)).trans ?_)
  rw [← mul_assoc,mul_comm ‖k‖ₑ]
  exact mul_le_mul' (mul_le_mul' (product_le p g) le_rfl) le_rfl

namespace Scale
variable (d : Scale L a M N ε) {p : H → A} {P : Piece} {x : Chart H}
    {t : Fin x.m → ℝ} {g : Fin (m+1) → H} {τ : I}

theorem cost_bound {B : H → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {f : ↥(choices m) → (Fin m → ℝ) → A}
    (hf : ∀ J, ∀ u ∈ simplex m, ‖f J u‖ₑ ≤ d.envelope B g u * c) :
    ‖∑ J, ∫ u in simplex m, f J u‖ₑ ≤ d.costG B g * c := by
  rw [costG,Finset.sum_mul]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [cost,← lintegral_mul_const' _ _ hc]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem (measurable_simplex m)] with u hu using hf J u hu

def summand (τ : I) (p : H → A) (P : Piece) (x : Chart H) (t : Fin x.m → ℝ)
    (F : Sections H A) (g : Fin (m+1) → H) : A :=
  ∑ J : ↥(choices m), ∫ u in simplex m,
    d.kernel τ P x t g J.val u • (product p g * ev (target g J) u F)

theorem term_bound (hp : P.Long) (ht : t ∈ simplex x.m)
    (τ : I) (p : H → A) (F : Sections H A) (g : Fin (m+1) → H)
    (hA : Moment L a M (fun i => ‖p i‖ₑ)) :
    ‖d.summand τ p P x t F g‖ ≤ (d.costG (fun i => ‖p i‖ₑ) g).toReal * ‖F‖ := by
  have h := d.costG_ne_top hA g
  rw [← toReal_enorm,← toReal_enorm F,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top h enorm_ne_top) ?_
  refine d.cost_bound enorm_ne_top ?_
  intro J u hu
  refine (enorm_smul_prod p g _ _).trans (mul_le_mul' (d.kernel_le hp ht J.property hu _ τ g) ?_)
  simp only [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (ev_norm _ _ F)

theorem term_integrable (τ : I) (p : H → A) (P : Piece) (x : Chart H) (t : Fin x.m → ℝ)
    (F : Sections H A) (g : Fin (m+1) → H) (J : ↥(choices m)) :
    IntegrableOn (fun u => d.kernel τ P x t g J.val u •
      (product p g * ev (target g J) u F)) (simplex m) volume := by
  refine ContinuousOn.integrableOn_compact (compact_simplex m) ?_
  exact (d.kernel_cont P x g J.val continuous_const continuous_const continuous_id).continuousOn.smul
    (continuousOn_const.mul (ev_cont (target g J) F))

theorem term_cont (τ : I) (p : H → A) (P : Piece) (x : Chart H)
    (F : Sections H A) (g : Fin (m+1) → H) :
    ContinuousOn (fun t => d.summand τ p P x t F g) (simplex x.m) := by
  refine continuousOn_finsetSum _ fun J _ => integral_of_family (compact_simplex _) ?_
  refine (d.kernel_cont P x g J.val continuous_const continuous_fst continuous_snd).continuousOn.smul
    (continuousOn_const.mul ?_)
  exact (ev_cont (target g J) F).comp continuous_snd.continuousOn (fun _ h => h.2)

end Scale
end Bost.An.Rows
