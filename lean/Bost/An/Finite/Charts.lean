import Bost.An.Rows.Operator

/-! # Summing over the terminal charts -/
noncomputable section
open MeasureTheory Filter
open scoped unitInterval ENNReal
namespace Bost.An.Rows

variable {H : Type} {m : ℕ}

def Chart.index (H : Type) : (Σ m : ℕ, Σ _ : Fin (m+1) → H, ↥(choices m)) ≃ Chart H where
  toFun q := target q.2.1 q.2.2
  invFun x := ⟨x.m,x.g,⟨x.J,x.sub⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Chart.tsum {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    {F : Chart H → V} (h : Summable F) :
    ∑' y, F y = ∑' m : ℕ, ∑' g : Fin (m+1) → H, ∑ J : ↥(choices m), F (target g J) := by
  have hh : Summable (fun q => F (index H q)) := (index H).summable_iff.mpr h
  rw [← (index H).tsum_eq F,hh.tsum_sigma]
  refine tsum_congr fun m => ?_
  rw [(hh.sigma_factor m).tsum_sigma]
  refine tsum_congr fun g => ?_
  rw [tsum_fintype]
  rfl

theorem Chart.tsum_en (F : Chart H → ℝ≥0∞) :
    ∑' y, F y = ∑' m : ℕ, ∑' g : Fin (m+1) → H, ∑ J : ↥(choices m), F (target g J) := by
  rw [← (index H).tsum_eq F,ENNReal.tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun g => ?_
  rw [tsum_fintype]; rfl

variable [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}

namespace Scale
variable (d : Scale L a M N ε) {B : H → ℝ≥0∞}

theorem cost_finite (h : Moment L a M B) (g : Fin (m+1) → H) :
    d.cost B g ≠ ⊤ := by
  have H₁ : (∑ _ : ↥(choices m), d.cost B g) ≠ ⊤ := d.costG_ne_top h g
  exact (ENNReal.sum_ne_top.mp H₁) ⟨∅,by simp⟩ (Finset.mem_univ _)

def fee (B : H → ℝ≥0∞) (y : Chart H) := (d.cost B y.g).toReal

theorem fee_nonneg (B : H → ℝ≥0∞) (y : Chart H) : 0 ≤ d.fee B y := ENNReal.toReal_nonneg

theorem fee_charged (h : Moment L a M B) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hs : Summable fun m => d.rate m * w m) :
    Summable (fun y : Chart H => d.fee B y * w y.m) ∧
      ∑' y : Chart H, d.fee B y * w y.m ≤ ∑' m, d.rate m * w m := by
  have hh : ∑' y : Chart H, d.cost B y.g * ENNReal.ofReal (w y.m) ≤
      ENNReal.ofReal (∑' m, d.rate m * w m) := by
    rw [Chart.tsum_en,ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (d.rate_nonneg _) (hw _)) hs]
    refine ENNReal.tsum_le_tsum fun m => ?_
    change ∑' g : Fin (m+1) → H, ∑ _ : ↥(choices m), d.cost B g * ENNReal.ofReal (w m) ≤ _
    simp only [← Finset.sum_mul,ENNReal.tsum_mul_right, ENNReal.ofReal_mul (d.rate_nonneg m)]
    exact mul_le_mul' (d.costs h m) le_rfl
  have hne (y : Chart H) : d.cost B y.g * ENNReal.ofReal (w y.m) ≠ ⊤ :=
    ENNReal.mul_ne_top (d.cost_finite h _) ENNReal.ofReal_ne_top
  have he (y : Chart H) : (d.cost B y.g * ENNReal.ofReal (w y.m)).toReal = d.fee B y * w y.m :=
    by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hw _)]; rfl
  constructor
  · have h' := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh)
    simpa only [he] using h'
  · have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.tsum_toReal_eq hne, ENNReal.toReal_ofReal
      (tsum_nonneg fun i => mul_nonneg (d.rate_nonneg i) (hw i))] at h'
    simpa only [he] using h'

theorem fees (h : Moment L a M B) :
    Summable (d.fee B) ∧ ∑' y, d.fee B y ≤ d.X := by
  have h' := d.fee_charged h (fun _ => 1) (fun _ => zero_le_one) (by simpa using d.rate_summable)
  simp only [mul_one] at h'
  exact ⟨h'.1,h'.2.trans d.rate_tsum⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ} {τ : I}

def cell (τ : I) (p : H → A) (P : Piece) (x : Chart H) (t : Fin x.m → ℝ)
    (F : Sections H A) (y : Chart H) : A :=
  ∫ u in simplex y.m, d.kernel τ P x t y.g y.J u • (product p y.g * ev y u F)

omit [CompleteSpace A] in
theorem cell_integrable (τ : I) (p : H → A) (P : Piece) (x : Chart H) (t : Fin x.m → ℝ)
    (F : Sections H A) (y : Chart H) :
    IntegrableOn (fun u => d.kernel τ P x t y.g y.J u • (product p y.g * ev y u F))
      (simplex y.m) volume :=
  d.term_integrable τ p P x t F y.g ⟨y.J,y.sub⟩

omit [CompleteSpace A] in
theorem cost_est {y : Chart H} {f : (Fin y.m → ℝ) → A} (h : Moment L a M B)
    {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ u ∈ simplex y.m, ‖f u‖ₑ ≤ d.envelope B y.g u * ENNReal.ofReal c) :
    ‖∫ u in simplex y.m, f u‖ ≤ d.fee B y * c := by
  have h₁ : ‖∫ u in simplex y.m, f u‖ₑ ≤ d.cost B y.g * ENNReal.ofReal c := by
    rw [cost,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem (measurable_simplex y.m)] with u hu using hf u hu
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (d.cost_finite h _) ENNReal.ofReal_ne_top) h₁
  rw [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at he
  exact he

omit [CompleteSpace A] in
theorem cell_le (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) (τ : I)
    (ht : t ∈ simplex x.m) (F : Sections H A) (y : Chart H)
    {c : ℝ} (hc : 0 ≤ c) (hF : ∀ u ∈ simplex y.m, ‖ev y u F‖ ≤ c) :
    ‖d.cell τ p P x t F y‖ ≤ d.fee (fun i => ‖p i‖ₑ) y * c := by
  refine d.cost_est hp hc fun u hu => ?_
  refine (enorm_smul_prod p y.g _ _).trans (mul_le_mul' (d.kernel_le hP ht y.sub hu _ τ y.g) ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hF u hu)

omit [CompleteSpace A] in
theorem cell_summable (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) (τ : I)
    (ht : t ∈ simplex x.m) (F : Sections H A) :
    Summable fun y => ‖d.cell τ p P x t F y‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun y => d.cell_le hp hP τ ht F y (norm_nonneg _) (fun u _ => ev_norm y u F))
    ((d.fees hp).1.mul_right _)

theorem ev_of_sum {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : E) (j : E →L[ℝ] V) (T : ℕ → E →L[ℝ] E)
    (h : Summable fun n => ‖T n‖) :
    j ((∑' n, T n) F) = ∑' n, j (T n F) :=
  (j.hasSum ((ContinuousLinearMap.apply ℝ E F).hasSum h.of_norm.hasSum)).tsum_eq.symm

theorem op_eq (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) (τ : I)
    (ht : t ∈ simplex x.m) (F : Sections H A) :
    ev x t (d.op τ hp hP F) = ∑' y : Chart H, d.cell τ p P x t F y := by
  rw [Chart.tsum (d.cell_summable hp hP τ ht F).of_norm]
  refine (ev_of_sum F (ev x t) (fun n => d.homogeneous τ n hp hP)
    (d.represents τ hp hP).summable).trans (tsum_congr fun k => ?_)
  exact d.homogeneous_apply τ hp hP k x ht F

end Scale
end Bost.An.Rows
