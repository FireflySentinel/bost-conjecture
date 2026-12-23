module

public import Bost.An.Finite.Charts

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory
open scoped unitInterval ENNReal
namespace Bost.An.Rows
variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}

def kept (L : WordLen H) (k : ℕ) := {x : Chart H | x.m ≤ k ∧ size L x.g ≤ k}

theorem finite_kept (L : WordLen H) (k : ℕ) : (kept L k).Finite := by
  let U (m : ℕ) := {g : Fin (m+1) → H | size L g ≤ k}
  let V (m : ℕ) := (U m).sigma (fun _ => Set.univ (α:=↥(choices m)))
  have h₁ (m : ℕ) : (V m).Finite :=
    (finite_words L (m+1) k).sigma fun _ _ => Set.finite_univ
  have h₂ : ((Set.Iic k).sigma V).Finite := (Set.finite_Iic k).sigma fun m _ => h₁ m
  refine (h₂.image (Chart.index H)).subset ?_
  intro x hx
  exact ⟨⟨x.m,x.g,⟨x.J,x.sub⟩⟩,⟨hx.1,hx.2,Set.mem_univ _⟩,rfl⟩

def block (L : WordLen H) (k : ℕ) := (finite_kept L k).toFinset

@[simp] theorem mem_block (x : Chart H) (k : ℕ) :
    x ∈ block L k ↔ x.m ≤ k ∧ size L x.g ≤ k :=
  (finite_kept L k).mem_toFinset

theorem origin_block (L : WordLen H) (k : ℕ) : Chart.origin H ∈ block L k := by
  simp [Chart.origin,size,L.len_one]

def tailFactor (a : ℝ) (k m : ℕ) := if k < m then 1 else Real.exp (-a*k)

theorem tail_pos (a : ℝ) (k m : ℕ) : 0 < tailFactor a k m := by
  unfold tailFactor
  split <;> positivity

theorem tail_le (ha : 0 < a) (k m : ℕ) : tailFactor a k m ≤ 1 := by
  unfold tailFactor
  split
  · exact le_rfl
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem tail_zero (ha : 0 < a) (m : ℕ) :
    Tendsto (fun k : ℕ => tailFactor a k m) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop_of_neg
    (neg_lt_zero.mpr ha))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  simp [Function.comp,tailFactor,not_lt.mpr hk]

namespace Scale
variable (d : Scale L a M N ε) {B : H → ℝ≥0∞}

theorem tail_summable (k : ℕ) : Summable fun m => d.rate m * tailFactor a k m :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (d.rate_nonneg _) (tail_pos _ _ _).le)
    (fun m => mul_le_of_le_one_right (d.rate_nonneg m) (tail_le d.ha _ _)) d.rate_summable

theorem tail_exists : ∃ k : ℕ, ∑' m, d.rate m * tailFactor a k m ≤ d.tiny := by
  have ht : Tendsto (fun k : ℕ => ∑' m, d.rate m * tailFactor a k m) atTop
      (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound:=d.rate) d.rate_summable (fun m => ?_)
      (Eventually.of_forall fun k m => ?_)
    · simpa using (tail_zero d.ha m).const_mul (d.rate m)
    · have h := d.rate_nonneg m
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h (tail_pos _ _ _).le)]
      exact mul_le_of_le_one_right h (tail_le d.ha k m)
  simp only [tsum_zero] at ht
  exact (ht.eventually_le_const d.tpos).exists

def depth := d.tail_exists.choose
def keptCharts := block L d.depth
theorem kept_origin : Chart.origin H ∈ d.keptCharts := origin_block _ _

def tailFee (B : H → ℝ≥0∞) (y : Chart H) := d.fee B y * tailFactor a d.depth y.m

theorem tails (h : Moment L a M B) :
    Summable (d.tailFee B) ∧ ∑' y, d.tailFee B y ≤ d.tiny := by
  have hh := d.fee_charged h (tailFactor a d.depth) (fun m => (tail_pos _ _ _).le)
    (d.tail_summable d.depth)
  exact ⟨hh.1,hh.2.trans d.tail_exists.choose_spec⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}

omit [CompleteSpace A] in
theorem cell_tail (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) (τ : I)
    (ht : t ∈ simplex x.m) (F : Sections H A) (y : Chart H) (hy : y ∉ d.keptCharts) :
    ‖d.cell τ p P x t F y‖ ≤ d.tailFee (fun i => ‖p i‖ₑ) y * ‖F‖ := by
  unfold tailFee tailFactor
  split
  · rw [mul_one]
    exact d.cell_le hp hP τ ht F y (norm_nonneg _) (fun _ _ => ev_norm _ _ _)
  next h =>
    have hk : d.depth ≤ size L y.g := by
      by_contra! hh
      exact hy ((mem_block _ _).mpr ⟨not_lt.mp h,hh.le⟩)
    rw [mul_assoc]
    refine d.cost_est hp (by positivity) fun u hu => ?_
    have he : ‖ev y u F‖ₑ ≤ ‖F‖ₑ := by
      rw [← ofReal_norm,← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (ev_norm _ _ F)
    refine (enorm_smul_prod p y.g _ _).trans ((mul_le_mul'
      (d.kernel_tail hP ht y.sub hu _ τ y.g hk) he).trans_eq ?_)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ofReal_norm]
    ac_rfl

end Scale
end Bost.An.Rows
