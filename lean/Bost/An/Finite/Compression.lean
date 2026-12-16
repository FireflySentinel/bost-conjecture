import Bost.An.Finite.Truncate

/-! # Discarding columns, with estimates in the operator norm -/
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal
namespace Bost.An.Rows

theorem tail_of_sum {ι V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    {f : ι → V} {r : ι → ℝ} (hf : Summable fun i => ‖f i‖)
    (hr : Summable r) (hr₀ : ∀ i, 0 ≤ r i)
    (s : Finset ι) (h : ∀ i ∉ s, ‖f i‖ ≤ r i) :
    ‖∑' i, f i - ∑ i ∈ s, f i‖ ≤ ∑' i, r i := by
  have h₁ := hf.of_norm.tsum_subtype_add_tsum_subtype_compl (s : Set ι)
  have ht : ∑' i : ↥(s : Set ι), f i = ∑ i ∈ s, f i := Finset.tsum_subtype s f
  rw [ht] at h₁
  rw [← h₁,add_sub_cancel_left]
  have hs : Summable (fun i : ↥(s : Set ι)ᶜ => ‖f i‖) := hf.subtype _
  have ht' : Summable (fun i : ↥(s : Set ι)ᶜ => r i) := hr.subtype _
  calc
    _ ≤ ∑' i : ↥(s : Set ι)ᶜ, ‖f i‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' i : ↥(s : Set ι)ᶜ, r i :=
      hs.tsum_le_tsum (fun i => h i.val i.property) ht'
    _ ≤ _ := by
      rw [← hr.tsum_subtype_add_tsum_subtype_compl (s : Set ι)]
      exact le_add_of_nonneg_left (tsum_nonneg fun i => hr₀ i)

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem moment_bound {p : H → A} (h : Moment L a M (fun i => ‖p i‖ₑ)) (ha : 0 < a) (g : H) :
    ‖p g‖ ≤ max 1 M := by
  have hh : ‖p g‖ₑ ≤ ENNReal.ofReal (max 1 M) :=
    calc
      _ ≤ ‖p g‖ₑ * ENNReal.ofReal (L.weight a g) := le_mul_of_one_le_right (by positivity)
        (ENNReal.one_le_ofReal.mpr ((L.isWeight ha.le).one_le g))
      _ ≤ _ := (ENNReal.le_tsum g).trans (h.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans (le_max_left _ _))] at hh

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem product_bound {p : H → A} (h : Moment L a M (fun i => ‖p i‖ₑ)) (ha : 0 < a)
    {m : ℕ} (g : Fin (m+1) → H) : ‖product p g‖ ≤ (max 1 M)^(m+1) := by
  have hb := zero_le_one.trans (le_max_left (1:ℝ) M)
  apply (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hb _)).mp
  rw [ofReal_norm,ENNReal.ofReal_pow hb]
  refine (product_le p g).trans ?_
  unfold letters
  rw [show (ENNReal.ofReal (max 1 M))^(m+1) =
    ∏ _ : Fin (m+1), ENNReal.ofReal (max 1 M) by simp]
  exact Finset.prod_le_prod fun i _ => by
    dsimp only
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (moment_bound h ha _)

namespace Scale
variable (d : Scale L a M N ε) {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}

def partialOp (τ : I) (p : H → A) (P : Piece) (x : Chart H) (t : Fin x.m → ℝ)
    (F : Sections H A) := ∑ y ∈ d.keptCharts, d.cell τ p P x t F y

theorem op_partial (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) (τ : I)
    (ht : t ∈ simplex x.m) (F : Sections H A) :
    ‖ev x t (d.op τ hp hP F) - d.partialOp τ p P x t F‖ ≤ d.tiny * ‖F‖ := by
  rw [d.op_eq hp hP τ ht F]
  have h := d.tails hp
  have h₁ : ∀ y : Chart H, 0 ≤ d.tailFee (fun i => ‖p i‖ₑ) y * ‖F‖ :=
    fun y => mul_nonneg (mul_nonneg (d.fee_nonneg _ _) (tail_pos _ _ _).le) (norm_nonneg _)
  refine (tail_of_sum (d.cell_summable hp hP τ ht F) (h.1.mul_right ‖F‖) h₁
    d.keptCharts (d.cell_tail hp hP τ ht F)).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)

omit [CompleteSpace A] in
theorem partial_bound (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) (τ : I)
    (ht : t ∈ simplex x.m) (F : Sections H A) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y ∈ d.keptCharts, ∀ u ∈ simplex y.m, ‖ev y u F‖ ≤ c) :
    ‖d.partialOp τ p P x t F‖ ≤ d.X * c := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun y hy =>
    d.cell_le hp hP τ ht F y hc (h y hy))).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (((d.fees hp).1.sum_le_tsum _ fun y _ =>
    d.fee_nonneg _ y).trans (d.fees hp).2) hc

theorem op_restrict (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) (τ : I)
    (F : Sections H A) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y ∈ d.keptCharts, ∀ u ∈ simplex y.m, ‖ev y u F‖ ≤ c) :
    ‖d.op τ hp hP F‖ ≤ d.tiny * ‖F‖ + d.X * c := by
  have : 0 < d.X := d.xpos
  have : 0 < d.tiny := d.tpos
  refine sect_norm (by positivity) fun x t ht => ?_
  exact (norm_le_norm_sub_add _ (d.partialOp τ p P x t F)).trans
    (add_le_add (d.op_partial hp hP τ ht F) (d.partial_bound hp hP τ ht F hc h))

theorem op_exact (hp : Moment L a M (fun i => ‖p i‖ₑ)) (hP : P.Long) (τ : I)
    (ht : t ∈ simplex x.m) (F : Sections H A)
    (h : ∀ y ∉ d.keptCharts, ∀ u ∈ simplex y.m, ev y u F = 0) :
    ev x t (d.op τ hp hP F) = d.partialOp τ p P x t F := by
  rw [d.op_eq hp hP τ ht F]
  apply tsum_eq_sum
  intro y hy
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  simp [h y hy u hu]

end Scale
end Bost.An.Rows
