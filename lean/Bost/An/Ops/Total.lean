import Bost.An.Ops.LayerNorm

/-! # Normally convergent simplex integrals and their sums -/
noncomputable section
open MeasureTheory Filter Topology
namespace Bost.An.Ops.Fiber
open Rows
variable {H : Type} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CompleteSpace A] {m : ℕ}

structure Total (f : Letters H m → Times m → A) (a : A) : Prop where
  int : ∀ g, IntegrableOn (f g) (simplex m)
  abs : Summable fun g => ∫ u in simplex m, ‖f g u‖
  sum : HasSum (fun g => ∫ u in simplex m, f g u) a

namespace Total
variable {f k : Letters H m → Times m → A} {a b : A}

theorem of_bound (h : ∀ g, IntegrableOn (f g) (simplex m))
    {c : Letters H m → Times m → ℝ} (hi : ∀ g, IntegrableOn (c g) (simplex m))
    (hs : Summable fun g => ∫ u in simplex m, c g u)
    (hb : ∀ g, ∀ u ∈ simplex m, ‖f g u‖ ≤ c g u) :
    Total f (∑' g, ∫ u in simplex m, f g u) := by
  have ha : Summable fun g => ∫ u in simplex m, ‖f g u‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun g => integral_mono_ae (h g).norm (hi g) ?_) hs
    filter_upwards [ae_restrict_mem (measurable_simplex m)] with u hu using hb g u hu
  exact ⟨h,ha,(Summable.of_norm_bounded ha (fun _ => norm_integral_le_integral_norm _)).hasSum⟩

omit [CompleteSpace A] in
theorem value (h : Total f a) : (∑' g, ∫ u in simplex m, f g u) = a := h.sum.tsum_eq

omit [CompleteSpace A] in
theorem add (h : Total f a) (l : Total k b) :
    Total (fun g u => f g u + k g u) (a+b) := by
  refine ⟨fun g => (h.int g).add (l.int g),?_,(h.sum.add l.sum).congr_fun fun g =>
    (integral_add (h.int g) (l.int g))⟩
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun g => ?_) (h.abs.add l.abs)
  rw [← integral_add (h.int g).norm (l.int g).norm]
  exact integral_mono ((h.int g).add (l.int g)).norm ((h.int g).norm.add (l.int g).norm)
    fun _ => norm_add_le _ _

omit [CompleteSpace A] in
theorem smul (h : Total f a) (r : ℝ) :
    Total (fun g u => r • f g u) (r • a) := by
  refine ⟨fun g => Integrable.smul r (h.int g),?_,(h.sum.const_smul r).congr_fun fun g =>
    (integral_smul r _)⟩
  simpa only [norm_smul,integral_const_mul] using h.abs.mul_left ‖r‖

omit [CompleteSpace A] in
theorem sub (h : Total f a) (l : Total k b) :
    Total (fun g u => f g u - k g u) (a-b) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (l.smul (-1))

omit [CompleteSpace A] in
theorem finite {ι : Type*} (s : Finset ι) {f : ι → Letters H m → Times m → A}
    {a : ι → A} (h : ∀ i ∈ s, Total (f i) (a i)) :
    Total (fun g u => ∑ i ∈ s, f i g u) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => integrable_zero _ _ _,by simp,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace A] in
theorem absolute (h : Total f a) :
    Absolute (fun g => {u | Interior u}.indicator (f g)) := by
  have he (g) : {u | Interior u}.indicator (f g) =ᵐ[volume] (simplex m).indicator (f g) := by
    have hh := ae_interior m
    rw [ae_restrict_iff' (measurable_simplex m)] at hh
    filter_upwards [hh] with u hu
    by_cases hu' : u ∈ simplex m
    · rw [Set.indicator_of_mem hu',Set.indicator_of_mem (show u ∈ {u | Interior u} from hu hu')]
    rw [Set.indicator_of_notMem hu',Set.indicator_of_notMem
      (show u ∉ {u | Interior u} from fun e => hu' e.1)]
  refine ⟨fun g => ((h.int g).integrable_indicator (measurable_simplex m)).congr (he g).symm,
    h.abs.congr fun g => ?_⟩
  rw [← integral_indicator (measurable_simplex m)]
  apply integral_congr_ae
  filter_upwards [he g] with u hu
  rw [hu]
  by_cases h : u ∈ simplex m <;> simp [h]

end Total
end Bost.An.Ops.Fiber
