module

public import Bost.LocallyCompact.CosetTimeSampling
public import Bost.LocallyCompact.CosetCurvatureBound

@[expose] public section

noncomputable section
open Set MeasureTheory

namespace Bost.LocallyCompact

open Bost.An.Cn

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def weightedTimeKernel (K : ℝ × ℝ → ℝ) (M : I → I → ℝ) (Y : ℝ → I → ℝ)
    (z : (I × ℝ) × (I × ℝ)) : ℝ :=
  K (z.1.2,z.2.2) * M z.1.1 z.2.1 * Real.sqrt (Y z.1.2 z.1.1) * Real.sqrt (Y z.2.2 z.2.1)

theorem weightedTimeKernel_memLp (K : ℝ × ℝ → ℝ) (M : I → I → ℝ) (Y : ℝ → I → ℝ)
    (hKm : Measurable K) (hK : Integrable (fun x => (K x)^2))
    (hM : ∀ i j, |M i j| ≤ 1) (hY : ∀ t i, 0 ≤ Y t i) (hYm : ∀ i, Measurable (fun t => Y t i))
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ t, ∑ i, Y t i ≤ C) :
    MemLp (weightedTimeKernel K M Y) 2 ((Sheet.vol I).prod (Sheet.vol I)) ∧
      (∫ z, (weightedTimeKernel K M Y z)^2 ∂(Sheet.vol I).prod (Sheet.vol I)) ≤
        C^2 * ∫ x, (K x)^2 := by
  have hsum (p : ℝ × ℝ) : (∑ i : I × I, (weightedTimeKernel K M Y (Sheet.emb i p))^2) ≤
      C^2*(K p)^2 := by
    calc
      _ ≤ (K p)^2 * ((∑ i, Y p.1 i)*(∑ j, Y p.2 j)) := by
        rw [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        change (K p * M i j * Real.sqrt (Y p.1 i) * Real.sqrt (Y p.2 j))^2 ≤ _
        simp only [mul_pow,Real.sq_sqrt (hY p.1 i),Real.sq_sqrt (hY p.2 j)]
        have hk : (M i j)^2 ≤ 1 := by simpa using (sq_le_sq.mpr ((hM i j).trans (le_abs_self 1)))
        have h := mul_le_mul_of_nonneg_right hk (mul_nonneg (mul_nonneg (sq_nonneg (K p)) (hY p.1 i)) (hY p.2 j))
        convert h using 1 <;> ring
      _ ≤ _ := by
        have h := mul_le_mul (hmass p.1) (hmass p.2) (Finset.sum_nonneg fun i _ => hY p.2 i) hC
        convert mul_le_mul_of_nonneg_left h (sq_nonneg (K p)) using 1 ; ring
  have hmeas (i : I × I) : Measurable fun p => weightedTimeKernel K M Y (Sheet.emb i p) := by
    change Measurable fun p : ℝ × ℝ =>
      K p * M i.1 i.2 * Real.sqrt (Y p.1 i.1) * Real.sqrt (Y p.2 i.2)
    exact ((hKm.mul (measurable_const (a := M i.1 i.2))).mul
      ((hYm i.1).sqrt.comp measurable_fst)).mul ((hYm i.2).sqrt.comp measurable_snd)
  rw [Sheet.vol_prod]
  obtain ⟨hei,hen⟩ := Sheet.norm Sheet.em (g := weightedTimeKernel K M Y) hmeas
    (hK.const_mul (C^2)) hsum
  exact ⟨hei,hen.trans_eq (integral_const_mul _ _)⟩

end Bost.LocallyCompact
