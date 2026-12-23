module

public import Bost.An.Conn.RawValue
public import Bost.An.Conn.Gain

@[expose] public section

open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn
variable {H : Type*} [Group H] {b : ℤ → H} {v : ℤ → ℝ} {d r : ℝ}

omit [Group H] in
theorem step_letter (hb : Tame b) (hv : Monotone v) (s u : ℝ) :
    ∃ h : H, ∀ φ : H → ℝ, ev φ (stepP v b s u) = φ h := by
  let T := Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)
  have hT : ∀ m, b m ≠ b (m+1) → m ∈ T := fun m hm => by simp [T,hm]
  let S := T.filter fun i => v i < s+u
  by_cases hS : S.Nonempty
  · let j := S.max' hS
    have hj : v j < s+u := (Finset.mem_filter.mp (S.max'_mem hS)).2
    refine ⟨b (j+1), fun φ => ?_⟩
    have he (i : ℤ) (hi : i ∈ T) : heav (u-(v i-s)) = before j i := by
      have hh : 0 < u-(v i-s) ↔ i ≤ j :=
        ⟨fun h => Finset.le_max' S i (Finset.mem_filter.mpr ⟨hi, by linarith⟩),
         fun h => by linarith [hv h]⟩
      simp only [heav,before,hh]
    rw [step_eval hb hT,Finset.sum_congr rfl (fun i hi => by rw [he i hi] :
      ∀ i ∈ T, heav (u-(v i-s)) * (φ (b i)-φ (b (i+1))) = before j i * (φ (b i)-φ (b (i+1)))),
      before_eval hb hT,sub_sub_cancel]
  · refine ⟨bL b,fun φ => ?_⟩
    rw [step_eval hb hT,sub_eq_self]
    refine Finset.sum_eq_zero fun i hi => ?_
    have he : ¬ 0 < u-(v i-s) := fun h => hS ⟨i,Finset.mem_filter.mpr ⟨hi,by linarith⟩⟩
    simp [heav,he]

omit [Group H] in
theorem step_segment (hb : Tame b) (hv : Monotone v) (s u : ℝ) (j : ℤ)
    (hleft : v j < s+u) (hright : s+u ≤ v (j+1)) (φ : H → ℝ) :
    ev φ (stepP v b s u) = φ (b (j+1)) := by
  let T := hb.toFinset
  have hT (i : ℤ) (hi : b i ≠ b (i+1)) : i ∈ T := hb.mem_toFinset.mpr hi
  have he (i : ℤ) : heav (u-(v i-s)) = before j i := by
    have hi : 0 < u-(v i-s) ↔ i ≤ j := by
      constructor
      · intro h
        by_contra! hn
        have hm := hv (show j+1 ≤ i by omega)
        linarith
      · intro h
        linarith [hv h]
    simp only [heav,before,hi]
  rw [step_eval hb hT]
  simp_rw [he]
  rw [before_eval hb hT,sub_sub_cancel]

omit [Group H] in
theorem step_meas (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) (φ : H → ℝ) :
    Measurable fun u => ev φ (stepP v b s u) := by
  let T := Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)
  have hT : ∀ m, b m ≠ b (m+1) → m ∈ T := fun m hm => by simp [T,hm]
  simp_rw [step_eval hb hT]
  exact measurable_const.sub (Finset.measurable_sum _ fun i _ =>
    (heav_dist.meas.comp (measurable_id.sub measurable_const)).mul measurable_const)

omit [Group H] in
theorem ev_coords (P : H →₀ ℝ) (h : H) [DecidableEq H] :
    ev (fun y => if h = y then 1 else 0) P = P h := by
  simp [ev_apply,Finsupp.sum,Finset.sum_ite_eq,Finsupp.mem_support_iff]
  exact Eq.symm

omit [Group H] in
theorem step_coord (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) (h : H) :
    Measurable (fun u => stepP v b s u h) := by
  classical
  simpa only [ev_coords] using step_meas hb v s (fun y => if h = y then 1 else 0)

variable (L : WordLen H)

def rawG (r : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (z : ℝ × ℝ) :=
  ev (fun y => ev (K0 L r y) (stepP v b s z.2)) (stepP v b s z.1)

theorem rawG_meas (hb : Tame b) (r : ℝ) (v : ℤ → ℝ) (s : ℝ) : Measurable (rawG L r v b s) := by
  obtain ⟨S,hS⟩ := exists_letters hb
  have he (z : ℝ × ℝ) : rawG L r v b s z = ∑ y ∈ S, stepP v b s z.1 y *
      ev (K0 L r y) (stepP v b s z.2) := lin_eq_sum _ (avg_support hb hS _ _ _)
  rw [funext he]
  exact Finset.measurable_sum _ fun y _ =>
    ((step_coord hb v s y).comp measurable_fst).mul ((step_meas hb v s _).comp measurable_snd)

theorem rawG_diag (hr : 0 < r) (hb : Tame b) (hv : Monotone v) (s u : ℝ) :
    rawG L r v b s (u,u) = 1 := by
  obtain ⟨x,hx⟩ := step_letter hb hv s u
  unfold rawG
  simp only [hx,K0,inv_mul_cancel,L.len_one,Nat.cast_zero,tent_eq_one hr hr.le]

theorem rawG_abs (hb : Tame b) (hv : Monotone v) (r s : ℝ) (z : ℝ × ℝ) :
    |rawG L r v b s z| ≤ 4 := by
  obtain ⟨x,hx⟩ := step_letter hb hv s z.1
  obtain ⟨y,hy⟩ := step_letter hb hv s z.2
  rw [rawG,hx,hy,K0,abs_of_nonneg (tent_nonneg _ _)]
  exact (tent_le_one _ _).trans (by norm_num)

theorem rawG_symm (hb : Tame b) (hv : Monotone v) (r s : ℝ) (z : ℝ × ℝ) :
    rawG L r v b s z.swap = rawG L r v b s z := by
  obtain ⟨x,hx⟩ := step_letter hb hv s z.1
  obtain ⟨y,hy⟩ := step_letter hb hv s z.2
  simp only [rawG,Prod.fst_swap,Prod.snd_swap,hx,hy]
  exact K0_symm L _ _ _

end Bost.An.Cn
