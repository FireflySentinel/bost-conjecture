import Bost.An.Rows.Chart

/-! # Old and new times in the cut charts -/
noncomputable section
namespace Bost.An.Rows
open Ops Kernel
variable {H : Type} [Group H] {m : ℕ} {t : Fin m → ℝ} {i j : ℤ}

theorem time_mono (ht : t ∈ simplex m) : Monotone (time t) := by
  intro i j hij
  unfold time
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
  · exact_mod_cast hij
  · exact le_trans (by exact_mod_cast h₁ : (i:ℝ) ≤ 0) (ht.2 _).1
  · linarith [show (i:ℝ) ≤ 0 by exact_mod_cast h₁]
  · omega
  · exact ht.1 (Fin.mk_le_mk.mpr (by omega))
  · exact (ht.2 _).2
  · omega
  · omega
  · exact le_rfl

theorem time_bound (t : Fin m → ℝ) (ht : t ∈ simplex m) (i : ℤ) : time t i ≤ 9 := by
  unfold time
  split_ifs with h h'
  · linarith [show (i:ℝ) ≤ 0 by exact_mod_cast h]
  · exact (ht.2 _).2
  · exact le_rfl

theorem Interior.strict (ht : Interior t) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ m) :
    time t i < time t j := by
  obtain ⟨k,rfl⟩ := exists_pos j (m:=m) (by rw [future,Finset.mem_Ioc]; omega)
  by_cases he : i = 0
  · rw [he,time_zero,time_pos]
    exact ht.2.2 k
  obtain ⟨q,rfl⟩ := exists_pos i (m:=m) (by rw [future,Finset.mem_Ioc]; omega)
  rw [time_pos,time_pos]
  exact ht.2.1 (by unfold pos at hij; omega)

namespace Chart
variable (x : Chart H) {t : Fin x.m → ℝ} {u : Fin m → ℝ}

omit [Group H] in
theorem v_tail (t : Fin x.m → ℝ) (hi : 0 ≤ i) : x.v t i = 0 := ite_eq_left hi

omit [Group H] in
theorem v_past (t : Fin x.m → ℝ) (h : i < 0) (hi : i + x.m ≤ 0) :
    x.v t i = ((i+x.m:ℤ):ℝ) - 10 := by rw [v,ite_eq_right (not_le.mpr h),ite_eq_left hi]

omit [Group H] in
theorem v_recent (t : Fin x.m → ℝ) (hi : i ≤ 0) (h : 0 < i + x.m) :
    x.v t i = time t (i+x.m) - time t x.m := by
  rcases hi.eq_or_lt with rfl|hi
  · simp
  rw [v,ite_eq_right (not_le.mpr hi),ite_eq_right (not_le.mpr h)]

omit [Group H] in
theorem recent_bound (ht : t ∈ simplex x.m) (hi : i ≤ 0) (h : 0 < i+x.m) :
    -10 < x.v t i := by
  rw [x.v_recent t hi h]
  have h' := time_mono ht h.le
  rw [time_zero] at h'
  linarith [time_bound t ht x.m]

omit [Group H] in
theorem distant (t : Fin x.m → ℝ) (hi : i < 0) (h : i+x.m ≤ 0) :
    x.v t i ≤ -10 := by
  rw [x.v_past t hi h]
  have he : ((i+x.m:ℤ):ℝ) ≤ 0 := by exact_mod_cast h
  linarith

omit [Group H] in
theorem earlier (t : Fin x.m → ℝ) (hi : i < 0) (hij : i < j)
    (hj : j ≤ 0) (h : j + x.m ≤ 0) : x.v t i < x.v t j := by
  rcases hj.eq_or_lt with rfl|hj
  · rw [x.v_zero]
    linarith [x.distant t hi (by omega)]
  rw [x.v_past t hi (by omega),x.v_past t hj h]
  exact sub_lt_sub_right (by exact_mod_cast (show i + x.m < j + x.m by omega)) _

omit [Group H] in
theorem ordered (ht : Interior t) : Ordered (x.v t) := by
  constructor
  · intro j hj
    by_cases h : j+x.m ≤ 0
    · exact x.earlier t (by omega) (by omega) hj h
    by_cases hi : (j-1)+x.m ≤ 0
    · exact (x.distant t (by omega) hi).trans_lt (x.recent_bound ht.1 hj (by omega))
    rw [x.v_recent t (by omega : j-1 ≤ 0) (by omega),x.v_recent t hj (by omega)]
    exact sub_lt_sub_right (ht.strict (by omega) (by omega) (by omega)) _
  · refine ⟨-(x.m:ℤ)-1,by omega,?_⟩
    rw [x.v_zero]
    linarith [x.distant t (i:=-(x.m:ℤ)-1) (by omega) (by omega)]

omit [Group H] in
theorem mono (ht : t ∈ simplex x.m) : Monotone (x.v t) := by
  suffices hm : ∀ i j : ℤ, i ≤ j → j ≤ 0 → x.v t i ≤ x.v t j by
    intro i j hij
    have he (k : ℤ) : x.v t (min k 0) = x.v t k := by
      cases le_total k 0 with
      | inl h => rw [min_eq_left h]
      | inr h => rw [min_eq_right h,x.v_zero,x.v_tail t h]
    rw [← he i,← he j]
    exact hm _ _ (min_le_min hij le_rfl) (min_le_right _ _)
  intro i j hij hj
  rcases hij.eq_or_lt with rfl|hij
  · exact le_rfl
  by_cases h : j+x.m ≤ 0
  · exact (x.earlier t (by omega) hij hj h).le
  by_cases hi : i+x.m ≤ 0
  · exact (x.distant t (by omega) hi).trans (x.recent_bound ht hj (by omega)).le
  rw [x.v_recent t (by omega : i ≤ 0) (by omega),x.v_recent t hj (by omega)]
  exact sub_le_sub (time_mono ht (by omega)) le_rfl

def toRow (t : Fin x.m → ℝ) (ht : Interior t) : Row H where
  x := ⟨x.b,x.tame,fun i hi => by simp [b,min_eq_right hi]⟩
  c := 1
  v := x.v t
  hv := x.ordered ht
  I := x.mark
  old i hi := (x.old i hi).le

omit [Group H] in
theorem clock_old (t : Fin x.m → ℝ) (u : Fin m → ℝ) (hi : i ≤ 0) :
    x.clock t u i = x.v t i := ite_eq_left hi

theorem track (ht : t ∈ simplex x.m) (hu : u ∈ simplex m) (g : Fin (m+1) → H) :
    Track (x.clock t u) (x.path g) u g := by
  refine ⟨?_,x.tame_path g,x.clock_zero t u,?_,x.path_step g⟩
  · intro i j hij
    by_cases hj : j ≤ 0
    · rw [x.clock_old t u (i:=i) (by omega),x.clock_old t u hj]
      exact x.mono ht hij
    rw [x.clock_nonneg t u (i:=j) (by omega)]
    by_cases hi : 0 ≤ i
    · rw [x.clock_nonneg t u hi]
      exact time_mono hu hij
    rw [x.clock_old t u (i:=i) (by omega)]
    exact (x.mono ht (show i ≤ 0 by omega)).trans (by
      rw [x.v_zero,← time_zero u]; exact time_mono hu (by omega))
  · intro i
    rw [x.clock_nonneg t u (by unfold pos; omega),time_pos]

theorem before (ht : Interior t) (hu : Interior u) : Before (x.clock t u) m := by
  constructor
  · intro i hi
    change x.clock t u (i-1+m) < x.clock t u (i+m)
    by_cases h : i+m ≤ 0
    · rw [x.clock_old t u (by omega : i-1+m ≤ 0),x.clock_old t u h,
        show i-1+(m:ℤ) = i+m-1 by omega]
      exact (x.ordered ht).inc _ h
    rw [x.clock_nonneg t u (by omega : 0 ≤ i-1+m),
      x.clock_nonneg t u (by omega : 0 ≤ i+m)]
    exact hu.strict (by omega) (by omega) (by omega)
  · obtain ⟨i,hi,h⟩ := (x.ordered ht).past
    refine ⟨i-m,by omega,?_⟩
    change x.clock t u (i-m+m) < x.clock t u (0+m) - 1
    rw [sub_add_cancel,x.clock_old t u hi]
    have hh := (x.track ht.1 hu.1 (fun _ => 1)).mono (show (0:ℤ) ≤ 0+m by omega)
    rw [x.clock_zero] at hh
    rw [x.v_zero] at h
    linarith

end Chart
end Bost.An.Rows
