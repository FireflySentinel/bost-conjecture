module

public import Bost.Index.KernelJetMajorant

@[expose] public section

noncomputable section
open Set Function
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Kernel

theorem smoothCompact_iteratedDeriv_bound (k : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |iteratedDeriv k φ t| ≤ M := by
  induction k generalizing φ with
  | zero =>
    obtain ⟨M,hM⟩ := hφ.continuous.bounded_above_of_compact_support hs
    exact ⟨max M 0,le_max_right _ _,fun t => by simpa only [iteratedDeriv_zero,Real.norm_eq_abs] using (hM t).trans (le_max_left _ _)⟩
  | succ k ih =>
    rw [iteratedDeriv_succ']
    exact ih hφ.deriv' (hs.deriv)

theorem cut_deriv_compact : HasCompactSupport (deriv cut) := by
  refine (isCompact_Icc (a := (2:ℝ)) (b := 3)).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra he
  exact ht (cut_deriv_zero (by simpa only [Set.mem_Icc,not_and_or,not_le] using he))

theorem cut_iteratedDeriv_bound (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |iteratedDeriv k cut t| ≤ M := by
  cases k with
  | zero =>
    refine ⟨1,zero_le_one,fun t => ?_⟩
    simp only [iteratedDeriv_zero,cut,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  | succ k =>
    rw [iteratedDeriv_succ']
    exact smoothCompact_iteratedDeriv_bound k cut_smooth.deriv' cut_deriv_compact

theorem affine_allJet_bound (q : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hbd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |iteratedDeriv k φ t| ≤ M) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (i j : ℤ) (v : ℤ → ℝ) (l : List ℤ),
      l.length ≤ q → |clockJet l (fun w => φ (w i-w j)) v| ≤ M := by
  induction q generalizing φ with
  | zero =>
    obtain ⟨M,hM,hb⟩ := hbd 0
    refine ⟨M,hM,fun i j v l hl => ?_⟩
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    simpa only [clockJet,iteratedDeriv_zero] using hb (v i-v j)
  | succ q ih =>
    obtain ⟨M,hM,hb⟩ := hbd 0
    have hbd' (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |iteratedDeriv k (deriv φ) t| ≤ M := by
      rw [← iteratedDeriv_succ']; exact hbd (k+1)
    obtain ⟨B,hB,hbd⟩ := ih hφ.deriv' hbd'
    refine ⟨max M B,hM.trans (le_max_left _ _),fun i j v l hl => ?_⟩
    rcases List.eq_nil_or_concat l with rfl|⟨l,k,rfl⟩
    · exact (by simpa only [clockJet,iteratedDeriv_zero] using hb (v i-v j) :
        |clockJet [] (fun w => φ (w i-w j)) v| ≤ M).trans (le_max_left _ _)
    · let e := (if i = k then (1:ℝ) else 0)-(if j = k then 1 else 0)
      have he : |e| ≤ 1 := by dsimp [e]; split <;> split <;> norm_num
      have hC : CD ∞ (fun w : ℤ → ℝ => w i-w j) := (CD.coord _).sub (CD.coord _)
      have hpd : pd k (fun w => φ (w i-w j)) = fun w => e * deriv φ (w i-w j) := by
        funext w
        rw [pd_comp (hφ.differentiable (by simp)) (hC.of_le (by simp)),
          pd_sub (CD.coord _) (CD.coord _),pd_coord,pd_coord,smul_eq_mul]
      rw [List.concat_eq_append,clockJet_append]
      change |clockJet l (pd k (fun w => φ (w i-w j))) v| ≤ _
      rw [hpd,clockJet_mul_const l e (CD.comp hφ.deriv' hC),abs_mul]
      have hl' : l.length ≤ q := by simpa using hl
      exact ((mul_le_mul he (hbd i j v l hl') (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans (le_max_right _ _)

theorem cut_clockJet_bound (q : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (v : ℤ → ℝ) (i : ℤ) (n : ℕ) (L : List ℤ),
    L.length ≤ q → |clockJet L (fun w => cut (len w i n)) v| ≤ M ∧
      |clockJet L (fun w => deriv cut (len w i n)) v| ≤ M := by
  obtain ⟨A,hA,ha⟩ := affine_allJet_bound q cut_smooth cut_iteratedDeriv_bound
  obtain ⟨B,hB,hb⟩ := affine_allJet_bound q cut_smooth.deriv' (fun k => by rw [← iteratedDeriv_succ']; exact cut_iteratedDeriv_bound (k+1))
  refine ⟨max 1 (max A B),le_max_left _ _,fun v i n L hL => ⟨?_,?_⟩⟩
  · exact (ha (i+n) i v L hL).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hb (i+n) i v L hL).trans ((le_max_right _ _).trans (le_max_right _ _))

end Bost.Index
