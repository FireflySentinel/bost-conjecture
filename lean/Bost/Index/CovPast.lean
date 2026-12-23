module

public import Bost.Index.ConcatCov

@[expose] public section

noncomputable section
open Set Function MeasureTheory Filter
open scoped ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.Index.Concat Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

def covPast (f : Form X D) : Form X D := fun L => cov (S.C.liftForm D (S.lift (trunc 0 L)) 0) (f L)

theorem D_eq_P_covPast (f : Form X D) : S.D f = S.P (S.covPast f) := rfl

theorem covPast_eq_cov_open (f : Form X D) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) :
    S.covPast f b v = cov (S.C.liftForm D (S.lift b) 0) (f b) v := by
  have hform := hv.form S.C (tame_lift S (jumps_trunc hb 0)) (tame_lift S hb) (m := 0)
    (fun i hi => by simp only [Setting.lift,Function.comp_apply,trunc,Nat.cast_zero,min_eq_left hi]) le_rfl le_rfl
  simp only [covPast,cov,Conn.liftForm,hform]

theorem trunc_col_of_pos {m : ℕ} (hm : 0 < m) (b : ℤ → X) (g : Fin (m+1) → Gh) : trunc 0 (S.col b g) = S.col b g := by
  funext i
  by_cases hi : i ≤ 0
  · simp [trunc,min_eq_left hi]
  · have hi' : 0 < i := lt_of_not_ge hi
    simp [trunc,min_eq_right hi'.le,Setting.col,Setting.ext,extLabels,hm.ne',show ¬(i + (m:ℤ) ≤ 0) by omega, min_eq_right (show (m:ℤ) ≤ i+m by omega)]

theorem covPast_col_of_pos (f : Form X D) {m : ℕ} (hm : 0 < m) (b : ℤ → X) (g : Fin (m+1) → Gh) :
    S.covPast f (S.col b g) = cov (S.C.liftForm D (S.lift (S.col b g)) 0) (f (S.col b g)) := by
  simp only [covPast,S.trunc_col_of_pos hm b g]

end Bost.Index.Setting
