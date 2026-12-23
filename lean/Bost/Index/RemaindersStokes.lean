module

public import Bost.Index.RemaindersFiber
public import Bost.An.Ops.Stokes

@[expose] public section

noncomputable section
open MeasureTheory Function Set Filter Topology

namespace Bost.Index

open Bost.An Bost.An.Gr

theorem hasDerivAt_integral_moving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ℝ → ℝ → E) (hF : Continuous F.uncurry) (u : ℝ) :
    HasDerivAt (fun x => ∫ t in u..x, F x t) (F u u) u := by
  let G := fun x s : ℝ => F x (u + (x - u) * s)
  have hg : Continuous (Function.uncurry G) :=
    hF.comp (continuous_fst.prodMk
      (continuous_const.add ((continuous_fst.sub continuous_const).mul continuous_snd)))
  have hc : Continuous (fun x => ∫ s in (0 : ℝ)..1, G x s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1
  rw [hasDerivAt_iff_tendsto_slope]
  have he : (∫ s in (0 : ℝ)..1, G u s) = F u u := by simp [G]
  rw [← he]
  refine (hc.continuousAt.continuousWithinAt : ContinuousWithinAt _ {u}ᶜ u).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxu : x ≠ u := hx
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (F x) (x - u) u
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  rw [slope_def_module, intervalIntegral.integral_same, sub_zero, ← h,
    inv_smul_smul₀ (sub_ne_zero.mpr hxu)]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem pd_fiberM {k j : ℤ} (hkj : k ≠ j) {B : ℝ} {F : (ℤ → ℝ) → Gr A} (hF : GCD 1 F)
    {w : ℤ → ℝ} (hwB : w k ≤ B) {i : ℤ} (hij : i ≠ j) (J : Finset ℤ) :
    pd i (fun w => fiberM k j B F w J) w =
      (∫ t in w k..B, pd i (fun w => F w (insert j J)) (update w j t)) -
        if i = k then F (update w j (w k)) (insert j J) else 0 := by
  have hd := Ops.pd_integral (hF (insert j J)) w hij hwB
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl]
    let g : ℝ → ℝ → A := fun x t => F (update (update w i x) j t) (insert j J)
    have hg : Continuous g.uncurry := by
      refine contDiff_zero.1 ((hF (insert j J)).of_le (by norm_num) |>.contDiff_comp
        (γ := fun p : ℝ × ℝ => update (update w i p.1) j p.2) {i, j} w ?_ ?_)
      · intro p l hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        rw [update_of_ne hl.2, update_of_ne hl.1]
      · intro l _
        by_cases h : l = j
        · subst l; simp only [update_self]; exact contDiff_snd
        · simp only [update_of_ne h]
          by_cases h' : l = i
          · subst l; simp only [update_self]; exact contDiff_fst
          · simp only [update_of_ne h']; exact contDiff_const
    have hm := hasDerivAt_integral_moving g hg (w i)
    have hint (x : ℝ) (a b : ℝ) : IntervalIntegrable (g x) volume a b :=
      (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    have he : (fun x => fiberM i j B F (update w i x) J) =
        fun x => (∫ t in w i..B, g x t) - ∫ t in w i..x, g x t := by
      funext x
      simp only [fiberM, Gr.mk_apply, update_self]
      rw [intervalIntegral.integral_interval_sub_left (hint x _ _) (hint x _ _)]
    have hd' : HasDerivAt (fun x => ∫ t in w i..B, g x t)
        (∫ t in w i..B, pd i (fun w => F w (insert j J)) (update w j t)) (w i) := hd
    have hgw : g (w i) (w i) = F (update w j (w i)) (insert j J) := by
      simp only [g, update_eq_self]
    show deriv (fun x => fiberM i j B F (update w i x) J) (w i) = _
    rw [he, ← hgw]
    exact (hd'.sub hm).deriv
  · rw [ite_eq_right hik, sub_zero]
    have he : (fun x => fiberM k j B F (update w i x) J) =
        fun x => ∫ t in w k..B, F (update (update w i x) j t) (insert j J) := by
      funext x
      simp only [fiberM, Gr.mk_apply, update_of_ne (Ne.symm hik)]
    show deriv (fun x => fiberM k j B F (update w i x) J) (w i) = _
    rw [he]
    exact hd.deriv

theorem fiberM_stokes {k j : ℤ} (hkj : k < j) {B : ℝ} {F : (ℤ → ℝ) → Gr A} (hF : GCD 1 F)
    {w : ℤ → ℝ} (hwB : w k ≤ B) {I : Finset ℤ} (hI : ∀ i ∈ I, i < j) :
    d (fiberM k j B F) w I - fiberM k j B (d F) w I =
      (-1 : ℤ) ^ I.card • (F (update w j (w k)) I - F (update w j B) I) -
        if k ∈ I then (-1 : ℤ) ^ (I.filter (· < k)).card •
          F (update w j (w k)) (insert j (I.erase k)) else 0 := by
  have hj : j ∉ I := fun h => lt_irrefl _ (hI j h)
  have ht (i : ℤ) : IntervalIntegrable (fun t =>
      (-1 : ℤ) ^ ((insert j I).filter (· < i)).card •
      pd i (fun v => F v ((insert j I).erase i)) (update w j t)) volume (w k) B :=
    ((cont_update ((hF ((insert j I).erase i)).pd (by norm_num) i) j w).const_smul
      ((-1 : ℤ) ^ ((insert j I).filter (· < i)).card)).intervalIntegrable _ _
  have hft : (∫ t in w k..B, pd j (fun x => F x I) (update w j t)) =
      F (update w j B) I - F (update w j (w k)) I :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hF I).hasDerivAt_update le_rfl j w t)
      ((cont_update ((hF I).pd (by norm_num) j) j w).intervalIntegrable _ _)
  have hfilter : (insert j I).filter (· < j) = I := by
    rw [Finset.filter_insert, ite_eq_right (lt_irrefl _), Finset.filter_true_of_mem hI]
  have hz (z : ℤ) (f : ℝ → A) (a b : ℝ) : (∫ t in a..b, z • f t) = z • ∫ t in a..b, f t := by
    simpa only [Int.cast_smul_eq_zsmul] using intervalIntegral.integral_smul
      (a := a) (b := b) (μ := volume) (z : ℝ) f
  have hfib : fiberM k j B (d F) w I = (-1 : ℤ) ^ I.card • (F (update w j B) I -
      F (update w j (w k)) I) + ∑ i ∈ I, (-1 : ℤ) ^ (I.filter (· < i)).card •
        ∫ t in w k..B, pd i (fun v => F v (insert j (I.erase i))) (update w j t) := by
    simp only [fiberM, Gr.mk_apply, d_apply]
    rw [intervalIntegral.integral_finsetSum (fun i _ => ht i), Finset.sum_insert hj,
      Finset.erase_insert hj, hfilter, hz, hft]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := hI i hi
    rw [Finset.filter_insert, ite_eq_right (not_lt.mpr hi'.le), Finset.erase_insert_of_ne hi'.ne', hz]
  have hd : d (fiberM k j B F) w I = ∑ i ∈ I, (-1 : ℤ) ^ (I.filter (· < i)).card •
      ((∫ t in w k..B, pd i (fun v => F v (insert j (I.erase i))) (update w j t)) -
        if i = k then F (update w j (w k)) (insert j (I.erase i)) else 0) := by
    rw [d_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pd_fiberM hkj.ne hF hwB (hI i hi).ne]
  rw [hd, hfib]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq']
  abel

end Bost.Index
