module

public import Bost.Index.UniformTermJets

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff Topology

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.LocallyCompact.HaarWords

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

theorem openTo_shift_chain {v w : ℤ → ℝ} {m : ℕ} (hv : OpenTo 0 v) (hw : Chain m v w)
    (hs : ∀ i : ℕ, i < m → w i < w ((i+1:ℕ):ℤ)) :
    OpenTo 0 (w ∘ Reidx.shift m) := by
  have hv' : OpenCuts (tailFix 0 v) := hv
  let w' : ℤ → ℝ := fun i => if (m:ℤ) < i then tailFix 0 v i else w i
  have he' (i : ℤ) (hi : i ≤ (m:ℤ)) : w' i = w i := ite_eq_right hi.not_gt
  have hw' : Chain m (tailFix 0 v) w' := by
    refine ⟨?_,?_⟩
    · intro j hj
      rcases hj with h | h
      · rw [he' _ (by omega),hw.1 j (Or.inl h),tailFix,ite_eq_left h]
      · exact ite_eq_left h
    · intro i hi
      rw [he' _ (by omega),he' _ (by omega)]
      exact hw.2 i hi
  have H := openCuts_tailFix_chain hv' hw' (fun i hi => by
    rw [he' _ (by omega),he' _ (by omega)]; exact hs i hi)
  have htail : tailFix m w' = tailFix m w := by
    funext i
    unfold tailFix
    by_cases hi : i ≤ (m:ℤ)
    · rw [ite_eq_left hi,ite_eq_left hi,he' _ hi]
    · rw [ite_eq_right hi,ite_eq_right hi,he' _ le_rfl]
  rw [htail] at H
  have he : tailFix 0 (w ∘ Reidx.shift m) = tailFix m w ∘ Reidx.shift m := by
    funext i
    change tailFix 0 (w ∘ Reidx.shift m) i = tailFix m w (Reidx.shift m i)
    have hi' : Reidx.shift m i ≤ (m:ℤ) ↔ i ≤ 0 := by rw [Reidx.shift_apply]; omega
    unfold tailFix
    by_cases hi : i ≤ 0
    · rw [ite_eq_left hi,ite_eq_left (hi'.2 hi)]; rfl
    · rw [ite_eq_right hi,ite_eq_right (fun h => hi (hi'.1 h))]
      simp only [comp_apply,Reidx.shift_apply,zero_add,sub_zero,Int.cast_zero]
      push_cast; ring
  change OpenCuts (tailFix 0 (w ∘ Reidx.shift m))
  rw [he]
  exact openCuts_shift H m (by positivity)

theorem openCuts_to_openTo {v : ℤ → ℝ} (hv : OpenCuts v) : OpenTo 0 v := by
  refine ⟨?_,?_⟩
  · intro i j hij
    by_cases hj : j ≤ 0
    · simp only [tailFix,ite_eq_left hj,ite_eq_left (hij.le.trans hj)]
      exact hv.strict hij
    by_cases hi : i ≤ 0
    · simp only [tailFix,ite_eq_right hj,ite_eq_left hi,Int.cast_zero,sub_zero]
      have h := hv.strict.monotone hi
      have h' : (0:ℝ) < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
      linarith
    · simp only [tailFix,ite_eq_right hj,ite_eq_right hi,Int.cast_zero,sub_zero]
      gcongr
  · obtain ⟨j,hj⟩ := hv.past
    have hj₀ : j ≤ 0 := by by_contra h; linarith [hv.strict (lt_of_not_ge h)]
    exact ⟨j,by simpa only [tailFix,ite_eq_left hj₀,ite_eq_left (le_refl (0:ℤ))] using hj⟩

theorem openTo_perturb {v : ℤ → ℝ} (hv : OpenTo 0 v) (i : ℤ) :
    ∀ᶠ t in 𝓝 (v i), OpenTo 0 (update v i t) := by
  by_cases hi : i ≤ 0
  · have h : v i = tailFix 0 v i := (ite_eq_left hi).symm
    rw [h]
    filter_upwards [hv.perturb i] with t ht
    have H : OpenTo 0 (update (tailFix 0 v) i t) := openCuts_to_openTo ht
    change OpenCuts (tailFix 0 (update v i t))
    have he : tailFix 0 (update v i t) = tailFix 0 (update (tailFix 0 v) i t) := by
      funext j
      have h₀ (j : ℤ) (hj : j ≤ 0) : update v i t j = update (tailFix 0 v) i t j := by
        by_cases h : j = i <;> simp [h,tailFix,hj]
      by_cases hj : j ≤ 0
      · simpa only [tailFix,ite_eq_left hj] using h₀ j hj
      · simp only [tailFix,ite_eq_right hj]
        rw [h₀ 0 le_rfl]
    rw [he]
    exact H
  · exact Eventually.of_forall fun t => by
      change OpenCuts (tailFix 0 (update v i t))
      have he : tailFix 0 (update v i t) = tailFix 0 v := by
        funext j
        by_cases hj : j ≤ 0
        · simp [tailFix,hj,show j ≠ i by omega]
        · simp [tailFix,hj,show (0:ℤ) ≠ i by omega]
      rw [he]
      exact hv

def EvalEq (f g : Form X D) : Prop :=
  ∀ b v I, FiniteJumps b → OpenTo 0 v → (∀ i ∈ I, i ≤ (0:ℤ)) → f b v I = g b v I

namespace EvalEq
variable {S} {f g k : Form X D}

omit [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] in
theorem refl (f : Form X D) : EvalEq f f := fun _ _ _ _ _ _ => rfl
omit [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] in
theorem symm (h : EvalEq f g) : EvalEq g f := fun b v I hb hv hI => (h b v I hb hv hI).symm
omit [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] in
theorem trans (h : EvalEq f g) (h' : EvalEq g k) : EvalEq f k := fun b v I hb hv hI =>
  (h b v I hb hv hI).trans (h' b v I hb hv hI)

omit [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] in
theorem add {f' g' : Form X D} (h : EvalEq f g) (h' : EvalEq f' g') : EvalEq (f+f') (g+g') :=
  fun b v I hb hv hI => congrArg₂ (·+·) (h b v I hb hv hI) (h' b v I hb hv hI)

omit [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] in
theorem sub {f' g' : Form X D} (h : EvalEq f g) (h' : EvalEq f' g') : EvalEq (f-f') (g-g') :=
  fun b v I hb hv hI => congrArg₂ (·-·) (h b v I hb hv hI) (h' b v I hb hv hI)

omit [Countable X] in
theorem term (S : Setting G X Gh D) (h : EvalEq f g) (m : ℕ) (a : Form X ℝ) :
    EvalEq (S.T m 9 a f) (S.T m 9 a g) := by
  intro b v I hb hv hI
  apply VectorMeasure.integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [simplex,Gr.mk_apply]
  congr 1
  refine simplexRaw_congr_strict (by linarith : v 0 < v 0+9) hI m _ _ fun w J hw hw' _ hJ => ?_
  simp only [Setting.integrand,Gr.mul_apply,pull,push_shift_apply]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [h _ _ _ (jumps_col S hb z) (openTo_shift_chain hv hw hw') ?_]
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have := hJ j (Finset.mem_sdiff.mp hj).1
  omega

omit [Countable X] in
theorem derivative (S : Setting G X Gh D) (h : EvalEq f g) : EvalEq (S.D f) (S.D g) := by
  intro b v I hb hv hI
  rw [S.D_eq_P_covPast,S.D_eq_P_covPast,P_apply,P_apply]
  apply VectorMeasure.integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [covPast,cov,Gr.add_apply]
  congr 1
  · simp only [d_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    unfold pd
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [openTo_perturb hv i] with t ht
    exact h _ _ _ (jumps_col S hb z) ht (fun j hj => hI _ (Finset.mem_of_mem_erase hj))
  · simp only [Gr.mul_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [h _ _ _ (jumps_col S hb z) hv (fun j hj => hI _ (Finset.mem_sdiff.mp hj).1)]

omit [Countable X] in
theorem P (S : Setting G X Gh D) (h : EvalEq f g) : EvalEq (S.P f) (S.P g) := by
  rw [← S.T_zero_one_eq_P,← S.T_zero_one_eq_P]
  exact h.term S 0 1

omit [Countable X] in
theorem Q (S : Setting G X Gh D) (h : EvalEq f g) : EvalEq (S.Q f) (S.Q g) := by
  intro b v I hb hv hI
  change S.D f b v I + (∑' m, S.T m 9 (Wpart S m) f b v I) =
    S.D g b v I + (∑' m, S.T m 9 (Wpart S m) g b v I)
  exact congrArg₂ (·+·) (h.derivative S b v I hb hv hI)
    (tsum_congr fun m => h.term S m (Wpart S m) b v I hb hv hI)

omit [Countable X] in
theorem R (S : Setting G X Gh D) (h : EvalEq f g) : EvalEq (S.R f) (S.R g) := by
  intro b v I hb hv hI
  rw [S.R_eq_series,S.R_eq_series]
  exact tsum_congr fun m => h.term S m (S.Rpart m) b v I hb hv hI

end EvalEq

end Bost.Index.Setting
