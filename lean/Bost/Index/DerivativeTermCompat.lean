module

public import Bost.Index.ResidualTermCompat

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff Topology

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem lift_trunc_jumps_le (b : ℤ → X) (i : ℤ) (hi : S.lift (trunc 0 b) i ≠ S.lift (trunc 0 b) (i+1)) :
    i ≤ 0 := by
  by_contra h
  exact hi (by simp [Setting.lift,trunc,min_eq_right (by omega : 0 ≤ i),min_eq_right (by omega : 0 ≤ i+1)])

theorem covPast_clockPast {f : Form X D} (hF : ∀ b, ClockPast 0 (f b)) (b : ℤ → X) :
    ClockPast 0 (S.covPast f b) := by
  intro v w h
  have ha := form_time_past S.C (S.lift_trunc_jumps_le b) h le_rfl
  have hd : d (f b) v = d (f b) w := by
    ext I
    simp only [d_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·)
      ((show ClockPast 0 (fun v => f b v (I.erase i)) from
        fun v w h => congrArg (fun F : Gr D => F (I.erase i)) (hF b v w h)).pd i v w h)
  simp only [Setting.covPast,cov,Conn.liftForm,ha,hd,hF b _ _ h]

theorem covPast_deg {f : Form X D} (hF : ∀ b, ClockPast 0 (f b))
    (hDeg : ∀ b v I, (∃ i ∈ I, (0:ℤ) < i) → f b v I = 0) (b : ℤ → X) (v : ℤ → ℝ) :
    Below 0 (S.covPast f b v) := by
  have ha : Below 0 (S.C.liftForm D (S.lift (trunc 0 b)) 0 v) := by
    intro I hi
    simp only [Conn.liftForm,mapHom_apply,form_below S.C (S.lift_trunc_jumps_le b) le_rfl v I hi,map_zero]
  exact (Below.d (hF b) (hDeg b) v).add (ha.mul (hDeg b v))

theorem lift_insert_compatible {b : ℤ → X} (hb : FiniteJumps b) (p : ℤ) (c : X) :
    S.C.Compatible (S.lift b) (S.lift (insL p c (drop 1 b))) (collapse p) := by
  let a := S.lift (insL p c (drop 1 b))
  have he : eraseClock p a = S.lift b := by
    funext i
    simp only [eraseClock,a,Setting.lift,comp_apply,insL,drop,Nat.cast_one]
    by_cases h : i ≤ p
    · simp only [ite_eq_left h,ite_eq_left (show i-1 < p by omega),sub_add_cancel]
    · simp only [ite_eq_right h,ite_eq_right (show ¬ i < p by omega),ite_eq_right (show i ≠ p by omega),sub_add_cancel]
  have H := compatible_eraseClock (k := p) S.C (tame_lift S (jumps_insertion hb p c))
  change S.C.Compatible (eraseClock p a) a (collapse p) at H
  rw [he] at H
  exact H

theorem form_trunc_mono {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : Monotone v) :
    S.C.form (S.lift (trunc 0 b)) 0 v = S.C.form (S.lift b) 0 v := by
  let t := S.lift (trunc 0 b)
  let L := S.lift b
  have ht := tame_lift S (jumps_trunc hb 0)
  have hL := tame_lift S hb
  ext I
  exact clockJet_eq_monotone ((Conn.form_clockFinite S.C ht 0).map (fun F => F I))
    ((Conn.form_clockFinite S.C hL 0).map (fun F => F I))
    (S.C.gcd_form ht 0 I) (S.C.gcd_form hL 0 I)
    (fun w hw => congrArg (fun F : Gr ℝ => F I) (hw.form S.C ht hL (m := 0)
      (fun i hi => by simp only [Setting.lift,comp_apply,trunc,Nat.cast_zero,min_eq_left hi]) le_rfl le_rfl)) [] hv

theorem collapse_covPast {b : ℤ → X} (hb : FiniteJumps b) {p : ℤ} (hp : p ≤ 0) (c : X)
    {f : Form X D} (hf : InputForm 1 f) {v : ℤ → ℝ} (hv : OpenTo 0 v) :
    pull (collapse p) (S.covPast f (insL p c (drop 1 b))) v = S.covPast f b v := by
  let π := collapse p
  let b' := insL p c (drop 1 b)
  have hb' : FiniteJumps b' := jumps_insertion hb p c
  let w := tailFix 0 v
  have hw : OpenCuts w := hv
  have hw' : OpenTo 0 w := by
    have he : tailFix 0 w = w := by
      funext i
      by_cases hi : i ≤ 0 <;> simp [w,tailFix,hi]
    change OpenCuts (tailFix 0 w)
    rwa [he]
  have hvw : ∀ i ≤ (0:ℤ), v i = w i := fun i hi => (ite_eq_left hi).symm
  have h₂ := S.covPast_clockPast hf.past b' (v ∘ π) (w ∘ π)
    (fun i hi => hvw _ ((collapse_pre hp).mpr hi))
  have h₁ := S.covPast_clockPast hf.past b v w hvw
  change push π (S.covPast f b' (v ∘ π)) = S.covPast f b v
  rw [h₁,h₂]
  have hcol : pull π (f b') w = f b w := hf.compat _ hp c b w hb hw'
  have hd : pull π (d (f b')) w = d (f b) w := by
    rw [← d_pull (hf.smooth _ hb')]
    ext I
    simp only [d_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    unfold pd
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hw.perturb i] with t ht
    have ht' : OpenTo 0 (update w i t) := by
      refine ⟨?_,?_⟩
      · intro j k hjk
        by_cases hk : k ≤ 0
        · simpa only [tailFix,ite_eq_left hk,ite_eq_left (hjk.le.trans hk)] using ht.strict hjk
        by_cases hj : j ≤ 0
        · simp only [tailFix,ite_eq_right hk,ite_eq_left hj]
          have h := ht.strict.monotone hj
          have hk' : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
          simp only [Int.cast_zero,sub_zero] at *
          linarith
        · simp only [tailFix,ite_eq_right hk,ite_eq_right hj]
          have h : (j:ℝ) < (k:ℝ) := by exact_mod_cast hjk
          linarith
      · obtain ⟨j,hj⟩ := ht.past
        have hj' : j ≤ 0 := by by_contra h; linarith [ht.strict (lt_of_not_ge h)]
        exact ⟨j,by simpa only [tailFix,ite_eq_left hj',ite_eq_left (le_refl (0:ℤ))] using hj⟩
    exact congrArg (fun J : Gr D => J (I.erase i)) (hf.compat _ hp c b _ hb ht')
  have ha : push π (S.C.liftForm D (S.lift (trunc 0 b')) 0 (w ∘ π)) =
      S.C.liftForm D (S.lift (trunc 0 b)) 0 w := by
    simp only [Conn.liftForm,push_mapHom,S.form_trunc_mono hb' (hw.strict.monotone.comp π.mono),
      S.form_trunc_mono hb hw.strict.monotone]
    have H := congrFun ((S.lift_insert_compatible hb p c).form 0) w
    have hp₀ : π 0 = 0 := collapse_of_ge hp
    rw [show collapse p 0 = 0 from hp₀] at H
    exact congrArg (mapHom (algebraMap ℝ D)) H
  simp only [covPast,cov,map_add,map_mul,ha]
  exact congrArg₂ (·+·) hd (congrArg (_ * ·) hcol)

theorem covPast_input (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M)
    {f : Form X D} (hF : S.FormSmooth f) (hf : InputForm 1 f) {A E : ℝ}
    (hBd : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 2 A E (f b)) :
    InputForm 2 (S.covPast f) := by
  obtain ⟨M,hM,hM₀⟩ := hC 1
  let L := (E+(2:ℝ)^1*((2*((2:ℝ)^1*M))*E))
  refine ⟨fun b hb => ((S.covPast_gcd (fun b hb => FormSmooth.gcd S hF hb) hb)).of_le (by simp),
    S.covPast_lab hf.lab,S.covPast_clockPast hf.past,S.covPast_deg hf.past hf.deg,
    fun p hp c b v hb hv => S.collapse_covPast hb hp c hf hv,?_,?_⟩
  · intro I
    exact ⟨L*degreeBase (2*A) I.card^I.card,fun b v hb hv =>
      (S.covPast_jetBound hM₀ hM hb hv (hBd b v hb hv)).2.2.2 [] I (by simp)⟩
  · intro I
    exact ⟨L*degreeBase (2*A) I.card^I.card,fun b v i hb hv =>
      (S.covPast_jetBound hM₀ hM hb hv (hBd b v hb hv)).2.2.2 [i] I (by simp)⟩

theorem T_zero_one_eq_P (f : Form X D) : S.T 0 9 1 f = S.P f := by
  rfl

variable [Countable X]

theorem P_term_input (hS : Good S) (hC : S.C.FinitePatterns) {f : Form X D}
    (hF : S.FormSmooth f) {n : WithTop ℕ∞} (hf : InputForm n f) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hBd : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 1 A E (f b)) :
    InputForm 2 (finitePastForm (oldPart (S.P f))) := by
  rw [← S.T_zero_one_eq_P]
  have hClock := S.T_old_clockPast 0 (a := 1) (f := f) (fun _ _ _ _ _ _ => rfl) hf.past
  have hBd' (b : ℤ → X) (v : ℤ → ℝ) (hb : FiniteJumps b) (hv : MonoTo 0 v) :=
    oldPart_jetBound (S.P_formJetBound hS hC hF hA hE hBd hb hv)
  simp only [← S.T_zero_one_eq_P] at hBd'
  exact S.finiteOldForm_input (FormSmooth.oldPart S (FormSmooth.T S hS hC (FormSmooth.one S) hF 0 9))
    hClock (oldPart_deg _) (fun p hp c b v hb hv => S.T_old_compat hS hC 0 hF (FormSmooth.one S) hb hp c hv hClock
      (fun g w hw => S.collapse_integrand_of_coeff 0 hb g hp c hf w hw (map_one _)))
    (fun p c b hb => jumps_insertion hb p c) (S.old_T_lab 0 1 f) hBd'

def Dterm (f : Form X D) : Form X D := finitePastForm (oldPart (S.D f))

omit [Countable X] in
theorem Dterm_eq (f : Form X D) {b : ℤ → X} (hb : FiniteJumps b) :
    S.Dterm f b = oldPart (S.D f) b := by
  rw [Dterm,S.D_eq_P_covPast,← S.T_zero_one_eq_P,finitePastForm_eq (S.old_T_lab 0 1 (S.covPast f)) hb]

theorem Dterm_input (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M)
    {f : Form X D} (hF : S.FormSmooth f) (hf : InputForm 1 f) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hBd : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 2 A E (f b)) :
    InputForm 2 (S.Dterm f) := by
  obtain ⟨M,hM,hM₀⟩ := hC 1
  have hCov (b : ℤ → X) (v : ℤ → ℝ) (hb : FiniteJumps b) (hv : MonoTo 0 v) :=
    S.covPast_jetBound hM₀ hM hb hv (hBd b v hb hv)
  rw [Dterm,S.D_eq_P_covPast]
  exact S.P_term_input hS hCp (FormSmooth.covPast S hCp hF) (S.covPast_input hC hF hf hBd)
    (by linarith) (by positivity) hCov

theorem Dterm_smooth (hS : Good S) (hCp : S.C.FinitePatterns) {f : Form X D} (hf : S.FormSmooth f) :
    S.FormSmooth (S.Dterm f) :=
  FormSmooth.finitePastForm S (FormSmooth.oldPart S (FormSmooth.d S hS hCp hf))

end Bost.Index.Setting
