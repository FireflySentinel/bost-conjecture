module

public import Bost.Index.GroupedOddRead
public import Bost.Index.DerivativeHorizontal
public import Bost.Index.HorizontalLocalCompletion
public import Bost.Index.WindowErase

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.HaarWords

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

structure LocalForm (f : Form X D) : Prop where
  window : WindowLocal f
  translate : TranslatedOnOpenCuts f
  recent : RecentOnOpenCuts f
  horizontal : HorizontalOnOpenCuts f

variable (hS : Good S) (hCp : S.C.FinitePatterns)

include hS hCp in
theorem T_integrable {a : Form X ℝ} {f : Form X D} (ha : S.FormSmooth a) (hf : S.FormSmooth f)
    (m : ℕ) (B : ℝ) {b : ℤ → X} (hb : FiniteJumps b) (v : ℤ → ℝ) (I : Finset ℤ) :
    (S.W.P (m+1)).Integrable (fun g => simplex (v 0+B) m (S.integrand m a f b g) v I) := by
  have hSm := S.simplex_integrand_smooth hCp ha hf m B hb I
  obtain ⟨M,hM⟩ := hSm.bound v
  have hMeas := Bost.Index.stronglyMeasurable_lab S hS hb m
    (fun y => simplex (v 0+B) m (igr S m a f y) v I)
  simp only [← integrand_eq S] at hMeas
  exact Integrable.of_bound hMeas.aestronglyMeasurable M (ae_of_all _ hM)

include hS hCp in
theorem D_integrable {f : Form X D} (hf : S.FormSmooth f) {b : ℤ → X} (hb : FiniteJumps b)
    (v : ℤ → ℝ) (I : Finset ℤ) : (S.W.P 1).Integrable
      (fun g => S.integrand 0 1 (S.covPast f) b g v I) := by
  simpa only [simplex,simplexRaw,Gr.mk_apply,zero_mul,pow_zero,one_smul] using
    S.T_integrable hS hCp (FormSmooth.one S) (FormSmooth.covPast S hCp hf) 0 0 hb v I

include hS hCp in
theorem evenTerm_local (m : ℕ) {f : Form X D} (hf : LocalForm f) (hF : S.FormSmooth f)
    (hInp : InputForm 2 f) : LocalForm (S.evenTerm m f) := by
  have hInt := fun (b : ℤ → X) (hb : FiniteJumps b) (v : ℤ → ℝ) (_ : OpenCuts v) (I : Finset ℤ) =>
    S.T_integrable hS hCp (S.residualCoeffForm_smooth hCp .even m) hF m 9 hb v I
  have hHor := S.residual_even_horizontal m hf.horizontal hf.recent hInp.deg hInp.past
    (fun b hb => (hInp.smooth b hb).of_le (by simp)) hInt
  have hRec := S.residual_term_recent .even m hf.recent hInp.past
  have hLoc := S.residual_term_windowLocal .even m hf.window hInp.past
  have hTr := S.residual_term_translate .even m hf.translate hInp.past
  refine ⟨?_,?_,?_,?_⟩
  · intro b b' v v' j hb hb' hv hv' hj h0 h0' hl ht
    rw [S.evenTerm_eq m f hb,S.evenTerm_eq m f hb']
    exact hLoc b b' v v' j hb hb' hv hv' hj h0 h0' hl ht
  · intro b v hb hv t
    rw [S.evenTerm_eq m f hb]
    exact hTr b v hb hv t
  · intro b v I hb hv i hi hOld
    rw [S.evenTerm_eq m f hb]
    exact hRec b v I hb hv i hi hOld
  · intro b v hb hv
    rw [S.evenTerm_eq m f hb]
    exact hHor b v hb hv

omit [Countable X] in
theorem evenTerm_erases (m : ℕ) {f : Form X D} (hf : LocalForm f) (hInp : InputForm 2 f) :
    ErasesWindowClock (S.evenTerm m f) := by
  intro b v hb hv k hk h I hI
  rw [S.evenTerm_eq m f hb,S.evenTerm_eq m f (finiteJumps_eraseClock (k:=k) hb)]
  exact S.residual_term_erasesWindowClock .even m hf.window hf.recent hInp.deg hInp.past b v hb hv k hk h I hI

include hS hCp in
theorem Dterm_horizontal {f : Form X D} (hf : LocalForm f) (hF : S.FormSmooth f)
    (hInp : InputForm 2 f) : HorizontalOnOpenCuts (S.Dterm f) := by
  have h := S.D_horizontal f hf.horizontal hf.recent hf.window hf.translate hInp.deg
    (fun b hb => (hInp.smooth b hb).of_le (by simp))
    (fun b hb v _ I => S.D_integrable hS hCp hF hb v I)
  intro b v hb hv
  rw [S.Dterm_eq f hb]
  exact h b v hb hv

include hS hCp in
theorem Wterm_horizontal (m : ℕ) {f : Form X D} (hf : LocalForm f) (hF : S.FormSmooth f)
    (hInp : InputForm 2 f) : HorizontalOnOpenCuts (S.Wterm m f) := by
  have h := S.Wpart_horizontal m hf.horizontal hf.recent hInp.deg hInp.past
    (fun b hb => (hInp.smooth b hb).of_le (by simp))
    (fun b hb v _ I => S.T_integrable hS hCp (S.Wpart_smooth hCp m) hF m 9 hb v I)
  intro b v hb hv
  rw [S.Wterm_eq m f hb]
  exact h b v hb hv

variable (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M)
  {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))

include hS hCp hC hK hP in
theorem groupedOddTerm_local {ι : Type*} [Countable ι] (F : S.RegularFamily ι) (i : ι)
    (hf : LocalForm (F.term i)) (m : ℕ) : LocalForm (S.groupedOddTerm m (F.term i)) := by
  let R := F.rFamily hS hCp hC hK hP
  let f := F.term i
  have hEven (n : ℕ) : LocalForm (R.term (n,i)) := S.evenTerm_local hS hCp n hf (F.smooth i) (F.input i)
  have hH : HorizontalOnOpenCuts (S.groupedOddTerm m f) := by
    rw [S.groupedOddTerm_expand]
    apply horizontal_add
    · exact S.Dterm_horizontal hS hCp (hEven m) (R.smooth (m,i)) (R.input (m,i))
    · exact horizontal_sum _ (fun n _ => S.Wterm_horizontal hS hCp n (hEven (m-n)) (R.smooth (m-n,i)) (R.input (m-n,i)))
  have hDeg := ((F.sFamily hS hCp hC hK hP).input (m,i)).deg
  have hEq : ∀ b v I, FiniteJumps b → OpenCuts v → (∀ j ∈ I, j < 0) →
      S.groupedOddTerm m f b v I = oldPart (S.T m 9 (residualCoeffForm S .odd m) f) b v I := by
    intro b v I hb hv hI
    rw [oldPart_eq _ _ _ _ (fun j hj => (hI j hj).le)]
    exact S.groupedOddTerm_read_strict hS hCp hC hK hP F i (S.terminalClockLocal_of_windowLocal hf.window) m hb hv hI
  exact ⟨WindowLocal.of_negativeEq hH (S.residual_term_windowLocal .odd m hf.window (F.input i).past) hDeg hEq,
    TranslatedOnOpenCuts.of_negativeEq hH (S.residual_term_translate .odd m hf.translate (F.input i).past) hDeg hEq,
    RecentOnOpenCuts.of_negativeEq hH (S.residual_term_recent .odd m hf.recent (F.input i).past) hDeg hEq,hH⟩

include hS hCp hC hK hP in
theorem groupedOddTerm_erases {ι : Type*} [Countable ι] (F : S.RegularFamily ι) (i : ι)
    (hf : LocalForm (F.term i)) (m : ℕ) : ErasesWindowClock (S.groupedOddTerm m (F.term i)) := by
  intro b v hb hv k hk h I hI
  have h := S.residual_term_erasesWindowClock .odd m hf.window hf.recent (F.input i).deg (F.input i).past b v hb hv k hk h I hI
  have he := S.groupedOddTerm_read_strict hS hCp hC hK hP F i (S.terminalClockLocal_of_windowLocal hf.window) m hb hv hI
  rw [he,← oldPart_eq _ _ _ _ (fun j hj => (hI j hj).le),h]
  split
  · rfl
  · have hI' : ∀ j ∈ I.image (collapse k), j < 0 := by
      intro j hj
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
      rw [collapse_apply]
      split <;> linarith [hI l hl]
    rw [oldPart_eq _ _ _ _ (fun j hj => (hI' j hj).le)]
    exact (S.groupedOddTerm_read_strict hS hCp hC hK hP F i (S.terminalClockLocal_of_windowLocal hf.window) m
      (finiteJumps_eraseClock (k:=k) hb) (eraseClock_openCuts hk hv) hI').symm

omit [Countable X] in
theorem stateForm_local [TopologicalSpace G] {F : State G ℝ} (hF : UniformChartTest F) :
    LocalForm (stateForm (D := D) S.σ F) := by
  refine ⟨S.stateForm_windowLocal hF,fun b v _ _ t => (hF.stateForm_basic S.σ b).time v t,
    fun b v I _ _ i hi hOld => hF.stateForm_recent S.σ b v I i hi hOld,?_⟩
  intro b v hb hv
  exact (hF.stateForm_basic S.σ b).horizontal.mono (fun U hU => hU v)

end Bost.Index.Setting
