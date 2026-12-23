module

public import Bost.Index.GroupedForms
public import Bost.Index.ActualResidualAlgebra
public import Bost.Index.WindowLocal

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.HaarWords

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

omit [Countable X] in
theorem evenTerm_evalEq (m : ℕ) (f : Form X D) :
    EvalEq (S.evenTerm m f) (S.T m 9 (S.Rpart m) f) := by
  intro b v I hb hv hI
  rw [S.evenTerm_eq m f hb,oldPart_eq _ _ _ _ hI]
  rfl

omit [Countable X] in
theorem Wterm_evalEq (m : ℕ) (f : Form X D) :
    EvalEq (S.Wterm m f) (S.T m 9 (Wpart S m) f) := by
  intro b v I hb hv hI
  rw [S.Wterm_eq m f hb,oldPart_eq _ _ _ _ hI]

omit [Countable X] in
theorem Dterm_evalEq (f : Form X D) : EvalEq (S.Dterm f) (S.D f) := by
  intro b v I hb hv hI
  rw [S.Dterm_eq f hb,oldPart_eq _ _ _ _ hI]

omit [Countable X] in
theorem groupedOddTerm_evalEq_expand (m : ℕ) (f : Form X D) :
    EvalEq (S.groupedOddTerm m f)
      (S.D (S.T m 9 (S.Rpart m) f) +
        ∑ i ∈ Finset.Ioo 0 m, S.T i 9 (Wpart S i) (S.T (m-i) 9 (S.Rpart (m-i)) f)) := by
  intro b v I hb hv hI
  rw [S.groupedOddTerm_expand,Pi.add_apply,Pi.add_apply,Gr.add_apply]
  have hD := (S.Dterm_evalEq (S.evenTerm m f)).trans ((S.evenTerm_evalEq m f).derivative S)
  rw [hD b v I hb hv hI]
  congr 1
  simp only [Finset.sum_apply,Gr.sum_apply]
  have h (i : ℕ) : S.Wterm i (S.evenTerm (m-i) f) b v I =
      S.T i 9 (Wpart S i) (S.T (m-i) 9 (S.Rpart (m-i)) f) b v I :=
    ((S.Wterm_evalEq i _).trans ((S.evenTerm_evalEq (m-i) f).term S i (Wpart S i))) b v I hb hv hI
  simp_rw [h]
  symm
  refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp hi; omega)) fun i hi hn => ?_
  have h₀ : i = 0 ∨ i = m := by
    by_contra! H
    exact hn (Finset.mem_Ioo.mpr ⟨by omega,by have := Finset.mem_range.mp hi; omega⟩)
  rcases h₀ with rfl | rfl
  · have he : Wpart S 0 = 0 := by funext L w; simp [Wpart,Bost.Index.cut,S.coeffW_zero]
    rw [he,S.T_zero_coeff]
    rfl
  · have he : S.Rpart 0 = 0 := by rw [Rpart,S.coeffC_zero,neg_zero]
    rw [Nat.sub_self,he,S.T_zero_coeff]
    rw [S.T_eq_zero i 9 _ _ (fun _ _ _ _ _ => by simp [Setting.integrand,pull])]
    rfl

variable (hS : Good S) (hCp : S.C.FinitePatterns)
  (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M)
  {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))

section
variable {S}

def RegularFamily.sFamily {ι : Type*} [Countable ι] (F : S.RegularFamily ι) : S.RegularFamily (ℕ × ι) :=
  ((F.rFamily hS hCp hC hK hP).qFamily hS hCp hC hK hP).groupOdd

theorem RegularFamily.sFamily_eval {ι : Type*} [Countable ι] (F : S.RegularFamily ι) :
    EvalEq (F.sFamily hS hCp hC hK hP).eval (S.SR F.eval) := by
  let R := F.rFamily hS hCp hC hK hP
  let Q := R.qFamily hS hCp hC hK hP
  have he : EvalEq Q.groupOdd.eval Q.eval := fun b v I hb hv _ =>
    Q.groupOdd_eval hb ((collapse_monoTo (p := 0) le_rfl (m := 0) hv).1) I
  exact he.trans ((R.qFamily_eval hS hCp hC hK hP).trans ((F.rFamily_eval hS hCp hC hK hP).Q S))

end

include hS hCp hC hK hP in
theorem groupedOddTerm_read_strict {ι : Type*} [Countable ι] (F : S.RegularFamily ι) (i : ι)
    (hLocal : S.TerminalClockLocal (F.term i))
    (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) {I : Finset ℤ}
    (hI : ∀ j ∈ I, j < (0:ℤ)) :
    S.groupedOddTerm m (F.term i) b v I =
      S.T m 9 (residualCoeffForm S .odd m) (F.term i) b v I := by
  let f := F.term i
  let w := wideClock v
  have hw : OpenCuts w := wideClock_open (openCuts_to_openTo hv)
  have he : ∀ j ≤ (0:ℤ), v j = w j := fun j hj => (ite_eq_left hj).symm
  have hPast := ((F.sFamily hS hCp hC hK hP).input (m,i)).past
  have h1 : S.groupedOddTerm m f b v I = S.groupedOddTerm m f b w I :=
    congrArg (fun a : Gr D => a I) (hPast b v w he)
  have h2 : S.T m 9 (residualCoeffForm S .odd m) f b v I = S.T m 9 (residualCoeffForm S .odd m) f b w I := by
    have h := S.residual_term_past .odd m (F.input i).past hb he
    have h₀ := congrArg (fun a : Gr D => a I) h
    rw [oldPart_eq _ _ _ _ (fun j hj => (hI j hj).le),oldPart_eq _ _ _ _ (fun j hj => (hI j hj).le)] at h₀
    exact h₀
  rw [h1,h2]
  obtain ⟨u,hu,hu₀,hB⟩ := F.summableJets 1
  have hInp : Inp f := ⟨(F.input i).lab,fun b hb => ((F.input i).smooth b hb).of_le (by simp),(F.input i).bdd⟩
  have H := S.T_odd_compose_of_jets hS hCp hC (F.smooth i) hInp hLocal le_rfl (hu₀ i)
    (fun b v hb hv => UniformJets.formJet S (hB i) (hu₀ i) (F.smooth i) hb hv) hK hP m hb hw (wideClock_gap v) hI
  have hh := S.groupedOddTerm_evalEq_expand m f b w I hb (openCuts_to_openTo hw) (fun j hj => (hI j hj).le)
  simp only [Pi.add_apply,Gr.add_apply,Finset.sum_apply,Gr.sum_apply] at hh
  exact hh.trans H.symm

end Bost.Index.Setting
