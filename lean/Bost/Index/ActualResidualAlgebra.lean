module

public import Bost.Index.RegularValueAlgebra
public import Bost.Index.ActualQSquare

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.LocallyCompact.HaarWords

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

def wideClock (v : ℤ → ℝ) : ℤ → ℝ := fun i => if i ≤ 0 then v i else v 0+10+i

theorem wideClock_open {v : ℤ → ℝ} (hv : OpenTo 0 v) : OpenCuts (wideClock v) := by
  refine ⟨?_,?_⟩
  · intro i j hij
    by_cases hj : j ≤ 0
    · simpa only [wideClock,ite_eq_left hj,ite_eq_left (hij.le.trans hj),tailFix] using hv.strict hij
    by_cases hi : i ≤ 0
    · simp only [wideClock,ite_eq_right hj,ite_eq_left hi]
      have h : v i ≤ v 0 := by
        simpa only [tailFix,ite_eq_left hi,ite_eq_left (le_refl (0:ℤ))] using hv.strict.monotone hi
      have hj' : (0:ℝ) < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
      linarith
    · simp only [wideClock,ite_eq_right hi,ite_eq_right hj]
      gcongr
  · obtain ⟨j,hj⟩ := hv.past
    have hj₀ : j ≤ 0 := by by_contra h; linarith [hv.strict (lt_of_not_ge h)]
    exact ⟨j,by simpa only [wideClock,ite_eq_left hj₀,ite_eq_left (le_refl (0:ℤ)),tailFix] using hj⟩

theorem wideClock_gap (v : ℤ → ℝ) : wideClock v 0+9 ≤ wideClock v 1 := by
  norm_num [wideClock]
  linarith

namespace RegularTransform
variable {S} {τ σ : Type} [Countable τ] [Countable σ]

omit [Countable X] in
theorem term_past_eq (A : S.RegularTransform τ) {f : Form X D} (hF : S.FormSmooth f) (hf : InputForm 2 f)
    (d : ℕ) (hd : BoundedDegree d f) (hJ : ∀ q, ∃ M, 0 ≤ M ∧ UniformJets q M f)
    {b : ℤ → X} (hb : FiniteJumps b) {v w : ℤ → ℝ} (hv : OpenTo 0 v) (hw : OpenTo 0 w)
    {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ (0:ℤ)) (he : ∀ i ≤ (0:ℤ), v i = w i) :
    A.operator f b v I = A.operator f b w I := by
  let F := RegularFamily.single (S := S) f hF hf d hd hJ
  let H := A.mapFamily F
  have hE : EvalEq H.eval (A.operator f) := by
    have h := A.map_eval F
    change EvalEq H.eval (A.operator F.eval) at h
    rw [RegularFamily.single_eval] at h
    exact h
  exact (hE b v I hb hv hI).symm.trans ((congrArg (fun F : Gr D => F I) (H.eval_past b v w he)).trans
    (hE b w I hb hw hI))

omit [Countable X] in
theorem hom_eq_wide (A : S.RegularTransform τ) (B : S.RegularTransform σ)
    (h : ∀ f, S.FormSmooth f → InputForm 2 f →
      (∀ q, ∃ M, 0 ≤ M ∧ UniformJets q M f) →
      ∀ b v I, FiniteJumps b → OpenCuts v → v 0+9 ≤ v 1 → (∀ i ∈ I, i ≤ (0:ℤ)) →
      A.operator f b v I = B.operator f b v I) :
    A.hom = B.hom := by
  refine A.hom_eq B (fun f hF hf hd hJ b v I hb hv hI => ?_)
  obtain ⟨d,hd⟩ := hd
  let w := wideClock v
  have hw : OpenCuts w := wideClock_open hv
  have he : ∀ i ≤ (0:ℤ), v i = w i := fun i hi => (ite_eq_left hi).symm
  rw [A.term_past_eq hF hf d hd hJ hb hv (openCuts_to_openTo hw) hI he,
    B.term_past_eq hF hf d hd hJ hb hv (openCuts_to_openTo hw) hI he]
  exact h f hF hf hJ b w I hb hw (wideClock_gap v) hI

end RegularTransform

variable (hS : Good S) (hCp : S.C.FinitePatterns)
  (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M)
  {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))

theorem actual_endomorphism_relations :
    let P := (S.Ptransform hS hCp).hom
    let Q := (S.Qtransform hS hCp hC hK hP).hom
    let R := (S.Rtransform hS hCp hC hK hP).hom
    P*P = P ∧ Q*P = Q ∧ P*Q = Q ∧ Q*Q = P-R := by
  let P := S.Ptransform hS hCp
  let Q := S.Qtransform hS hCp hC hK hP
  let R := S.Rtransform hS hCp hC hK hP
  have hPP : (P.comp P).hom = P.hom := by
    refine P.comp P |>.hom_eq_wide P (fun f hF hf hJ b v I hb hv _ hI => ?_)
    exact P_P S hS ⟨hf.lab,fun b hb => (hf.smooth b hb).of_le (by simp),hf.bdd⟩ hb (adm_of_openCuts hv) hI
  have hQP : (Q.comp P).hom = Q.hom := by
    refine Q.comp P |>.hom_eq_wide Q (fun f hF hf hJ b v I hb hv _ hI => ?_)
    obtain ⟨M,hM,hB⟩ := hJ 1
    exact S.Q_P_of_jets hS hC hf.lab (fun b v hb hv => UniformJets.formJet S hB hM hF hb hv) hb hv hI
  have hPQ : (P.comp Q).hom = Q.hom := by
    refine P.comp Q |>.hom_eq_wide Q (fun f hF hf hJ b v I hb hv _ hI => ?_)
    obtain ⟨M,hM,hB⟩ := hJ 1
    exact S.P_Q_of_jets hS hC hf.lab (fun b v hb hv => UniformJets.formJet S hB hM hF hb hv) hK hP hb (adm_of_openCuts hv) hI
  have hQQ : (Q.comp Q).hom = (P.sub R).hom := by
    refine Q.comp Q |>.hom_eq_wide (P.sub R) (fun f hF hf hJ b v I hb hv hgap hI => ?_)
    obtain ⟨M,hM,hB⟩ := hJ 2
    change S.Q (S.Q f) b v I = S.P f b v I + -(S.R f b v I)
    rw [← sub_eq_add_neg]
    exact S.Q_square_of_jets hS hCp hC hF hf le_rfl hM
      (fun b v hb hv => UniformJets.formJet S hB hM hF hb hv) hK hP hb hv hgap hI
  exact ⟨(RegularTransform.hom_comp P P).symm.trans hPP,(RegularTransform.hom_comp Q P).symm.trans hQP,
    (RegularTransform.hom_comp P Q).symm.trans hPQ,((RegularTransform.hom_comp Q Q).symm.trans hQQ).trans
      (RegularTransform.hom_sub P R)⟩

theorem actual_residual_endomorphism_algebra :
    let Q := (S.Qtransform hS hCp hC hK hP).hom
    let R := (S.Rtransform hS hCp hC hK hP).hom
    let A := Q*R
    R*A = A*R ∧ A*A = R*R-(R*R)*R := by
  obtain ⟨hPP,hQP,hPQ,hQQ⟩ := S.actual_endomorphism_relations hS hCp hC hK hP
  let P := (S.Ptransform hS hCp).hom
  let Q := (S.Qtransform hS hCp hC hK hP).hom
  let R := (S.Rtransform hS hCp hC hK hP).hom
  change P*P=P at hPP
  change Q*P=Q at hQP
  change P*Q=Q at hPQ
  change Q*Q=P-R at hQQ
  change R*(Q*R) = (Q*R)*R ∧ (Q*R)*(Q*R) = R*R-(R*R)*R
  have hR : R = P-Q*Q := by rw [hQQ]; abel
  have hPR : P*R=R := by
    conv_lhs => rw [hR,mul_sub,hPP,← mul_assoc,hPQ]
    exact hR.symm
  have hComm : R*Q = Q*R := by
    rw [hR,sub_mul,mul_sub,hPQ,hQP,mul_assoc]
  constructor
  · rw [← mul_assoc,hComm]
  · calc
      (Q*R)*(Q*R) = Q*(R*Q)*R := by noncomm_ring
      _ = Q*(Q*R)*R := by rw [hComm]
      _ = (Q*Q)*(R*R) := by noncomm_ring
      _ = (P-R)*(R*R) := by rw [hQQ]
      _ = R*R-(R*R)*R := by rw [sub_mul,← mul_assoc P,hPR,mul_assoc]

include hS hCp hC hK hP in
theorem actual_residual_algebra {ι : Type} [Countable ι] (F : S.RegularFamily ι) {f : Form X D} (hF : EvalEq F.eval f) :
    EvalEq (S.R (S.SR f)) (S.SR (S.R f)) ∧
    EvalEq (S.SR (S.SR f)) (S.R (S.R f) - S.R (S.R (S.R f))) := by
  let Q := S.Qtransform hS hCp hC hK hP
  let R := S.Rtransform hS hCp hC hK hP
  let A := Q.comp R
  obtain ⟨hComm,hSquare⟩ := S.actual_residual_endomorphism_algebra hS hCp hC hK hP
  have hA : A.hom = Q.hom*R.hom := RegularTransform.hom_comp _ _
  have h1 : (R.comp A).hom = (A.comp R).hom := by
    change (R.comp (Q.comp R)).hom = ((Q.comp R).comp R).hom
    simp only [RegularTransform.hom_comp]
    exact hComm
  have h2 : (A.comp A).hom = ((R.comp R).sub ((R.comp R).comp R)).hom := by
    change ((Q.comp R).comp (Q.comp R)).hom = ((R.comp R).sub ((R.comp R).comp R)).hom
    simp only [RegularTransform.hom_comp,RegularTransform.hom_sub]
    exact hSquare
  let x := F.value
  have hx : x.val = evaluate f := evalEq_iff.mp hF
  constructor
  · have h := congrArg (fun T : AddMonoid.End S.values => (T x).val) h1
    change ((R.comp A).hom x).val = ((A.comp R).hom x).val at h
    rw [(R.comp A).hom_apply_eval x F hx hF,(A.comp R).hom_apply_eval x F hx hF] at h
    exact evalEq_iff.mpr h
  · have h := congrArg (fun T : AddMonoid.End S.values => (T x).val) h2
    change ((A.comp A).hom x).val = (((R.comp R).sub ((R.comp R).comp R)).hom x).val at h
    rw [(A.comp A).hom_apply_eval x F hx hF,((R.comp R).sub ((R.comp R).comp R)).hom_apply_eval x F hx hF] at h
    apply evalEq_iff.mpr
    exact h.trans (by
      funext p
      change S.R (S.R f) p.labels p.clock p.marks + -(S.R (S.R (S.R f)) p.labels p.clock p.marks) = _
      simp only [evaluate,Pi.sub_apply,sub_eq_add_neg,Gr.add_apply,Gr.neg_apply])

omit [Countable X] in
theorem stateForm_regular_terms [TopologicalSpace G] {F : State G ℝ} (hF : UniformChartTest F) :
    ∃ R : S.RegularFamily PUnit, R.eval = stateForm (D := D) S.σ F ∧ ∀ i, R.term i = stateForm (D := D) S.σ F := by
  let f := stateForm (D := D) S.σ F
  obtain ⟨d,hd⟩ := hF.degree
  have hFd : BoundedDegree d f := by
    intro b v hb I hI
    rw [stateForm_apply,hd _ _ _ _ hI,zero_smul]
  have hFsm : S.FormSmooth f := S.stateForm_smooth hF.smooth
  have hFin : InputForm 2 f := by
    have hh := hF.toInputForm (D := D) S.σ
    exact ⟨fun b hb => (hh.smooth b hb).of_le (by simp),hh.lab,hh.past,hh.deg,hh.compat,hh.bdd,hh.bdd_pd⟩
  have hJ (q : ℕ) : ∃ M, 0 ≤ M ∧ UniformJets q M f := by
    obtain ⟨M,hM,hB⟩ := hF.stateForm_jets (D := D) S.σ q d
    refine ⟨M,hM,fun b v hb hv I L hL => ?_⟩
    by_cases hI : I.card ≤ d
    · exact hB b v I L hv hI hL
    · rw [degreeJet_zero hFd hb v (by omega) L,norm_zero]
      exact hM
  exact ⟨RegularFamily.single f hFsm hFin d hFd hJ, RegularFamily.single_eval f hFsm hFin d hFd hJ, fun _ => rfl⟩

end Bost.Index.Setting
