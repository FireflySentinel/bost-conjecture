module

public import Bost.Index.SeriesEvaluation

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff Topology

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.LocallyCompact.HaarWords

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

structure RegularFamily (ι : Type*) where
  term : ι → Form X D
  smooth : ∀ i, S.FormSmooth (term i)
  input : ∀ i, InputForm 2 (term i)
  degree : ℕ
  degreeBound : ∀ i, BoundedDegree degree (term i)
  summableJets : ∀ q, ∃ u : ι → ℝ, Summable u ∧ (∀ i, 0 ≤ u i) ∧ ∀ i, UniformJets q (u i) (term i)

omit [CompleteSpace D] [Countable X] in
theorem InputForm.one_order {f : Form X D} (h : InputForm 2 f) : InputForm 1 f :=
  ⟨fun b hb => (h.smooth b hb).of_le (by norm_num),h.lab,h.past,h.deg,h.compat,h.bdd,h.bdd_pd⟩

def Qterm (m : ℕ) (f : Form X D) : Form X D :=
  Nat.rec (S.Dterm f) (fun n _ => S.Wterm n f) m

theorem Qterm_smooth (hS : Good S) (hCp : S.C.FinitePatterns) (m : ℕ) {f : Form X D}
    (hF : S.FormSmooth f) : S.FormSmooth (S.Qterm m f) := by
  cases m with
  | zero => exact S.Dterm_smooth hS hCp hF
  | succ n => exact S.Wterm_smooth hS hCp n hF

theorem Qterm_input (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M) (m : ℕ) {f : Form X D}
    (hF : S.FormSmooth f) (hf : InputForm 2 f) {E : ℝ} (hE : 0 ≤ E) (hBd : UniformJets 2 E f) :
    InputForm 2 (S.Qterm m f) := by
  cases m with
  | zero =>
    exact S.Dterm_input hS hCp hC hF hf.one_order le_rfl hE
      (fun b v hb hv => UniformJets.formJet S hBd hE hF hb hv)
  | succ n =>
    exact S.Wterm_input hS hCp hC n hF hf le_rfl hE
      (fun b v hb hv => (UniformJets.formJet S hBd hE hF hb hv).mono (by norm_num) le_rfl le_rfl)

omit [Countable X] in
theorem Qterm_degree (m d : ℕ) {f : Form X D} (hf : BoundedDegree d f) :
    BoundedDegree (d+1) (S.Qterm m f) := by
  cases m with
  | zero => exact S.degree_Dterm d hf
  | succ n => exact S.degree_Wterm n d hf

theorem Qterm_uniform_majorant (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M)
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1)) (d q : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ m, 0 ≤ u m) ∧
      ∀ {f : Form X D} {E : ℝ}, S.FormSmooth f → 0 ≤ E → UniformJets (q+1) E f → BoundedDegree d f →
          ∀ m, UniformJets q (E*u m) (S.Qterm m f) := by
  obtain ⟨A,hA,hDA⟩ := S.Dterm_uniform_majorant hS hCp hC d q
  obtain ⟨u,hu,hu₀,hWU⟩ := S.Wterm_uniform_majorant hS hCp hC hK hP d q
  refine ⟨Nat.rec A (fun m _ => u m),(series_cons_hasSum A hu.hasSum).summable,?_,?_⟩
  · intro m
    cases m with
    | zero => exact hA
    | succ n => exact hu₀ n
  · intro f E hF hE hf hd m
    cases m with
    | zero => exact hDA hF hE hf hd
    | succ n => exact hWU hF hE (fun b v hb hv I L hL => hf b v hb hv I L (by omega)) hd n

theorem summable_product {ι κ : Type*} {u : ι → ℝ} {v : κ → ℝ} (hu : Summable u) (hv : Summable v)
    (hu₀ : ∀ i, 0 ≤ u i) (hv₀ : ∀ i, 0 ≤ v i) :
    Summable fun p : ι × κ => u p.1*v p.2 := by
  let F : ι × κ → ℝ := fun p => u p.1*v p.2
  have hF : 0 ≤ F := fun p => mul_nonneg (hu₀ p.1) (hv₀ p.2)
  apply (summable_prod_of_nonneg hF).mpr
  refine ⟨fun i => hv.mul_left (u i),?_⟩
  change Summable (fun i => ∑' j, u i*v j)
  simp_rw [tsum_mul_left]
  exact hu.mul_right _

namespace RegularFamily

variable {S} {ι : Type*} [Countable ι]

def eval (F : S.RegularFamily ι) : Form X D := fun b v => ⟨fun I => ∑' i, F.term i b v I⟩

omit [Countable X] [Countable ι] in
theorem eval_hasSum (F : S.RegularFamily ι) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v)
    (I : Finset ℤ) : HasSum (fun i => F.term i b v I) (F.eval b v I) := by
  obtain ⟨u,hu,_,h⟩ := F.summableJets 0
  exact (hu.of_norm_bounded (fun i => h i b v hb hv I [] (by simp))).hasSum

omit [Countable X] [Countable ι] in
theorem eval_past (F : S.RegularFamily ι) (b : ℤ → X) : ClockPast 0 (F.eval b) := by
  intro v w h
  ext I
  exact tsum_congr fun i => congrArg (fun a : Gr D => a I) ((F.input i).past b v w h)

def single (f : Form X D) (hF : S.FormSmooth f) (hf : InputForm 2 f) (d : ℕ) (hd : BoundedDegree d f)
    (hJ : ∀ q, ∃ M, 0 ≤ M ∧ UniformJets q M f) : S.RegularFamily PUnit where
  term := fun _ => f
  smooth := fun _ => hF
  input := fun _ => hf
  degree := d
  degreeBound := fun _ => hd
  summableJets q := by
    obtain ⟨M,hM,h⟩ := hJ q
    exact ⟨fun _ => M,(hasSum_fintype _).summable,fun _ => hM,fun _ => h⟩

omit [Countable X] in
theorem single_eval (f : Form X D) (hF : S.FormSmooth f) (hf : InputForm 2 f) (d : ℕ) (hd : BoundedDegree d f)
    (hJ : ∀ q, ∃ M, 0 ≤ M ∧ UniformJets q M f) : (single (S := S) f hF hf d hd hJ).eval = f := by
  funext b v
  ext I
  simp [eval,single,tsum_fintype]

variable (hS : Good S) (hCp : S.C.FinitePatterns)
  (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M)
  {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1))

def qFamily (F : S.RegularFamily ι) : S.RegularFamily (ℕ × ι) where
  term p := S.Qterm p.1 (F.term p.2)
  smooth p := S.Qterm_smooth hS hCp p.1 (F.smooth p.2)
  input p := by
    obtain ⟨u,_,hu₀,hu⟩ := F.summableJets 2
    exact S.Qterm_input hS hCp hC p.1 (F.smooth p.2) (F.input p.2) (hu₀ p.2) (hu p.2)
  degree := F.degree+1
  degreeBound p := S.Qterm_degree p.1 F.degree (F.degreeBound p.2)
  summableJets q := by
    obtain ⟨u,hu,hu₀,huB⟩ := F.summableJets (q+1)
    obtain ⟨w,hw,hw₀,hwB⟩ := S.Qterm_uniform_majorant hS hCp hC hK hP F.degree q
    refine ⟨fun p => w p.1*u p.2,summable_product hw hu hw₀ hu₀,fun p => mul_nonneg (hw₀ p.1) (hu₀ p.2),
      fun p => ?_⟩
    change UniformJets q (w p.1*u p.2) _
    rw [mul_comm (w p.1)]
    exact hwB (F.smooth p.2) (hu₀ p.2) (huB p.2) (F.degreeBound p.2) p.1

def rFamily (F : S.RegularFamily ι) : S.RegularFamily (ℕ × ι) where
  term p := S.evenTerm p.1 (F.term p.2)
  smooth p := S.evenTerm_smooth hS hCp p.1 (F.smooth p.2)
  input p := by
    obtain ⟨u,_,hu₀,hu⟩ := F.summableJets 1
    exact S.evenTerm_input hS hCp hC p.1 (F.smooth p.2) (F.input p.2) le_rfl (hu₀ p.2)
      (fun b v hb hv => UniformJets.formJet S (hu p.2) (hu₀ p.2) (F.smooth p.2) hb hv)
  degree := F.degree+2
  degreeBound p := S.degree_evenTerm p.1 F.degree (F.degreeBound p.2)
  summableJets q := by
    obtain ⟨u,hu,hu₀,huB⟩ := F.summableJets q
    obtain ⟨w,hw,hw₀,hwB⟩ := S.evenTerm_uniform_majorant hS hCp hC hK hP F.degree q
    refine ⟨fun p => w p.1*u p.2,summable_product hw hu hw₀ hu₀,fun p => mul_nonneg (hw₀ p.1) (hu₀ p.2),
      fun p => ?_⟩
    change UniformJets q (w p.1*u p.2) _
    rw [mul_comm (w p.1)]
    exact hwB (F.smooth p.2) (hu₀ p.2) (huB p.2) (F.degreeBound p.2) p.1

def pFamily (F : S.RegularFamily ι) : S.RegularFamily ι where
  term i := S.Pterm (F.term i)
  smooth i := FormSmooth.finitePastForm S (FormSmooth.oldPart S (FormSmooth.P S hS hCp (F.smooth i)))
  input i := by
    obtain ⟨u,_,hu₀,hu⟩ := F.summableJets 1
    exact S.P_term_input hS hCp (F.smooth i) (F.input i) le_rfl (hu₀ i)
      (fun b v hb hv => UniformJets.formJet S (hu i) (hu₀ i) (F.smooth i) hb hv)
  degree := F.degree
  degreeBound i := S.degree_Pterm F.degree (F.degreeBound i)
  summableJets q := by
    obtain ⟨u,hu,hu₀,huB⟩ := F.summableJets q
    obtain ⟨A,hA,hAB⟩ := S.Pterm_uniform_majorant hS hCp F.degree q
    exact ⟨fun i => u i*A,hu.mul_right _,fun i => mul_nonneg (hu₀ i) hA,
      fun i => hAB (F.smooth i) (hu₀ i) (huB i) (F.degreeBound i)⟩

include hS in
theorem T_eval_hasSum (F : S.RegularFamily ι) (m : ℕ) (a : Form X ℝ)
    (hA : ∀ b, FiniteJumps b → GCD 0 (a b))
    {M : ℝ} (hM : 0 ≤ M) (hC : ConnJointBound S.C 1 M)
    (ha : ∀ I, ∃ M, ∀ b v, FiniteJumps b → MonoTo m v → ‖a b v I‖ ≤ M)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v) (I : Finset ℤ) :
    HasSum (fun i => S.T m 9 a (F.term i) b v I) (S.T m 9 a F.eval b v I) := by
  obtain ⟨u,hu,hu₀,huB⟩ := F.summableJets 0
  have hBd (J : Finset ℤ) : ∃ u : ι → ℝ, Summable u ∧ (∀ i, 0 ≤ u i) ∧
      ∀ i b v, FiniteJumps b → MonoTo 0 v → ‖F.term i b v J‖ ≤ u i :=
    ⟨u,hu,hu₀,fun i b v hb hv => huB i b v hb hv J [] (by simp)⟩
  choose V hV hV₀ hVB using fun J => S.T_comp_input_majorants hC hM hBd hb hv m a (fun J => by obtain ⟨M,hM⟩ := ha J; exact ⟨M,fun b g v hb hv _ => hM _ _ (jumps_ext S hb g) hv⟩) J
  exact T_hasSum_input S hS m (by norm_num) a hA F.term F.eval
    (fun i b hb => ((F.input i).smooth b hb).of_le (by norm_num)) hb v V hV hV₀
    (fun i g w J hw ht => hVB J i g w hw ht) (fun g w J hw ht =>
      F.eval_hasSum (jumps_col S hb g) (by simpa using (Chain.monoTo hw hv).comp_shift m) J) I

include hS in
theorem D_eval_hasSum (F : S.RegularFamily ι) {M : ℝ} (hM : 0 ≤ M) (hC : ConnJointBound S.C 0 M)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (I : Finset ℤ) :
    HasSum (fun i => S.D (F.term i) b v I) (S.D F.eval b v I) := by
  obtain ⟨u,hu,hu₀,huB⟩ := F.summableJets 1
  exact S.D_series_hasSum hS hC hM F.term F.eval (fun i => (F.input i).smooth)
    (fun I => ⟨u,hu,fun i L w J hL hw hJ => huB i L w hL hw I J hJ⟩)
    (fun b v hb hv I => F.eval_hasSum hb hv I) hb hv I

omit [Countable X] in
theorem D_clockPast {f : Form X D} (hf : ∀ b, ClockPast 0 (f b)) (b : ℤ → X) :
    ClockPast 0 (S.D f b) := by
  intro v w he
  ext I
  rw [S.D_eq_P_covPast,P_apply,P_apply]
  apply VectorMeasure.integral_congr_ae
  exact ae_of_all _ fun g => congrArg (fun F : Gr D => F I)
    (S.covPast_clockPast hf (S.col b g) v w he)

include hS in
theorem D_eval_hasSum_openTo (F : S.RegularFamily ι) {M : ℝ} (hM : 0 ≤ M) (hC : ConnJointBound S.C 0 M)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenTo 0 v) (I : Finset ℤ) :
    HasSum (fun i => S.D (F.term i) b v I) (S.D F.eval b v I) := by
  let w := tailFix 0 v
  have he : ∀ j ≤ (0:ℤ), v j = w j := fun j hj => (ite_eq_left hj).symm
  have h1 : (fun i => S.D (F.term i) b v I) = fun i => S.D (F.term i) b w I := funext fun i =>
    congrArg (fun F : Gr D => F I) (D_clockPast (S := S) (F.input i).past b v w he)
  rw [h1, D_clockPast (S := S) F.eval_past b v w he]
  exact F.D_eval_hasSum hS hM hC hb hv I

theorem pFamily_eval (F : S.RegularFamily ι) : EvalEq (F.pFamily hS hCp).eval (S.P F.eval) := by
  intro b v I hb hv hI
  obtain ⟨u,hu,_,huB⟩ := F.summableJets 0
  have hm := (collapse_monoTo (p := 0) le_rfl (m := 0) hv).1
  have H := P_hasSum_input S hS F.term F.eval hb v I u hu
    (fun i g => huB i _ v (jumps_col S hb g) hm I [] (by simp))
    (fun g => F.eval_hasSum (jumps_col S hb g) hm I)
  have he : (fun i => (F.pFamily hS hCp).term i b v I) = fun i => S.P (F.term i) b v I := funext fun i => by
    change S.Pterm (F.term i) b v I = _
    rw [S.Pterm_eq _ hb,oldPart_eq _ _ _ _ hI]
  exact (HasSum.unique ((F.pFamily hS hCp).eval_hasSum hb hm I) (he.symm ▸ H))

theorem rFamily_eval (F : S.RegularFamily ι) : EvalEq (F.rFamily hS hCp hC hK hP).eval (S.R F.eval) := by
  intro b v I hb hv hI
  obtain ⟨M,hM,hM₀⟩ := hC 1
  have hm := (collapse_monoTo (p := 0) le_rfl (m := 0) hv).1
  let A := F.rFamily hS hCp hC hK hP
  have hfib (m : ℕ) : HasSum (fun i => A.term (m,i) b v I) (S.T m 9 (S.Rpart m) F.eval b v I) := by
    have H := F.T_eval_hasSum hS m (S.Rpart m) (fun b hb => (S.Rpart_gcd m b hb).of_le (by simp)) hM hM₀
      (S.Rpart_bdd hM₀ hM m) hb hm I
    have he : (fun i => A.term (m,i) b v I) = fun i => S.T m 9 (S.Rpart m) (F.term i) b v I := funext fun i => by
      change S.evenTerm m (F.term i) b v I = _
      rw [S.evenTerm_eq _ _ hb,oldPart_eq _ _ _ _ hI]
      rfl
    rw [he]
    exact H
  have H := (A.eval_hasSum hb hm I).prod_fiberwise hfib
  rw [S.R_eq_series]
  exact H.tsum_eq.symm

theorem qFamily_eval (F : S.RegularFamily ι) : EvalEq (F.qFamily hS hCp hC hK hP).eval (S.Q F.eval) := by
  intro b v I hb hv hI
  obtain ⟨M,hM,hM₀⟩ := hC 1
  obtain ⟨N,hN,hN₀⟩ := hC 0
  have hm := (collapse_monoTo (p := 0) le_rfl (m := 0) hv).1
  let A := F.qFamily hS hCp hC hK hP
  let H : ℕ → D := Nat.rec (S.D F.eval b v I) (fun m _ => S.T m 9 (Wpart S m) F.eval b v I)
  have hfib (m : ℕ) : HasSum (fun i => A.term (m,i) b v I) (H m) := by
    cases m with
    | zero =>
      have he : (fun i => A.term (0,i) b v I) = fun i => S.D (F.term i) b v I := funext fun i => by
        change S.Dterm (F.term i) b v I = _
        rw [S.Dterm_eq _ hb,oldPart_eq _ _ _ _ hI]
      rw [he]
      exact F.D_eval_hasSum_openTo hS hN hN₀ hb hv I
    | succ m =>
      have he : (fun i => A.term (m+1,i) b v I) = fun i => S.T m 9 (Wpart S m) (F.term i) b v I := funext fun i => by
        change S.Wterm m (F.term i) b v I = _
        rw [S.Wterm_eq _ _ hb,oldPart_eq _ _ _ _ hI]
      rw [he]
      exact F.T_eval_hasSum hS m (Wpart S m) (fun b hb => (S.Wpart_gcd m hb).of_le (by simp)) hM hM₀
        (S.Wpart_bdd hM₀ hM m) hb hm I
  have Hsum := (A.eval_hasSum hb hm I).prod_fiberwise hfib
  have Hw : HasSum (fun m => S.T m 9 (Wpart S m) F.eval b v I)
      (A.eval b v I - S.D F.eval b v I) := by
    have h := (hasSum_nat_add_iff' 1).mpr Hsum
    rw [Finset.sum_range_one] at h
    exact h
  change A.eval b v I = S.D F.eval b v I + ∑' m, S.T m 9 (Wpart S m) F.eval b v I
  rw [Hw.tsum_eq]
  abel

end RegularFamily
end Bost.Index.Setting
