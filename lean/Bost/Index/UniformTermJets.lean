module

public import Bost.Index.FiniteDegree

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.HaarWords

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D) [Countable X]

def UniformJets (q : ℕ) (E : ℝ) (f : Form X D) : Prop :=
  ∀ b v, FiniteJumps b → MonoTo 0 v → ∀ (I : Finset ℤ) (L : List ℤ), L.length ≤ q →
    ‖clockJet L (fun w => f b w I) v‖ ≤ E

def BoundedDegree (d : ℕ) (f : Form X D) : Prop := ∀ b v, FiniteJumps b → MaxDegree d (f b v)

omit [Countable X] in
theorem UniformJets.formJet {q : ℕ} {E : ℝ} {f : Form X D} (h : UniformJets q E f) (hE : 0 ≤ E)
    (hF : S.FormSmooth f) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v) :
    VectorFormJetBounds v q 1 E (f b) :=
  ⟨FormSmooth.gcd S hF hb,le_rfl,hE,fun L I hL =>
    (h b v hb hv I L hL).trans (le_mul_of_one_le_right hE (one_le_pow₀ (degreeBase_one le_rfl _)))⟩

omit [Countable X] in
theorem degree_evenTerm (m d : ℕ) {f : Form X D} (hf : BoundedDegree d f) :
    BoundedDegree (d+2) (S.evenTerm m f) := by
  intro b v hb
  rw [S.evenTerm_eq m f hb]
  exact S.T_old_degree m d 2 (fun b v _ => S.Rpart_degree m b v) hf hb v

omit [Countable X] in
theorem degree_Wterm (m d : ℕ) {f : Form X D} (hf : BoundedDegree d f) :
    BoundedDegree (d+1) (S.Wterm m f) := by
  intro b v hb
  rw [S.Wterm_eq m f hb]
  exact S.T_old_degree m d 1 (fun b v _ => S.Wpart_degree m b v) hf hb v

omit [Countable X] in
theorem degree_covPast (d : ℕ) {f : Form X D} (hf : BoundedDegree d f) :
    BoundedDegree (d+1) (S.covPast f) := by
  intro b v hb
  have hω : MaxDegree 1 (S.C.form (S.lift (trunc 0 b)) 0 v) := (Degree.oneForm _).gt
  exact (MaxDegree.d (fun v => hf b v hb) v).add (((hω.mapHom (algebraMap ℝ D)).mul (hf b v hb)).mono (by omega))

omit [Countable X] in
theorem degree_Dterm (d : ℕ) {f : Form X D} (hf : BoundedDegree d f) :
    BoundedDegree (d+1) (S.Dterm f) := by
  intro b v hb
  rw [S.Dterm_eq f hb,S.D_eq_P_covPast,← S.T_zero_one_eq_P]
  have H := S.T_old_degree 0 (d+1) 0 (a := 1) (fun b v _ => MaxDegree.one) (S.degree_covPast d hf) hb v
  simpa only [add_zero] using H

omit [CompleteSpace D] [Countable X] in
theorem degreeJet_zero {d : ℕ} {f : Form X D} (hf : BoundedDegree d f)
    {b : ℤ → X} (hb : FiniteJumps b) (v : ℤ → ℝ) {I : Finset ℤ} (hI : d < I.card) (L : List ℤ) :
    clockJet L (fun w => f b w I) v = 0 := by
  rw [show (fun w => f b w I) = fun _ => (0:D) from funext fun w => hf b w hb I hI,clockJet_const_zero]

theorem T_linear_jet_bound (hS : Good S) (hCp : S.C.FinitePatterns)
    {q r : ℕ} {M B V : ℝ} (hC : ConnJointBound S.C q M) (hM : 0 ≤ M)
    (a : ℕ → Form X ℝ) (hAs : ∀ m, S.FormSmooth (a m)) (hB : 1 ≤ B) (hV : 0 ≤ V)
    (ha : ∀ (m : ℕ) b (g : Fin (m+1) → Gh) v, FiniteJumps b → MonoTo m v → v m-v 0 ≤ 9 →
      FormJetBounds v q B (V*8^m*(m+1:ℝ)^r) (a m (S.ext b g)))
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1)) (d : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ m, 0 ≤ u m) ∧
      ∀ {f : Form X D} {E : ℝ}, S.FormSmooth f → 0 ≤ E → UniformJets q E f →
        ∀ m b v (I : Finset ℤ) (L : List ℤ), FiniteJumps b → MonoTo 0 v → I.card ≤ d → L.length ≤ q →
        ‖clockJet L (fun w => S.T m 9 (a m) f b w I) v‖ ≤ E*u m := by
  obtain ⟨Z,hZ,hz⟩ := S.transport_clockJet_bound hC hM
  let C := 2*max B 1
  have hC₀ : 1 ≤ C := by unfold C; linarith [le_max_left B (1:ℝ)]
  let A := ((2:ℝ)^q)^2*Z*V*K
  have hA : 0 ≤ A := by unfold A; positivity
  let u m := A * timeJetMajorant C 9 (8*K) d (q+r) m
  refine ⟨u,(summable_timeJetMajorant hC₀ (by norm_num) (by positivity) d (q+r)).mul_left A,
    fun m => mul_nonneg hA (timeJetMajorant_nonneg (zero_le_one.trans hC₀) (by norm_num) (by positivity) _ _ _),
    fun {f E} hF hE hf m b v I L hb hv hI hL => ?_⟩
  rw [FormSmooth.clockJet_T S hS hCp (hAs m) hF m 9 hb v I L]
  let N := ((2:ℝ)^q)^2*(Z*(V*8^m*(m+1:ℝ)^r)*E)
  have hN : 0 ≤ N := by unfold N; positivity
  let c := ((2:ℝ)^q)^2*Z*V*E * timeJetMajorant C 9 8 I.card (q+r) m
  have hc : 0 ≤ c := mul_nonneg (by positivity) (timeJetMajorant_nonneg (zero_le_one.trans hC₀) (by norm_num) (by norm_num) _ _ _)
  have hvint := S.W.vint_norm_le hc I
    (F := fun g : Fin (m+1) → Gh => ⟨fun I => clockJet L (fun w => simplex (w 0+9) m (S.integrand m (a m) f b g) w I) v⟩) (fun g => by
      have hG : GCD ∞ (S.integrand m (a m) f b g) :=
        ((FormSmooth.gcd S (hAs m) (jumps_ext S hb g)).smul
          (S.C.cd_z (tame_lift S (jumps_ext S hb g)) 0 m)).mapHom _ (continuous_algebraMap ℝ D)
          |>.mul ((FormSmooth.gcd S hF (jumps_col S hb g)).pull _)
      have H := simplex_jetBound_fixed m (by norm_num : (0:ℝ) ≤ 9) I L hL hG hC₀ hN (fun w hw ht => by
        have hm := Chain.monoTo hw hv
        exact S.integrand_formJetBound m hb g w (ha m b g w hb hm (by rw [Chain.zero_eq hw]; linarith))
          (UniformJets.formJet S hf hE hF (jumps_col S hb g) (by simpa using hm.comp_shift m)) hZ
          (fun L hL => hz m b g w L hb hm (by rw [Chain.zero_eq hw]; linarith) hL))
      exact H.trans_eq (by unfold N c timeJetMajorant; rw [pow_add]; ring))
  have h₁ := hvint.trans (mul_le_mul_of_nonneg_left (hP m) hc)
  have he : c*K^(m+1) = E*(A*timeJetMajorant C 9 (8*K) I.card (q+r) m) := by
    unfold c A timeJetMajorant
    rw [mul_pow,pow_succ K]
    ring
  refine (h₁.trans_eq he).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA) hE)
  unfold timeJetMajorant
  gcongr
  exact degreeBase_pow_mono hC₀ (Nat.add_le_add_right hI m)

theorem Wterm_uniform_majorant (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M)
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1)) (d q : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ m, 0 ≤ u m) ∧
      ∀ {f : Form X D} {E : ℝ}, S.FormSmooth f → 0 ≤ E → UniformJets q E f → BoundedDegree d f →
          ∀ m, UniformJets q (E*u m) (S.Wterm m f) := by
  obtain ⟨M,hM,hM₀⟩ := hC (q+1)
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound q
  obtain ⟨u,hu,hu₀,hBd⟩ := S.T_linear_jet_bound hS hCp (q := q) (ConnJointBound.lower_order S hM₀ (by omega)) hM
    (r := q) (Wpart S) (S.Wpart_smooth hCp) (kernelJetScale_one q M) (by positivity : 0 ≤ 2*(2:ℝ)^q*U)
    (fun m b g v hb hv _ => by
      have H := S.Wpart_formJetBound hM₀ hM hU hcut m (jumps_ext S hb g) hv
      refine H.mono le_rfl le_rfl (le_of_eq ?_); unfold kernelJetCost; ring)
    hK hP (d+1)
  refine ⟨u,hu,hu₀,fun {f E} hF hE hf hd m b v hb hv I L hL => ?_⟩
  by_cases hI : I.card ≤ d+1
  · rw [S.Wterm_eq m f hb]
    by_cases hi : ∀ i ∈ I, i ≤ (0:ℤ)
    · rw [show (fun w => oldPart (S.T m 9 (Wpart S m) f) b w I) = fun w => S.T m 9 (Wpart S m) f b w I from
        funext fun w => oldPart_eq _ _ _ _ hi]
      exact hBd hF hE hf m b v I L hb hv hI hL
    · rw [show (fun w => oldPart (S.T m 9 (Wpart S m) f) b w I) = fun _ => (0:D) from funext fun _ => ite_eq_right hi,
        clockJet_const_zero]
      change ‖(0:D)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hE (hu₀ m)
  · rw [degreeJet_zero (S.degree_Wterm m d hd) hb v (by omega) L,norm_zero]
    exact mul_nonneg hE (hu₀ m)

theorem evenTerm_uniform_majorant (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M)
    {K : ℝ} (hK : 1 ≤ K) (hP : ∀ m : ℕ, (S.W.P (m+1)).variation.real univ ≤ K^(m+1)) (d q : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ m, 0 ≤ u m) ∧
      ∀ {f : Form X D} {E : ℝ}, S.FormSmooth f → 0 ≤ E → UniformJets q E f → BoundedDegree d f →
          ∀ m, UniformJets q (E*u m) (S.evenTerm m f) := by
  obtain ⟨M,hM,hM₀⟩ := hC (q+1)
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound q
  obtain ⟨u,hu,hu₀,hBd⟩ := S.T_linear_jet_bound hS hCp (q := q) (ConnJointBound.lower_order S hM₀ (by omega)) hM
    S.Rpart (S.Rpart_smooth hCp) (by linarith [kernelJetScale_one q M])
    (by unfold residualRBase; positivity : 0 ≤ residualRBase q U)
    (r := 2*q+1) (fun m b g v hb hv _ => S.Rpart_formJetBound hM₀ hM hU hcut m (jumps_ext S hb g) hv) hK hP (d+2)
  refine ⟨u,hu,hu₀,fun {f E} hF hE hf hd m b v hb hv I L hL => ?_⟩
  by_cases hI : I.card ≤ d+2
  · rw [S.evenTerm_eq m f hb]
    change ‖clockJet L (fun w => oldPart (S.T m 9 (S.Rpart m) f) b w I) v‖ ≤ E*u m
    by_cases hi : ∀ i ∈ I, i ≤ (0:ℤ)
    · rw [show (fun w => oldPart (S.T m 9 (S.Rpart m) f) b w I) = fun w => S.T m 9 (S.Rpart m) f b w I from
        funext fun w => oldPart_eq _ _ _ _ hi]
      exact hBd hF hE hf m b v I L hb hv hI hL
    · rw [show (fun w => oldPart (S.T m 9 (S.Rpart m) f) b w I) = fun _ => (0:D) from funext fun _ => ite_eq_right hi,
        clockJet_const_zero]
      change ‖(0:D)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hE (hu₀ m)
  · rw [degreeJet_zero (S.degree_evenTerm m d hd) hb v (by omega) L,norm_zero]
    exact mul_nonneg hE (hu₀ m)

theorem Dterm_uniform_majorant (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M, 0 ≤ M ∧ ConnJointBound S.C q M) (d q : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : Form X D} {E : ℝ}, S.FormSmooth f → 0 ≤ E →
      UniformJets (q+1) E f → BoundedDegree d f → UniformJets q (E*A) (S.Dterm f) := by
  obtain ⟨M,hM,hM₀⟩ := hC q
  let A := (1+(2:ℝ)^q*(2*((2:ℝ)^q*M)))*(S.W.P 1).variation.real univ*degreeBase 2 (d+1)^(d+1)
  have hA : 0 ≤ A := by unfold A degreeBase; positivity
  refine ⟨A,hA,fun {f E} hF hE hf hd b v hb hv I L hL => ?_⟩
  by_cases hI : I.card ≤ d+1
  · have HH (b : ℤ → X) (v : ℤ → ℝ) (hb : FiniteJumps b) (hv : MonoTo 0 v) :=
      S.D_formJetBound hS hCp hF hM₀ hM (by norm_num : 1 ≤ (1:ℝ)) hE
        (fun b v hb hv => UniformJets.formJet S hf hE hF hb hv) hb hv
    rw [S.Dterm_eq f hb]
    have H := oldPart_jetBound (HH b v hb hv)
    refine (H.2.2.2 L I hL).trans ?_
    simp only [mul_one]
    have he : (E+(2:ℝ)^q*((2*((2:ℝ)^q*M))*E))*(S.W.P 1).variation.real univ =
        E*((1+(2:ℝ)^q*(2*((2:ℝ)^q*M)))*(S.W.P 1).variation.real univ) := by ring
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (degreeBase_pow_mono (by norm_num) hI) (by positivity)) hE
  · rw [degreeJet_zero (S.degree_Dterm d hd) hb v (by omega) L,norm_zero]
    exact mul_nonneg hE hA

def Pterm (f : Form X D) : Form X D := finitePastForm (oldPart (S.P f))

omit [Countable X] in
theorem Pterm_eq (f : Form X D) {b : ℤ → X} (hb : FiniteJumps b) :
    S.Pterm f b = oldPart (S.P f) b := by
  rw [Pterm,← S.T_zero_one_eq_P,finitePastForm_eq (S.old_T_lab 0 1 f) hb]

omit [Countable X] in
theorem degree_Pterm (d : ℕ) {f : Form X D} (hf : BoundedDegree d f) :
    BoundedDegree d (S.Pterm f) := by
  intro b v hb
  rw [S.Pterm_eq f hb,← S.T_zero_one_eq_P]
  simpa only [add_zero] using S.T_old_degree 0 d 0 (a := 1) (fun b v _ => MaxDegree.one) hf hb v

theorem Pterm_uniform_majorant (hS : Good S) (hCp : S.C.FinitePatterns) (d q : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : Form X D} {E : ℝ}, S.FormSmooth f → 0 ≤ E →
      UniformJets q E f → BoundedDegree d f → UniformJets q (E*A) (S.Pterm f) := by
  let A := (S.W.P 1).variation.real univ*degreeBase 1 d^d
  have hA : 0 ≤ A := by unfold A degreeBase; positivity
  refine ⟨A,hA,fun {f E} hF hE hf hd b v hb hv I L hL => ?_⟩
  by_cases hI : I.card ≤ d
  · rw [S.Pterm_eq f hb]
    have H := oldPart_jetBound (S.P_formJetBound hS hCp hF (by norm_num : 1 ≤ (1:ℝ)) hE
      (fun b v hb hv => UniformJets.formJet S hf hE hF hb hv) hb hv)
    exact (H.2.2.2 L I hL).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (degreeBase_pow_mono le_rfl hI) (by positivity)) hE)
  · rw [degreeJet_zero (S.degree_Pterm d hd) hb v (by omega) L,norm_zero]
    exact mul_nonneg hE hA

end Bost.Index.Setting
