module

public import Bost.Index.ActualResidualSeries
public import Bost.Index.ActualInteriorBounds
public import Bost.Index.ResidualSupport
public import Bost.Index.OldCoefficient

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact Bost.LocallyCompact.HaarWords

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem FormSmooth.oldPart {f : Form X D} (hf : S.FormSmooth f) :
    S.FormSmooth (Setting.oldPart f) := by
  intro ι L s hs I
  by_cases hi : ∀ i ∈ I, i ≤ (0:ℤ)
  · have he : (fun a w => Setting.oldPart f (L a) w I) = fun a w => f (L a) w I :=
      funext fun a => funext fun w => oldPart_eq f (L a) w I hi
    rw [he]
    exact hf L s hs I
  · have he : (fun a w => Setting.oldPart f (L a) w I) = fun (_ : ι) (_ : ℤ → ℝ) => (0:D) :=
      funext fun _ => funext fun _ => ite_eq_right hi
    rw [he]
    exact Rows.SmoothFamily.zero

omit [CompleteSpace D] in
theorem oldPart_jetBound {f : Form X D} {b : ℤ → X} {v : ℤ → ℝ}
    {q : ℕ} {A E : ℝ} (h : VectorFormJetBounds v q A E (f b)) :
    VectorFormJetBounds v q A E (oldPart f b) := by
  refine ⟨?_,h.2.1,h.2.2.1,?_⟩
  · intro I
    by_cases hi : ∀ i ∈ I, i ≤ (0:ℤ)
    · rw [show (fun v => oldPart f b v I) = (fun v => f b v I) from funext fun v => oldPart_eq f b v I hi]
      exact h.1 I
    · rw [show (fun v => oldPart f b v I) = (fun _ => (0:D)) from funext fun _ => ite_eq_right hi]
      exact CD.const 0
  · intro L I hL
    by_cases hi : ∀ i ∈ I, i ≤ (0:ℤ)
    · rw [show (fun v => oldPart f b v I) = (fun v => f b v I) from funext fun v => oldPart_eq f b v I hi]
      exact h.2.2.2 L I hL
    · rw [show (fun v => oldPart f b v I) = (fun _ => (0:D)) from funext fun _ => ite_eq_right hi,clockJet_const_zero]
      change (‖(0:D)‖:ℝ) ≤ _
      rw [norm_zero]
      have := h.2.1
      have := h.2.2.1
      unfold degreeBase
      positivity

theorem residualCoeffForm_smooth (hC : S.C.FinitePatterns) (kind : ResidualKind) (m : ℕ) :
    S.FormSmooth (residualCoeffForm S kind m) := by
  cases kind with
  | even => exact S.Rpart_smooth hC m
  | odd => exact S.kernelS_smooth hC m 0

theorem residualCoeffForm_clockPast (kind : ResidualKind) (m : ℕ) {b : ℤ → X}
    (hb : FiniteJumps b) (g : Fin (m+1) → Gh) :
    ClockPast m (residualCoeffForm S kind m (S.ext b g)) := by
  cases kind with
  | even => exact (S.Rpart_past m).past _ (jumps_ext S hb g)
  | odd =>
    let a := S.lift (S.ext b g)
    have ha : Tame a := tame_lift S (jumps_ext S hb g)
    let J : Finset ℤ := ha.toFinset ∪ Finset.Icc 0 m
    have hJ (j : ℤ) (hj : a j ≠ a (j+1)) : j ∈ J :=
      Finset.mem_union_left _ (ha.mem_toFinset.mpr hj)
    have hK (j : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j ≤ (0:ℤ)+m) : j ∈ J :=
      Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hj₀,by simpa using hj₁⟩)
    intro v w h
    refine (Based.kernelS S.C hJ ha m 0 hK).eq v w fun j hj => h _ ?_
    rcases Finset.mem_union.mp hj with hj | hj
    · exact S.extLift_jumps_le m b g j (ha.mem_toFinset.mp hj)
    · exact (Finset.mem_Icc.mp hj).2

theorem residualCoeffForm_fixed_jetBound (kind : ResidualKind) (m q : ℕ)
    {M : ℝ} (hC : ConnJointBound S.C (q+2) M) (hM : 0 ≤ M) :
    ∃ A E : ℝ, 1 ≤ A ∧ 0 ≤ E ∧ ∀ (b : ℤ → X) (g : Fin (m+1) → Gh) (v : ℤ → ℝ),
      FiniteJumps b → MonoTo m v → v m-v 0 ≤ 9 →
        FormJetBounds v q A E (residualCoeffForm S kind m (S.ext b g)) := by
  cases kind with
  | even =>
    obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound q
    refine ⟨2*kernelJetScale q M,residualRCost q U m,by linarith [kernelJetScale_one q M],
      by unfold residualRCost; positivity,fun b g v hb hv _ => ?_⟩
    exact S.Rpart_formJetBound (ConnJointBound.lower_order S hC (by omega)) hM hU hcut m (jumps_ext S hb g) hv
  | odd =>
    obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound (q+1)
    refine ⟨4*kernelJetScale (q+1) M,residualSCost q M U m,by linarith [kernelJetScale_one (q+1) M],
      by unfold residualSCost residualRCost residualRBase connectionJetCost; positivity,fun b g v hb hv ht => ?_⟩
    have hp := S.residualCoeffForm_clockPast .odd m hb g
    have ha := tame_lift S (jumps_ext S hb g)
    let w := fun i : ℤ => v (min i m)
    have hw : len w 0 m ≤ 9 := by
      simpa [w,len,min_eq_left (show (0:ℤ) ≤ (m:ℤ) by positivity)] using ht
    have H := kernelS_formJetBound hC hM ha w hv.monotone_clamp 0 m hw hU hcut
    refine ⟨H.1,H.2.1,H.2.2.1,fun L I hL => ?_⟩
    rw [(show ClockPast m (fun t => residualCoeffForm S .odd m (S.ext b g) t I) from
      fun v w h => congrArg (fun F : Gr ℝ => F I) (hp v w h)).clamp]
    exact H.2.2.2 L I hL

theorem degreeBase_shift_bound {C : ℝ} (hC : 1 ≤ C) (d m : ℕ) :
    degreeBase C (d+m)^(d+m) ≤
      (degreeBase C m)^m * degreeBase (degreeBase C m * 2^m) d^d := by
  let A := degreeBase C m
  let R := (1+(d:ℝ))^(3/4:ℝ)
  have hA : 1 ≤ A := degreeBase_one hC m
  have hR : 0 ≤ R := by unfold R; positivity
  have he : degreeBase C (d+m) ≤ A*R := by
    unfold A R degreeBase
    have h : 1+((d+m:ℕ):ℝ) ≤ (1+(m:ℝ))*(1+(d:ℝ)) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) d)]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h (by norm_num)) (by linarith)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hRd : R ≤ (2:ℝ)^d := by
    have h : (1+(d:ℝ)) ≤ (2:ℝ)^d := by
      have h' : d+1 ≤ 2^d := Nat.succ_le_of_lt d.lt_two_pow_self
      rw [add_comm]
      exact_mod_cast h'
    exact (Real.rpow_le_self_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d] : 1 ≤ (1+(d:ℝ))) (by norm_num : (3/4:ℝ) ≤ 1)).trans h
  calc
    degreeBase C (d+m)^(d+m) ≤ (A*R)^(d+m) := pow_le_pow_left₀ (by unfold degreeBase; positivity) he _
    _ = A^m*(A*R)^d*R^m := by rw [pow_add,mul_pow _ _ m]; ring
    _ ≤ A^m*(A*R)^d*((2:ℝ)^d)^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRd _) (by positivity)
    _ = _ := by rw [← pow_mul, Nat.mul_comm d m,pow_mul]; unfold A R degreeBase; ring

variable [Countable X]

theorem T_fixed_formJetBound (hS : Good S) (hCp : S.C.FinitePatterns) {q m : ℕ}
    {M A E B V : ℝ} (hC : ConnJointBound S.C q M) (hM : 0 ≤ M)
    {f : Form X D} (hF : S.FormSmooth f) {a : Form X ℝ} (hAs : S.FormSmooth a)
    (hA : 1 ≤ A) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v q A E (f b))
    (ha : ∀ (b : ℤ → X) (g : Fin (m+1) → Gh) v, FiniteJumps b → MonoTo m v → v m-v 0 ≤ 9 →
      FormJetBounds v q B V (a (S.ext b g))) :
    ∃ C F : ℝ, 1 ≤ C ∧ 0 ≤ F ∧ ∀ b v, FiniteJumps b → MonoTo 0 v →
      VectorFormJetBounds v q C F (S.T m 9 a f b) := by
  obtain ⟨Z,hZ,hz⟩ := S.transport_clockJet_bound hC hM
  let C := 2*max B A
  have hC₀ : 1 ≤ C := by unfold C; linarith [hA.trans (le_max_right B A)]
  let N := ((2:ℝ)^q)^2*(Z*V*E)
  have hN : 0 ≤ N := by unfold N; positivity
  let c := N*(1+(m:ℝ))^q*9^m / m.factorial * (S.W.P (m+1)).variation.real univ
  have hc : 0 ≤ c := by unfold c; positivity
  let K := degreeBase C m
  have hK : 1 ≤ K := degreeBase_one hC₀ m
  refine ⟨K*2^m,c*K^m,one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num)),by positivity,?_⟩
  intro b v hb hv
  have hsm : S.FormSmooth (S.T m 9 a f) := FormSmooth.T S hS hCp hAs hF m 9
  refine ⟨FormSmooth.gcd S hsm hb,one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num)),
      by positivity,fun L I hL => ?_⟩
  rw [FormSmooth.clockJet_T S hS hCp hAs hF m 9 hb v I L]
  let t := N * timeJetMajorant C 9 1 I.card q m
  have ht : 0 ≤ t := mul_nonneg hN (timeJetMajorant_nonneg (by linarith) (by norm_num) (by norm_num) _ _ _)
  refine (S.W.vint_norm_le ht I
    (F := fun g : Fin (m+1) → Gh => ⟨fun J => clockJet L (fun w => simplex (w 0+9) m (S.integrand m a f b g) w J) v⟩)
    (fun g => ?_)).trans ?_
  · have hG : GCD ∞ (S.integrand m a f b g) :=
      (((FormSmooth.gcd S hAs (jumps_ext S hb g)).smul
        (S.C.cd_z (tame_lift S (jumps_ext S hb g)) 0 m)).mapHom _ (continuous_algebraMap ℝ D)).mul
          ((FormSmooth.gcd S hF (jumps_col S hb g)).pull _)
    have h := simplex_jetBound_fixed m (by norm_num : (0:ℝ) ≤ 9) I L hL hG hC₀ hN (fun w hw hw' => by
      have hm := Chain.monoTo hw hv
      have he : w m-w 0 ≤ 9 := by rw [Chain.zero_eq hw]; linarith
      exact S.integrand_formJetBound m hb g w (ha b g w hb hm he)
        (hf _ _ (jumps_col S hb g) (by simpa using hm.comp_shift m)) hZ
        (fun L hL => hz m b g w L hb hm he hL))
    refine h.trans_eq ?_
    unfold t timeJetMajorant
    simp only [one_pow,one_mul]
    ring
  · calc
      t * (S.W.P (m+1)).variation.real univ = c * degreeBase C (I.card+m)^(I.card+m) := by
        unfold t c timeJetMajorant
        simp only [one_pow,one_mul]
        ring
      _ ≤ _ := by
        exact (mul_le_mul_of_nonneg_left (degreeBase_shift_bound hC₀ I.card m) hc).trans_eq (by dsimp only [K]; ring)

theorem T_residual_formJetBound (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M) (kind : ResidualKind) (m q : ℕ)
    {f : Form X D} (hF : S.FormSmooth f) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v q A E (f b)) :
    ∃ C F : ℝ, 1 ≤ C ∧ 0 ≤ F ∧ ∀ b v, FiniteJumps b → MonoTo 0 v →
      VectorFormJetBounds v q C F (oldPart (S.T m 9 (residualCoeffForm S kind m) f) b) := by
  obtain ⟨M,hM,hM₀⟩ := hC (q+2)
  obtain ⟨B,V,_,hV,hBd⟩ := S.residualCoeffForm_fixed_jetBound kind m q hM₀ hM
  obtain ⟨C,F,hC,hF₀,h⟩ := S.T_fixed_formJetBound (m := m) hS hCp (ConnJointBound.lower_order S hM₀ (by omega)) hM hF
    (S.residualCoeffForm_smooth hCp kind m) hA hE hV hf hBd
  exact ⟨C,F,hC,hF₀,fun b v hb hv => oldPart_jetBound (h b v hb hv)⟩

def finitePastForm (f : Form X D) : Form X D := fun b =>
  if FiniteJumps (trunc 0 b) then f (trunc 0 b) else fun _ => 0

omit [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] in
theorem finitePastForm_lab (f : Form X D) (b b' : ℤ → X) (h : ∀ i ≤ (0:ℤ), b i = b' i) :
    finitePastForm f b = finitePastForm f b' := by
  have he : trunc 0 b = trunc 0 b' := funext fun i => h _ (by simp)
  simp only [finitePastForm,he]

omit [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] in
theorem finitePastForm_eq {f : Form X D}
    (h : ∀ b b' : ℤ → X, (∀ i ≤ (0:ℤ), b i = b' i) → f b = f b')
    {b : ℤ → X} (hb : FiniteJumps b) : finitePastForm f b = f b := by
  rw [finitePastForm,ite_eq_left (jumps_trunc hb 0)]
  exact h _ _ (fun i hi => by simp [trunc,min_eq_left hi])

omit [Countable X] in
theorem FormSmooth.finitePastForm {f : Form X D} (hf : S.FormSmooth f) : S.FormSmooth (Setting.finitePastForm f) := by
  intro ι L s hs I
  have H (a : ι) : FiniteJumps (L a) := s.finite_toSet.subset fun i hi => hs a i hi
  have he : (fun a w => Setting.finitePastForm f (L a) w I) = fun a w => f (trunc 0 (L a)) w I :=
    funext fun a => funext fun w => by unfold Setting.finitePastForm; rw [ite_eq_left (jumps_trunc (H a) 0)]
  rw [he]
  apply hf (fun i => trunc 0 (L i)) s
  intro a i hi
  by_cases h₀ : i < 0
  · exact hs _ _ (by simpa [trunc,min_eq_left (by omega : i ≤ 0),min_eq_left (by omega : i+1 ≤ 0)] using hi)
  · exact False.elim (hi (by simp [trunc,min_eq_right (by omega : 0 ≤ i),min_eq_right (by omega : 0 ≤ i+1)]))

omit [Countable X] in
theorem finiteOldForm_input {f : Form X D} (hF : S.FormSmooth f)
    (hPast : ∀ b, FiniteJumps b → ClockPast 0 (f b))
    (hDeg : ∀ b v I, (∃ i ∈ I, (0:ℤ) < i) → f b v I = 0)
    (hComp : ∀ p ≤ (0:ℤ), ∀ c b v, FiniteJumps b → OpenTo 0 v →
      pull (collapse p) (f (insL p c (drop 1 b))) v = f b v)
    (hJumps : ∀ p c (b : ℤ → X), FiniteJumps b → FiniteJumps (insL p c (drop 1 b)))
    (hLab : ∀ b b' : ℤ → X, (∀ i ≤ (0:ℤ), b i = b' i) → f b = f b')
    {A E : ℝ} (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 1 A E (f b)) :
    InputForm 2 (finitePastForm f) := by
  refine ⟨fun b hb => (FormSmooth.gcd S (FormSmooth.finitePastForm S hF) hb).of_le (by simp),
    finitePastForm_lab f,?_,?_,?_,?_,?_⟩
  · intro b v w h
    by_cases hb : FiniteJumps (trunc 0 b)
    · simp only [finitePastForm,ite_eq_left hb]
      exact hPast _ hb _ _ h
    · simp only [finitePastForm,ite_eq_right hb]
  · intro b v I h
    by_cases hb : FiniteJumps (trunc 0 b)
    · simp only [finitePastForm,ite_eq_left hb,hDeg _ _ _ h]
    · simp [finitePastForm,hb]
  · intro p hp c b v hb hv
    change pull (collapse p) _ _ = _
    rw [finitePastForm_eq hLab hb,finitePastForm_eq hLab (hJumps p c b hb)]
    exact hComp p hp c b v hb hv
  · intro I
    refine ⟨E*degreeBase A I.card^I.card,fun b v hb hv => ?_⟩
    rw [finitePastForm_eq hLab hb]
    exact (hf b v hb hv).2.2.2 [] I (by simp)
  · intro I
    refine ⟨E*degreeBase A I.card^I.card,fun b v i hb hv => ?_⟩
    rw [finitePastForm_eq hLab hb]
    exact (hf b v hb hv).2.2.2 [i] I (by simp)

end Bost.Index.Setting
