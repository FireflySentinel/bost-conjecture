module

public import Bost.Index.ResidualDerivative
public import Bost.An.Ops.BasicK

@[expose] public section

noncomputable section
open Function
open scoped Classical ContDiff

namespace Bost.An.Conn.Compatible

open Bost.An.Gr Bost.An.Kernel Bost.Index

variable {G : Type*} [Group G] {C : Conn G} {b b' : ℤ → G} {π : Reidx}
  (h : C.Compatible b b' π) (hπ : ∀ i, 0 ≤ i → π i = i)

include h hπ

theorem kernelK (n : ℕ) (l : ℤ) (hl : 0 ≤ l) (v : ℤ → ℝ) :
    push π (K C b' (v ∘ π) n l) = K C b v n l := by
  have ho (i : ℤ) (hi : 0 ≤ i) : push π (C.omega b' i (v ∘ π)) = C.omega b i v := by
    have he := congrFun (h.omega i) v
    rw [hπ i hi] at he
    exact he
  have hy (i : ℤ) (hi : 0 ≤ i) : push π (C.y b' i (i+1) (v ∘ π)) = C.y b i (i+1) v := by
    have he := congrFun (h.y i (i+1)) v
    rw [hπ i hi,hπ (i+1) (by omega)] at he
    exact he
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match n with
    | 0 => rw [K,K,map_sub,ho _ hl,map_one]
    | 1 => rw [K,K,map_mul,hy _ hl,map_sub,map_one,ho _ (by omega)]
    | n+2 =>
      rw [K,K,map_sub,map_mul,hy _ hl,ih _ (by omega) _ (by omega),map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [map_mul,ih _ (by omega) _ (by omega),ih _ (by omega) _ (by omega)]

theorem kernelW (n : ℕ) (l : ℤ) (hl : 0 ≤ l) (v : ℤ → ℝ) :
    push π (W C b' (v ∘ π) n l) = W C b v n l := by
  cases n with
  | zero => rw [W,W,map_zero]
  | succ n => rw [W,W,map_zsmul,h.kernelK hπ _ _ (by omega)]

theorem kernelR (n : ℕ) (l : ℤ) (hl : 0 ≤ l) (v : ℤ → ℝ) :
    push π (R C b' (v ∘ π) n l) = R C b v n l := by
  have hd (j : ℤ) (hj : 0 ≤ j) (k : ℕ) : len (v ∘ π) j k = len v j k := by
    simp only [len,comp_apply,hπ _ hj,hπ (j+k) (by omega)]
  rw [R,R,map_neg,map_add,map_zsmul,map_mul,h.kernelW hπ _ _ hl,map_sum]
  congr 2
  · rw [dcut,dcut,push_smul,map_sub,push_dv,push_dv,hd _ hl,hπ _ hl,hπ (l+n) (by omega)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul,push_smul,map_mul,h.kernelW hπ _ _ hl,h.kernelW hπ _ _ (by omega),hd _ hl,hd _ hl,hd _ (by omega)]

theorem kernelConnection (n : ℕ) (v : ℤ → ℝ) (hneg : ∀ i, π i < 0 ↔ i < 0) :
    push π (connection C b' (v ∘ π) n 0) = connection C b v n 0 := by
  have hlog : (fun w => C.logZ b' 0 n (w ∘ π)) = C.logZ b 0 n := by
    funext w
    rw [h.logZ w,hπ 0 le_rfl,hπ n (by positivity)]
  have hz (k : ℤ) : (∑ i ∈ π.fib k, Gr.pd i (C.logZ b' 0 n) (v ∘ π)) = Gr.pd k (C.logZ b 0 n) v := by
    rw [← pd_pull ((C.cd_logZ h.tame' 0 n).of_le (by simp)) π k v,hlog]
  have hform := congrFun (h.form 0) v
  rw [hπ 0 le_rfl] at hform
  change push π (oneForm _) = oneForm _ at hform
  rw [push_oneForm] at hform
  change push π (oneForm _) = oneForm _
  rw [push_oneForm]
  apply congrArg oneForm
  funext k
  by_cases hk : k < 0
  · simp only [ite_eq_left hk,zero_add]
    have hneg' (i : ℤ) (hi : i ∈ π.fib k) : i < 0 := (hneg i).mp (((π.mem_fib i k).mp hi).symm ▸ hk)
    calc
      _ = ∑ i ∈ π.fib k, (C.endpoint b' (v ∘ π) 0 i + Gr.pd i (C.logZ b' 0 n) (v ∘ π)) := Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (hneg' i hi)]
      _ = _ := by
        rw [Finset.sum_add_distrib,hz]
        have hh := congrArg (fun f : Gr ℝ => f {k}) hform
        simp only [oneForm_singleton] at hh
        rw [hh]
  · simp only [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [ite_eq_right fun hn => hk (((π.mem_fib i k).mp hi) ▸ (hneg i).mpr hn)]

theorem kernelS (n : ℕ) (v : ℤ → ℝ) (hneg : ∀ i, π i < 0 ↔ i < 0) :
    push π (S C b' (v ∘ π) n 0) = S C b v n 0 := by
  have hd (j : ℤ) (hj : 0 ≤ j) (k : ℕ) : len (v ∘ π) j k = len v j k := by
    simp only [len,comp_apply,hπ _ hj,hπ (j+k) (by omega)]
  have hp : pull π (fun w => R C b' w n 0) = (fun w => R C b w n 0) := funext (h.kernelR hπ _ _ le_rfl)
  have hder := oldDerivative_pull ((cd_R C h.tame' n 0).of_le (by simp)) π hneg v
  rw [hp] at hder
  have hd' : push π (oldD 0 (fun w => R C b' w n 0) (v ∘ π)) = oldD 0 (fun w => R C b w n 0) v := hder.symm
  rw [S,S,map_add,map_zsmul,map_add,map_mul,hd',h.kernelConnection hπ _ _ hneg,h.kernelR hπ _ _ le_rfl,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,push_smul,map_mul,h.kernelW hπ _ _ le_rfl,h.kernelR hπ _ _ (by omega),hd _ le_rfl]

end Bost.An.Conn.Compatible

namespace Bost.An.Ops

open Bost.An.Kernel Bost.An.Gr Set Filter
open scoped Topology

variable {G : Type*} [Group G] (C : Conn G) {b b' : ℤ → G} {v : ℤ → ℝ} {j₀ m : ℤ}

theorem earlyAgreement (hv : OpenCuts v) (hb : Tame b) (hb' : Tame b')
    (hEarly : v j₀ < v 0-7/8) (hLab : ∀ i, j₀ < i → i ≤ m → b i = b' i) : Agreement C m b b' v v := by
  have he (s : ℝ) (hs₀ : v 0 ≤ s) (hs₁ : s ≤ v m) : C.a v b s = C.a v b' s := by
    funext i
    by_cases hi : v i ∈ Ioo (s-7/8) (s-1/8)
    · have h₀ : v j₀ ≤ s-7/8 := by linarith
      have h₁ : s-1/8 ≤ v m := by linarith
      exact C.loc v v b b' s j₀ m hb hb' hv.strict.monotone hv.strict.monotone h₀ h₀ h₁ h₁
        (fun _ _ _ => rfl) hLab i (hv.strict.lt_iff_lt.mp (h₀.trans_lt hi.1)) (hv.strict.lt_iff_lt.mp (hi.2.trans_le h₁))
    · rw [C.window _ _ _ _ hb hv.strict.monotone hi,C.window _ _ _ _ hb' hv.strict.monotone hi]
  refine ⟨fun _ _ _ => rfl,?_,?_⟩
  · intro l hl hm
    have h := he (v l) (hv.strict.monotone hl) (hv.strict.monotone hm)
    unfold Conn.form Conn.endpoint
    simp only [Conn.theta,h]
  · intro l r hl hr hm
    unfold Conn.logZ
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (hv.strict.monotone hr)]
    intro s hs
    simp only [Conn.theta,he s ((hv.strict.monotone hl).trans hs.1) (hs.2.trans (hv.strict.monotone hm))]

theorem earlySameCuts (hv : OpenCuts v) (hb : Tame b) (hb' : Tame b')
    (hEarly : v j₀ < v 0-7/8) (hLab : ∀ i, j₀ < i → i ≤ m → b i = b' i) : SameCuts C m b b' v v := by
  have hpert {w : ℤ → ℝ} (hE : w j₀ < w 0-7/8) (i : ℤ) :
      ∀ᶠ t in 𝓝 (w i), update w i t j₀ < update w i t 0-7/8 := by
    have hc (k : ℤ) : Continuous (fun t => update w i t k) := by
      by_cases H : k = i <;> simp [H] <;> fun_prop
    exact (isOpen_lt (hc j₀) ((hc 0).sub continuous_const)).eventually_mem (by simpa using hE)
  have he {w : ℤ → ℝ} (hw : OpenCuts w) (hE : w j₀ < w 0-7/8) : AgreementD C m b b' w w := by
    refine ⟨earlyAgreement C hw hb hb' hE hLab,fun i => ?_⟩
    filter_upwards [hw.perturb i,hpert hE i] with t ht hE'
    simpa only [sub_self,add_zero] using earlyAgreement C ht hb hb' hE' hLab
  refine ⟨he hv hEarly,fun i => ?_⟩
  filter_upwards [hv.perturb i,hpert hEarly i] with t ht hE
  simpa only [sub_self,add_zero] using he ht hE

end Bost.An.Ops

namespace Bost.An.Kernel

open Bost.An.Gr

variable {G : Type*} [Group G] (C : Conn G) {b : ℤ → G} (hb : Tame b)

theorem len_translate (v : ℤ → ℝ) (t : ℝ) (l : ℤ) (m : ℕ) :
    len (translate v t) l m = len v l m := by
  change v (l+m)+t-(v l+t) = v (l+m)-v l
  ring

include hb

theorem R_translate (v : ℤ → ℝ) (t : ℝ) (l : ℤ) (m : ℕ) :
    R C b (translate v t) m l = R C b v m l := by
  simp only [R,dcut,len_translate,fun j i => (basic_W C hb j i).time v t]

theorem connection_translate (v : ℤ → ℝ) (t : ℝ) (l : ℤ) (m : ℕ) :
    connection C b (translate v t) m l = connection C b v m l := by
  have hlog : Translation (C.logZ b l (l+m)) :=
    fun w t' => Real.exp_injective (C.translate_z hb w l (l+m) t')
  have hform := (C.basic_form hb l).time v t
  have he (i : ℤ) : C.endpoint b (translate v t) l i = C.endpoint b v l i := by
    simpa only [Conn.form,oneForm_singleton] using congrArg (fun f : Gr ℝ => f {i}) hform
  unfold connection
  apply congrArg oneForm
  funext i
  simp only [he,translated_pd hlog]

theorem S_translate (v : ℤ → ℝ) (t : ℝ) (l : ℤ) (m : ℕ) :
    S C b (translate v t) m l = S C b v m l := by
  have hd : oldD l (fun w => R C b w m l) (translate v t) =
      oldD l (fun w => R C b w m l) v := by
    ext I
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    exact translated_pd (fun w u => congrArg (fun f : Gr ℝ => f (I.erase i)) (R_translate C hb w u l m)) i v t
  simp only [S,hd,connection_translate C hb,R_translate C hb,len_translate,fun j i => (basic_W C hb j i).time v t]

end Bost.An.Kernel

namespace Bost.An.Ops

open Bost.An.Gr Filter
open scoped Topology

variable {G : Type*} [Group G] (C : Conn G) {b : ℤ → G} {v v' : ℤ → ℝ} {m : ℤ}

theorem earlyAgreement_clocks (hb : Tame b) (hv : OpenCuts v) (hv' : OpenCuts v')
    {j : ℤ} (h₀ : v j < v 0-7/8) (h₀' : v' j < v' 0-7/8)
    (he : ∀ i, j < i → v i = v' i) :
    Agreement C m b b v v' := by
  have hj : j < 0 := hv.strict.lt_iff_lt.mp (show v j < v 0 by linarith)
  have ha (s : ℝ) (hs₀ : v 0 ≤ s) (hs₁ : s ≤ v m) : C.a v b s = C.a v' b s := by
    funext i
    have hh₀ : v j ≤ s-7/8 := by linarith
    have hh₀' : v' j ≤ s-7/8 := by linarith [he 0 hj]
    have hh₁ : s-1/8 ≤ v m := by linarith
    have hjm : j < m := by
      apply hv.strict.lt_iff_lt.mp
      linarith
    have hh₁' : s-1/8 ≤ v' m := by linarith [he m hjm]
    by_cases hi : v i ∈ Set.Ioo (s-7/8) (s-1/8)
    · exact C.loc v v' b b s j m hb hb hv.strict.monotone hv'.strict.monotone hh₀ hh₀' hh₁ hh₁'
        (fun a ja _ => he a ja) (fun _ _ _ => rfl) i (hv.strict.lt_iff_lt.mp (hh₀.trans_lt hi.1))
        (hv.strict.lt_iff_lt.mp (hi.2.trans_le hh₁))
    · have hi' : v' i ∉ Set.Ioo (s-7/8) (s-1/8) := fun h =>
        hi (he i (hv'.strict.lt_iff_lt.mp (hh₀'.trans_lt h.1)) ▸ h)
      rw [C.window _ _ _ _ hb hv.strict.monotone hi,C.window _ _ _ _ hb hv'.strict.monotone hi']
  refine ⟨fun i hi _ => he i (hj.trans_le hi),?_,?_⟩
  · intro l hl hm
    have h := ha (v l) (hv.strict.monotone hl) (hv.strict.monotone hm)
    change oneForm (C.endpoint b v l) = oneForm (C.endpoint b v' l)
    apply congrArg oneForm
    funext i
    simp only [Conn.endpoint,Conn.theta,← he l (hj.trans_le hl),h]
  · intro l r hl hlr hr
    unfold Conn.logZ
    rw [← he l (hj.trans_le hl),← he r (hj.trans_le (hl.trans hlr))]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (hv.strict.monotone hlr)]
    intro s hs
    simp only [Conn.theta,ha s ((hv.strict.monotone hl).trans hs.1) (hs.2.trans (hv.strict.monotone hr))]

theorem earlySameCuts_clocks (hb : Tame b) (hv : OpenCuts v) (hv' : OpenCuts v')
    {j : ℤ} (h₀ : v j < v 0-7/8) (h₀' : v' j < v' 0-7/8)
    (he : ∀ i, j < i → v i = v' i) :
    SameCuts C m b b v v' := by
  have hPert {w : ℤ → ℝ} (hw : OpenCuts w) (ho : w j < w 0-7/8) (i : ℤ) :
      ∀ᶠ t in 𝓝 (w i), OpenCuts (update w i t) ∧ update w i t j < update w i t 0-7/8 := by
    have hc (k : ℤ) : Continuous (fun t => update w i t k) := by
      by_cases H : k = i <;> simp [H] <;> fun_prop
    exact hw.perturb i |>.and ((isOpen_lt (hc j) ((hc 0).sub continuous_const)).eventually_mem (by simpa using ho))
  have hBoth {w w' : ℤ → ℝ} (hw : OpenCuts w) (hw' : OpenCuts w')
      (ho : w j < w 0-7/8) (ho' : w' j < w' 0-7/8) (i : ℤ) :
      ∀ᶠ t in 𝓝 (w i), (OpenCuts (update w i t) ∧ update w i t j < update w i t 0-7/8) ∧
        (OpenCuts (update w' i (t+(w' i-w i))) ∧ update w' i (t+(w' i-w i)) j < update w' i (t+(w' i-w i)) 0-7/8) := by
    have hT : Tendsto (fun t : ℝ => t+(w' i-w i)) (𝓝 (w i)) (𝓝 (w' i)) := by
      have hc : Continuous (fun t : ℝ => t+(w' i-w i)) := continuous_id.add continuous_const
      have he : w i+(w' i-w i)=w' i := by ring
      simpa only [ContinuousAt,he] using hc.continuousAt (x := w i)
    exact (hPert hw ho i).and (hT.eventually (hPert hw' ho' i))
  have heq {w w' : ℤ → ℝ} (h : ∀ i, j < i → w i = w' i) (i : ℤ) (t : ℝ) :
      ∀ k, j < k → update w i t k = update w' i (t+(w' i-w i)) k := by
    intro k hk
    by_cases e : k = i
    · subst k; simp [h i hk]
    · simp [e,h k hk]
  have hD {w w' : ℤ → ℝ} (hw : OpenCuts w) (hw' : OpenCuts w')
      (ho : w j < w 0-7/8) (ho' : w' j < w' 0-7/8) (h : ∀ i, j < i → w i = w' i) :
      AgreementD C m b b w w' := by
    refine ⟨earlyAgreement_clocks C hb hw hw' ho ho' h,fun i => ?_⟩
    filter_upwards [hBoth hw hw' ho ho' i] with t ht
    exact earlyAgreement_clocks C hb ht.1.1 ht.2.1 ht.1.2 ht.2.2 (heq h i t)
  refine ⟨hD hv hv' h₀ h₀' he,fun i => ?_⟩
  filter_upwards [hBoth hv hv' h₀ h₀' i] with t ht
  exact hD ht.1.1 ht.2.1 ht.1.2 ht.2.2 (heq he i t)

end Bost.An.Ops
