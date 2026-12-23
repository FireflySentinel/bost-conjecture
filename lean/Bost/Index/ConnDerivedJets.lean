module

public import Bost.Index.IntervalJetBounds

@[expose] public section

noncomputable section
open Set Function MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Cn Bost.LocallyCompact

theorem clockJet_length_bound (l r : ℤ) (v : ℤ → ℝ) (L : List ℤ) (hv : |v r-v l| ≤ 9) :
    |clockJet L (fun w => w r-w l) v| ≤ 9 := by
  rcases List.eq_nil_or_concat L with rfl|⟨L,i,rfl⟩
  · exact hv
  · rw [List.concat_eq_append,clockJet_append]
    have h : Gr.pd i (fun w => w r-w l) = fun _ => (if r = i then (1:ℝ) else 0)-(if l = i then 1 else 0) := by
      funext w
      rw [pd_sub (CD.coord _) (CD.coord _),pd_coord,pd_coord]
    change |clockJet L (Gr.pd i (fun w => w r-w l)) v| ≤ _
    rw [h]
    refine (clockJet_const_bound _ _ _).trans ?_
    split <;> split <;> norm_num

theorem interval_clockJet_bound {f : JointField} (hf : JointSmooth f) (l r : ℤ)
    (v : ℤ → ℝ) (L : List ℤ) (hv : |v r-v l| ≤ 9) {q : ℕ} (hL : L.length ≤ q) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t (m : List Var.Axis), m.length ≤ q → |Var.jet m f v t| ≤ M) :
    |clockJet L (fun w => ∫ s in w l..w r, f w s) v| ≤ (2:ℝ)^q*(9*((2:ℝ)^q*M)) := by
  have he : (fun w => ∫ s in w l..w r, f w s) = fun w => (w r-w l)*(∫ t in Icc (0:ℝ) 1, f w (affineTime l r t w)) := by
    funext w
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    simp [affineTime]
  rw [he]
  have h := clockJet_mul_bound L v ((CD.coord r).sub (CD.coord l)) (affineAverage_cd hf l r)
    (A := 9) (B := (2:ℝ)^q*M) (by norm_num) (by positivity)
    (fun k _ => clockJet_length_bound l r v k hv)
    (fun k hk => (affineAverage_clockJet_bound hf l r v k hM (fun t m _ hm => hb _ m (hm.trans (hk.trans hL)))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hk.trans hL)) hM))
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hL) (by positivity))

theorem exp_clockJet_bound (q : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ {f : (ℤ → ℝ) → ℝ}, CD ∞ f → ∀ (v : ℤ → ℝ) (L : List ℤ), L.length ≤ q →
      (∀ k : List ℤ, k.length ≤ q → |clockJet k f v| ≤ M) →
      |clockJet L (fun w => Real.exp (f w)) v| ≤ B := by
  induction q with
  | zero =>
    refine ⟨Real.exp M,Real.exp_pos _ |>.le,fun {f} hf v L hL hb => ?_⟩
    have he : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hL)
    subst L
    simpa only [clockJet,abs_of_nonneg (Real.exp_pos _).le] using Real.exp_le_exp.2 ((le_abs_self _).trans (hb [] (by simp)))
  | succ q ih =>
    obtain ⟨B,hB,hbound⟩ := ih
    refine ⟨max (Real.exp M) ((2:ℝ)^q*(B*M)),(Real.exp_pos _).le.trans (le_max_left _ _),fun {f} hf v L hL hb => ?_⟩
    rcases List.eq_nil_or_concat L with rfl|⟨L,i,rfl⟩
    · have he : |clockJet [] (fun w => Real.exp (f w)) v| ≤ Real.exp M := by
        simp only [clockJet,abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hb [] (by simp)))
      exact he.trans (le_max_left _ _)
    · have hL' : L.length ≤ q := by simpa using hL
      rw [List.concat_eq_append,clockJet_append]
      change |clockJet L (Gr.pd i (fun w => Real.exp (f w))) v| ≤ _
      have he : Gr.pd i (fun w => Real.exp (f w)) = fun w => Real.exp (f w)*Gr.pd i f w := by
        funext w
        rw [pd_comp Real.differentiable_exp (hf.of_le (by simp)),Real.deriv_exp,smul_eq_mul,mul_comm]
      rw [he]
      have hpd (k : List ℤ) (hk : k.length ≤ L.length) : |clockJet k (Gr.pd i f) v| ≤ M := by
        change |clockJet k (clockJet [i] f) v| ≤ M
        rw [← clockJet_append]
        exact hb _ (by simp; omega)
      refine (clockJet_mul_bound L v (CD.comp Real.contDiff_exp hf) (hf.pd (by simp) i) hB hM
        (fun k hk => hbound hf v k (hk.trans hL') (fun j hj => hb j (hj.trans (Nat.le_succ _)))) hpd).trans ?_
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hL') (mul_nonneg hB hM)).trans (le_max_right _ _)

variable {G : Type*} [Group G]

theorem ConnJointBound.logZ {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C q M) (hM : 0 ≤ M) :
    ∀ (b : ℤ → G) (v : ℤ → ℝ) (l r : ℤ) (L : List ℤ), Tame b → Monotone v → |v r-v l| ≤ 9 → L.length ≤ q →
      |clockJet L (C.logZ b l r) v| ≤ (2:ℝ)^q*(9*((2:ℝ)^q*M)) := by
  intro b v l r L hb hv ht hL
  exact interval_clockJet_bound (conn_theta_jointSmooth C hb) l r v L ht hL hM (fun t m hm => (hC b v t m hb hv hm).1)

theorem ConnJointBound.z {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C q M) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : ℤ → G) (v : ℤ → ℝ) (l r : ℤ) (L : List ℤ),
      Tame b → Monotone v → |v r-v l| ≤ 9 → L.length ≤ q → |clockJet L (C.z b l r) v| ≤ B := by
  obtain ⟨B,hB,he⟩ := exp_clockJet_bound q (M := (2:ℝ)^q*(9*((2:ℝ)^q*M))) (by positivity)
  refine ⟨B,hB,fun b v l r L hb hv ht hL => ?_⟩
  exact he (C.cd_logZ hb l r) v L hL (fun k hk => ConnJointBound.logZ hC hM b v l r k hb hv ht hk)

theorem ConnJointBound.endpoint {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C q M) (hM : 0 ≤ M)
    (b : ℤ → G) (v : ℤ → ℝ) (i j : ℤ) (L : List ℤ) (hb : Tame b) (hv : Monotone v) (hL : L.length ≤ q) :
    |clockJet L (fun w => C.endpoint b w i j) v| ≤ 2*((2:ℝ)^q*M) := by
  have ha : |clockJet L (fun w => C.a w b (w i) j) v| ≤ (2:ℝ)^q*M := by
    have h := clockJet_affine_bound L (conn_a_jointSmooth C hb j) i i (a := 0) (by norm_num) v hM
      (fun m hm => (hC b v (affineTime i i 0 v) m hb hv (hm.trans hL)).2.1 j)
    simp only [affineTime,sub_self,zero_mul,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hL) hM)
  have ht : |clockJet L (fun w => C.theta w b (w i)) v| ≤ (2:ℝ)^q*M := by
    have h := clockJet_affine_bound L (conn_theta_jointSmooth C hb) i i (a := 0) (by norm_num) v hM
      (fun m hm => (hC b v (affineTime i i 0 v) m hb hv (hm.trans hL)).1)
    simp only [affineTime,sub_self,zero_mul,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hL) hM)
  have hcdA : CD ∞ (fun w => C.a w b (w i) j) := by
    intro S w
    exact (C.smooth b hb S w j).comp (contDiff_id.prodMk (contDiff_updateFinset_apply S w i))
  have hcdT : CD ∞ (fun w => C.theta w b (w i)) := by
    intro S w
    exact (conn_theta_jointSmooth C hb).run (updateFinset w S) (fun x => updateFinset w S x i)
      (contDiff_updateFinset_apply S w) (contDiff_updateFinset_apply S w i)
  unfold Conn.endpoint
  by_cases he : i = j
  · simp only [he,ite_true] at ha ht hcdA hcdT ⊢
    rw [clockJet_add L hcdA hcdT]
    exact ((abs_add_le _ _).trans (add_le_add ha ht)).trans_eq (by ring)
  · simp only [he,ite_false,add_zero]
    exact ha.trans (by linarith [show 0 ≤ (2:ℝ)^q*M by positivity])

theorem ConnJointBound.form {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C q M) (hM : 0 ≤ M)
    (b : ℤ → G) (v : ℤ → ℝ) (i : ℤ) (I : Finset ℤ) (L : List ℤ) (hb : Tame b) (hv : Monotone v) (hL : L.length ≤ q) :
    |clockJet L (fun w => C.form b i w I) v| ≤ 2*((2:ℝ)^q*M) := by
  by_cases h : I.card = 1
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
    simp only [Conn.form,oneForm_singleton]
    exact ConnJointBound.endpoint hC hM b v i j L hb hv hL
  · simp only [Conn.form,oneForm_of_card_ne _ h]
    exact (clockJet_const_bound L 0 v).trans (by simp; positivity)

theorem ConnJointBound.omega {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C (q+1) M) (hM : 0 ≤ M)
    (b : ℤ → G) (v : ℤ → ℝ) (i : ℤ) (I : Finset ℤ) (L : List ℤ) (hb : Tame b) (hv : Monotone v) (hL : L.length ≤ q) :
    |clockJet L (fun w => C.omega b i w I) v| ≤ 4*((2:ℝ)^(q+1)*M) := by
  let f (j k : ℤ) (v : ℤ → ℝ) := Gr.pd j (fun w => C.endpoint b w i k) v
  have he (w : ℤ → ℝ) : C.omega b i w = twoForm (fun j k => f j k w-f k j w) :=
    d_oneForm (fun j => (C.cd_endpoint hb i j).of_le (by simp)) w
  simp_rw [he]
  by_cases h : I.card = 2
  · obtain ⟨j,k,hjk,rfl⟩ := Finset.card_eq_two.mp h
    have hbound (j k : ℤ) : |clockJet L (f j k) v| ≤ 2*((2:ℝ)^(q+1)*M) := by
      change |clockJet L (clockJet [j] (fun w => C.endpoint b w i k)) v| ≤ _
      rw [← clockJet_append]
      exact ConnJointBound.endpoint hC hM b v i k _ hb hv (by simpa using hL)
    have hf (j k : ℤ) : CD ∞ (f j k) := (C.cd_endpoint hb i k).pd (by simp) j
    wlog hlt : j < k generalizing j k
    · have H : k < j := lt_of_le_of_ne (le_of_not_gt hlt) hjk.symm
      rw [Finset.pair_comm]
      exact this k j hjk.symm (by rw [Finset.pair_comm]; exact h) H
    simp only [twoForm_pair _ hlt]
    rw [clockJet_sub L (hf j k) (hf k j)]
    exact ((abs_sub _ _).trans (add_le_add (hbound j k) (hbound k j))).trans_eq (by ring)
  · simp only [twoForm_of_card_ne _ h]
    exact (clockJet_const_bound L 0 v).trans (by simp; positivity)

theorem ConnJointBound.y {C : Conn G} {q : ℕ} {M : ℝ} (hC : ConnJointBound C q M) (hM : 0 ≤ M)
    (b : ℤ → G) (v : ℤ → ℝ) (i j : ℤ) (I : Finset ℤ) (L : List ℤ) (hb : Tame b) (hv : Monotone v)
    (ht : |v j-v i| ≤ 9) (hL : L.length ≤ q) :
    |clockJet L (fun w => C.y b i j w I) v| ≤ (2:ℝ)^q*(9*((2:ℝ)^q*M)) := by
  by_cases h : I.card = 1
  · obtain ⟨k,rfl⟩ := Finset.card_eq_one.mp h
    simp only [Conn.y,oneForm_singleton]
    exact interval_clockJet_bound (conn_beta_jointSmooth C hb k) i j v L ht hL hM
      (fun t m hm => (hC b v t m hb hv hm).2.2.2 k)
  · simp only [Conn.y,oneForm_of_card_ne _ h]
    exact (clockJet_const_bound L 0 v).trans (by simp; positivity)

end Bost.Index
