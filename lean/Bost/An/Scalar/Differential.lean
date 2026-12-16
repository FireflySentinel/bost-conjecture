import Bost.An.Scalar.Expansion

/-!
# Endpoint curvature and the first derivatives in the old coordinates
-/

open Function
open scoped ContDiff
noncomputable section
namespace Bost.An.Scalar
open Gr
variable {H : Type} [Group H] (C : Conn H) {b : ℤ → H}

theorem deriv_diag {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun x => f (x,x)) t =
    deriv (fun x => f (x,t)) t + deriv (fun x => f (t,x)) t := by
  have h {g : ℝ → ℝ × ℝ} {d : ℝ × ℝ} (hd : HasDerivAt g d t) (hg : g t = (t,t)) :
      deriv (f ∘ g) t = fderiv ℝ f (t,t) d := by
    simpa only [hg] using (((hf.differentiable (by simp)) (g t)).hasFDerivAt.comp_hasDerivAt t hd).deriv
  have h₁ : HasDerivAt (fun x : ℝ => (x,t)) (1,0) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h₂ : HasDerivAt (fun x : ℝ => (t,x)) (0,1) t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h₃ : HasDerivAt (fun x : ℝ => (x,x)) (1,1) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_id' _)
  exact (h h₃ rfl).trans
    ((show fderiv ℝ f (t,t) (1,1) = fderiv ℝ f (t,t) (1,0) + fderiv ℝ f (t,t) (0,1) by
      rw [← map_add]; simp).trans (congrArg₂ (· + ·) (h h₁ rfl).symm
        (h h₂ rfl).symm))

theorem smooth_a (hb : Tame b) (v : ℤ → ℝ) (i j : ℤ) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => C.a (update v i x.1) b x.2 j) := by
  have he (t : ℝ) : update v i t = updateFinset v {i} (fun _ => t) := by
    funext k
    by_cases hk : k = i
    · subst k; simp [updateFinset]
    · simp [updateFinset,hk]
  simp_rw [he]
  exact (C.smooth b hb {i} v j).comp
    ((contDiff_pi.mpr fun _ => contDiff_fst).prodMk contDiff_snd)

theorem pd_endpoint (hb : Tame b) (v : ℤ → ℝ) (l i j : ℤ) (hij : i ≠ j) :
    pd i (fun w => C.endpoint b w l j) v =
      Conn.pd (fun w => C.a w b (v l) j) i v +
        (if l = i then deriv (fun t => C.a v b t j) (v l) else 0) +
        (if l = j then Conn.pd (fun w => C.theta w b (v l)) i v else 0) := by
  by_cases hi : l = i
  · subst l
    have h := deriv_diag (smooth_a C hb v i j) (v i)
    simpa [Conn.endpoint,Gr.pd,Conn.pd,hij] using h
  · have he : (fun t => C.endpoint b (update v i t) l j) = fun t =>
        C.a (update v i t) b (v l) j + if l = j then C.theta (update v i t) b (v l) else 0 := by
      simp [Conn.endpoint,update_of_ne hi]
    unfold Gr.pd
    rw [he,ite_eq_right hi,add_zero]
    by_cases hj : l = j
    · simp only [hj,ite_true]
      exact pd_add ((C.cd_a hb (v j) j).of_le (by simp))
        ((C.cd_theta hb (v j)).of_le (by simp)) i v
    · simp [hj,Conn.pd]

theorem dv_one (l : ℤ) : (dv l : Gr ℝ) = oneForm (fun i => if l = i then 1 else 0) := by
  ext I
  by_cases hc : I.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
    simp [dv_apply,eq_comm]
  · rw [oneForm_of_card_ne _ hc,dv_apply,ite_eq_right (by rintro rfl; simp at hc)]

theorem omega_eq (hb : Tame b) (v : ℤ → ℝ) (l : ℤ) :
    C.omega b l v = twoForm (C.M v b (v l)) + dv l * oneForm (C.beta v b (v l)) := by
  unfold Conn.omega Conn.form
  rw [d_oneForm (fun i => (C.cd_endpoint hb l i).of_le (by simp)),
    dv_one,oneForm_mul_oneForm,← twoForm_add]
  ext I
  refine Gr.twoForm_congr fun i _ j _ hij => ?_
  rw [pd_endpoint C hb _ _ _ _ hij.ne,pd_endpoint C hb _ _ _ _ hij.ne',
    C.beta_eq hb, C.beta_eq hb,Conn.M]
  split_ifs <;> ring

theorem smooth_pd (hb : Tame b) (v : ℤ → ℝ) (k i j : ℤ) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ =>
      Conn.pd (fun w => C.a w b x.2 j) i (update v k x.1)) := by
  let f (z : (ℝ × ℝ) × ℝ) := C.a (update (update v k z.1.1) i z.2) b z.1.2 j
  have hf : ContDiff ℝ ∞ f := by
    let S : Finset ℤ := {k,i}
    let w := fun (z : (ℝ × ℝ) × ℝ) (l : S) => update (update v k z.1.1) i z.2 l
    have hw : ContDiff ℝ ∞ w := by
      apply contDiff_pi.mpr
      intro l
      simp only [w,update_apply]
      split_ifs <;> fun_prop
    have he (z : (ℝ × ℝ) × ℝ) :
        updateFinset v S (w z) = update (update v k z.1.1) i z.2 := by
      funext a
      by_cases h : a ∈ S
      · simp [updateFinset,h,w]
      simp [S] at h
      simp [updateFinset,S,h]
    have hh := (C.smooth b hb S v j).comp (hw.prodMk contDiff_fst.snd)
    simpa only [comp_def,he] using hh
  let g := fun x : ℝ × ℝ => update v k x.1 i
  have hg : ContDiff ℝ ∞ g := by
    simp only [g,update_apply]
    split_ifs <;> fun_prop
  have he (x : ℝ × ℝ) : Conn.pd (fun w => C.a w b x.2 j) i (update v k x.1) =
      fderiv ℝ f (x, g x) (0,1) := by
    have ht : HasDerivAt (fun t : ℝ => (x,t)) (0,1) (g x) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (((hf.differentiable (by simp)) (x,g x)).hasFDerivAt.comp_hasDerivAt (g x) ht).deriv
  simp_rw [he]
  exact ((hf.fderiv_right (m := ∞) (by simp)).comp (contDiff_id.prodMk hg)).clm_apply contDiff_const

theorem beta_fin (hb : Tame b) (v : ℤ → ℝ) (s : ℝ) (i : ℤ) :
    C.beta v b s i = - ∑ j ∈ hb.toFinset, C.M v b s j i := by
  rw [Conn.beta]
  congr 1
  apply finsum_eq_sum_of_support_subset
  intro j hj
  apply hb.mem_toFinset.mpr
  intro he
  apply hj
  change C.M v b s j i = 0
  rw [Conn.M,C.pd_off _ _ _ _ he]
  simp [Conn.pd,C.jump _ _ _ _ he]

theorem smooth_beta (hb : Tame b) (v : ℤ → ℝ) (k i : ℤ) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => C.beta (update v k x.1) b x.2 i) := by
  simp_rw [beta_fin C hb]
  exact ContDiff.neg (ContDiff.sum fun j _ =>
    (smooth_pd C hb v k j i).sub (smooth_pd C hb v k i j))

theorem pd_integrated_beta (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v)
    {k l : ℤ} (hk : k < l) (i : ℤ) :
    Gr.pd k (fun w => ∫ s in w l..w (l+1), C.beta w b s i) v =
      ∫ s in v l..v (l+1), Conn.pd (fun w => C.beta w b s i) k v := by
  let f := fun t s => C.beta (update v k t) b s i
  have hs : ContDiff ℝ 1 f.uncurry := (smooth_beta C hb v k i).of_le (by simp)
  have he := (Ops.param f hs (v k) (hv (show l ≤ l+1 by omega))).1.deriv
  simpa only [Gr.pd,Conn.pd,f,update_of_ne hk.ne',update_of_ne (show l+1 ≠ k by omega)] using he

theorem two_cases (I : Finset ℤ) (h : I.card = 2) : ∃ i j, i < j ∧ I = {i,j} := by
  obtain ⟨i,j,hne,rfl⟩ := Finset.card_eq_two.mp h
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,h,rfl⟩
  · exact ⟨j,i,h,Finset.pair_comm _ _⟩

theorem pd_curv_part (hb : Tame b) (v : ℤ → ℝ) {k l i j : ℤ} (h : k < l)
    (hij : i < j) :
    gpd k (C.omega b l) v {i,j} =
      Conn.pd (fun w => C.M w b (v l) i j) k v +
        ((if l = i then 1 else 0) * Conn.pd (fun w => C.beta w b (v l) j) k v -
         (if l = j then 1 else 0) * Conn.pd (fun w => C.beta w b (v l) i) k v) := by
  have hβ (r : ℤ) : DifferentiableAt ℝ (fun x => C.beta (update v k x) b (v l) r) (v k) :=
    ((smooth_beta C hb v k r).comp (contDiff_id.prodMk (contDiff_const (c := v l)))).differentiable
      (by simp) _
  have hM : DifferentiableAt ℝ (fun x => C.M (update v k x) b (v l) i j) (v k) :=
    (((smooth_pd C hb v k i j).sub (smooth_pd C hb v k j i)).comp
      (contDiff_id.prodMk (contDiff_const (c := v l)))).differentiable (by simp) _
  simp only [gpd_apply, Gr.pd, omega_eq C hb, Gr.add_apply, dv_one, oneForm_mul_oneForm,
    Gr.twoForm_pair _ hij, update_of_ne h.ne']
  exact (hM.hasDerivAt.add
    (((hβ j).hasDerivAt.const_mul _).sub ((hβ i).hasDerivAt.const_mul _))).deriv

theorem pd_curv_le (hb : Tame b) (v : ℤ → ℝ) {k l : ℤ} (h : k < l)
    {P : ℝ} (hP : 0 ≤ P)
    (hM : ∀ i j, |Conn.pd (fun w => C.M w b (v l) i j) k v| ≤ P)
    (hB : ∀ i, |Conn.pd (fun w => C.beta w b (v l) i) k v| ≤ P) (I : Finset ℤ) :
    |gpd k (fun w => C.omega b l w - 1) v I| ≤ 3*P := by
  have hd : Gr.CD 1 (fun w => C.omega b l w I) := ((C.gcd_form hb l).d (m := 1) (by simp)) I
  rw [gpd_apply]
  simp only [Gr.sub_apply]
  rw [pd_sub hd (CD.const _),pd_const,sub_zero]
  by_cases hc : I.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := two_cases I hc
    change |gpd k (C.omega b l) v {i,j}| ≤ _
    rw [pd_curv_part C hb v h hij]
    refine (abs_add_le _ _).trans ?_
    apply (add_le_add (hM _ _) (abs_sub _ _)).trans
    split_ifs <;> simp only [one_mul,zero_mul,abs_zero] <;> linarith [hB i,hB j]
  · have hz (w : ℤ → ℝ) : C.omega b l w I = 0 := by
      unfold Conn.omega Conn.form
      rw [d_oneForm (fun i => (C.cd_endpoint hb l i).of_le (by simp))]
      exact twoForm_of_card_ne _ hc
    simp_rw [hz]
    rw [pd_const,abs_zero]
    positivity

theorem pd_y_le (hb : Tame b) (v : ℤ → ℝ) (hv : Monotone v) {k l : ℤ} (h : k < l)
    (hw : v (l+1) - v l ≤ 9) {P : ℝ} (hP : 0 ≤ P)
    (hB : ∀ s i, |Conn.pd (fun w => C.beta w b s i) k v| ≤ P) (I : Finset ℤ) :
    |gpd k (C.y b l (l+1)) v I| ≤ 9*P := by
  rw [gpd_apply]
  by_cases hc : I.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Conn.y,oneForm_singleton]
    rw [pd_integrated_beta C hb v hv h i,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := P)
      (fun s _ => by simpa using hB s i)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (hv (by omega))),mul_comm]
    exact mul_le_mul_of_nonneg_right hw hP
  · simp only [Conn.y,oneForm_of_card_ne _ hc,pd_const,abs_zero]
    positivity

end Bost.An.Scalar
