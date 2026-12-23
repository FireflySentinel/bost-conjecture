module

public import Bost.Index.RowReadout
public import Bost.Index.BridgeJetBounds

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Kernel Bost.An.Ops Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.Index.Concat

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

def Rpart (m : ℕ) : Form X ℝ := -S.coeffC Kernel.cut m

theorem Rpart_coef (m : ℕ)
    (hBd : ∀ J, ∃ M, ∀ L w, FiniteJumps L → MonoTo m w → ‖S.Rpart m L w J‖ ≤ M) : Coef m 6 (S.Rpart m) where
  lab L L' h := by
    funext w
    simp only [Rpart,Pi.neg_apply,coeffC,coeffW,ev_label_eq S (Setting.w_homog m) h,neg_inj,add_right_inj]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_Ioo.mp hi).2.le
    have h1 : S.ev (Ser.w i) (trunc i L) = S.ev (Ser.w i) (trunc i L') := by
      apply ev_label_eq S (Setting.w_homog i)
      intro j hj
      exact h _ ((min_le_right _ _).trans (by exact_mod_cast hi'))
    have h2 : S.ev (Ser.w (m-i)) (drop i L) = S.ev (Ser.w (m-i)) (drop i L') := by
      apply ev_label_eq S (Setting.w_homog (m-i))
      intro j hj
      exact h _ (by omega)
    simp only [concat,h1,h2]
  supp L w hw h := by
    unfold Rpart
    rw [Pi.neg_apply,Pi.neg_apply, S.coeffC_eq_zero cutoff_cut m L ?_ (Or.inr h),neg_zero]
    intro i hi
    have hh := Finset.mem_Ioo.mp hi
    exact ⟨hw _ _ (by positivity) (by exact_mod_cast hh.2.le),hw _ _ (by exact_mod_cast hh.2.le) le_rfl⟩
  cont L hL := (gcd0_coeffC S m hL).neg
  bdd := hBd

theorem Rpart_past (m : ℕ) : Past m (S.Rpart m) where
  past L hL v w h := by
    simp only [Rpart,Pi.neg_apply,coeffC,coeffW,ev_time_past S (Setting.w_homog m) hL h, dchiT,chiT,h _ le_rfl,h 0 (by positivity),neg_inj,add_right_inj]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_Ioo.mp hi).2.le
    have h1 := ev_time_past S (Setting.w_homog i) (jumps_trunc hL i) (fun j hj => h j (hj.trans (by exact_mod_cast hi')))
    have h2 := ev_time_past S (Setting.w_homog (m-i)) (jumps_drop hL i) (v := v ∘ Reidx.shift i) (w := w ∘ Reidx.shift i) (fun j hj => h (j+i) (by omega))
    simp only [concat,pull,h1,h2,h (i:ℤ) (by exact_mod_cast hi')]
  deg L hL w J hJ := by
    have hd : Below (m:ℤ) (dchiT Kernel.cut m w) := by
      apply Below.smul
      apply Below.sub <;> intro I hI <;> rw [dv_apply] <;> split_ifs with he
      all_goals first | rfl | obtain ⟨i,hi,hlt⟩ := hI; rw [he,Finset.mem_singleton] at hi; omega
    have hW : Below (m:ℤ) (S.coeffW m L w) := ev_below S (Setting.w_homog m) hL w
    have hfirst := (Below.mul hd hW).smul ((-1:ℤ)^m)
    have hs : Below (m:ℤ) (∑ i ∈ Finset.Ioo 0 m, ((-1 : ℤ) ^ (m - i)) •
        ((Kernel.cut (w i - w 0) * Kernel.cut (w m - w i) - chiT Kernel.cut m w) • concat i (S.coeffW i) (S.coeffW (m-i)) L w)) := by
      apply Below.sum
      intro i hi
      have hi' := (Finset.mem_Ioo.mp hi).2.le
      have h1 := (ev_below S (Setting.w_homog i) (jumps_trunc hL i) w).mono (show (i:ℤ) ≤ m by exact_mod_cast hi')
      have h2 := Below.shift w i (ev_below S (Setting.w_homog (m-i)) (jumps_drop hL i) (w ∘ Reidx.shift i))
      rw [show ((m-i:ℕ):ℤ)+i = m by omega] at h2
      exact ((Below.mul h1 h2).smul _).smul _
    change (-S.coeffC Kernel.cut m L w) J = 0
    rw [Gr.neg_apply]
    have he : S.coeffC Kernel.cut m L w J = 0 := (Below.add hfirst hs) J hJ
    rw [he,neg_zero]

theorem Rpart_inv (hC : S.C.RespectsCosetLabels S.o) (m : ℕ) : InvCoef (G := G) (S.Rpart m) := by
  intro L hL γ
  funext w
  simp only [Rpart,Pi.neg_apply,coeffC,coeffW,ev_inv S hC (Setting.w_homog m) hL γ,neg_inj,add_right_inj]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [concat,show trunc i (fun j => γ • L j) = fun j => γ • trunc i L j from rfl,
    show drop i (fun j => γ • L j) = fun j => γ • drop i L j from rfl,
    ev_inv S hC (Setting.w_homog i) (jumps_trunc hL i) γ,
    ev_inv S hC (Setting.w_homog (m-i)) (jumps_drop hL i) γ]

theorem R_eq_series (f : Form X D) : S.R f = S.series 9 (S.Rpart) f := by
  funext L v
  ext I
  change -(∑' m, S.T m 9 (S.coeffC Kernel.cut m) f L v I) = ∑' m, S.T m 9 (S.Rpart m) f L v I
  rw [← tsum_neg]
  refine tsum_congr fun m => ?_
  have he := congrArg (fun F : Form X D => F L v I) (T_zsmul S m 9 (-1:ℤ) (S.coeffC Kernel.cut m) f)
  simpa only [Rpart,neg_one_zsmul,Pi.neg_apply,Gr.neg_apply] using he.symm

variable [Countable X]
theorem T_cutW_T_residual (hS : Good S) {χ : ℝ → ℝ} (hχ : Cutoff χ) (i j : ℕ)
    (hBi : ∀ K, ∃ M, ∀ L w, FiniteJumps L → MonoTo i w → ‖cut χ i (S.coeffW i) L w K‖ ≤ M)
    (hBj : ∀ K, ∃ M, ∀ L w, FiniteJumps L → MonoTo j w → ‖S.Rpart j L w K‖ ≤ M)
    {f : Setting.Form X D} (hf : Inp f) {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v)
    (hnext : v 0 + 9 ≤ v ((i + j + 1 : ℕ) : ℤ)) {I : Finset ℤ} (hI : ∀ k ∈ I, k ≤ 0) :
    S.T i 9 (cut χ i (S.coeffW i)) (S.T j 9 (S.Rpart j) f) b v I =
    (-1 : ℤ) ^ j • S.T (i + j) 9 (concat i (cut χ i (S.coeffW i)) (S.Rpart j)) f b v I := by
  have hi : Coef i 3 (cut χ i (S.coeffW i)) := cut_ev_coef S hχ (Setting.w_homog i) hBi
  have hj : Coef j 6 (S.Rpart j) := S.Rpart_coef j hBj
  have hp : Past i (cut χ i (S.coeffW i)) := cut_ev_past S χ (Setting.w_homog i)
  have hInv : InvCoef (G := G) (S.Rpart j) := S.Rpart_inv hS.coset j
  rw [T_T S hS (B := 9) (B' := 9) (B'' := 9) (show (0 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 6 by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hi hp hj hInv hf hb (adm_of_openCuts hv) hI]
  let U := v 0 + 9
  have he (g : Fin ((i + j) + 1) → Gh) :
      (-1 : ℤ) ^ (j * i) • simplex U (i + j) (S.integrand (i + j) (concat i (twist j (cut χ i (S.coeffW i)))
        (S.Rpart j)) f b g) v I =
      (-1 : ℤ) ^ j • simplex U (i + j) (S.integrand (i + j) (concat i (cut χ i (S.coeffW i))
        (S.Rpart j)) f b g) v I := by
    let F := S.integrand (i + j) (concat i (twist j (cut χ i (S.coeffW i))) (S.Rpart j)) f b g
    let H := S.integrand (i + j) (concat i (cut χ i (S.coeffW i)) (S.Rpart j)) f b g
    have hraw : simplexRaw U (i + j) (fun w => (-1 : ℤ) ^ (j * i) • F w) v I =
        simplexRaw U (i + j) (fun w => (-1 : ℤ) ^ j • H w) v I := by
      refine simplexRaw_congr_strict (show v 0 < U by dsimp [U]; linarith) hI _ _ _ fun w K hw hs hU _ => ?_
      have hw' := openCuts_strict_chain hv hw hs hU hnext
      have hcoef : (-1:ℤ)^(j*i) • concat i (twist j (cut χ i (S.coeffW i))) (S.Rpart j) (S.ext b g) w =
          (-1:ℤ)^j • concat i (cut χ i (S.coeffW i)) (S.Rpart j) (S.ext b g) w := by
        simp only [concat]
        rw [twist_cutW S i j χ _ (jumps_trunc (jumps_ext S hb g) i) hw',smul_mul_assoc,smul_smul,← pow_add,
          show j * i + j * (i + 1) = j + 2*(j*i) by ring,pow_add,pow_mul,neg_one_sq,one_pow,mul_one]
      have h' : (-1 : ℤ) ^ (j * i) • F w = (-1 : ℤ) ^ j • H w := by
        simp only [F,H,Setting.integrand, ← smul_mul_assoc, ← map_zsmul, smul_comm ((-1 : ℤ) ^ (j * i)),
          smul_comm ((-1 : ℤ) ^ j), hcoef]
      exact congrArg (fun a : Gr D => a K) h'
    rw [simplexRaw_zsmul, simplexRaw_zsmul, Gr.smul_apply, Gr.smul_apply] at hraw
    change (-1 : ℤ) ^ (j * i) • ((-1 : ℤ) ^ ((i + j) * I.card) • simplexRaw U (i+j) F v I) =
      (-1 : ℤ) ^ j • ((-1 : ℤ) ^ ((i + j) * I.card) • simplexRaw U (i+j) H v I)
    rw [smul_comm ((-1 : ℤ) ^ (j * i)), smul_comm ((-1 : ℤ) ^ j), hraw]
  simp only [Setting.T, Increments.vint]
  change (-1 : ℤ) ^ (j * i) • (∫ᵛ g, simplex U (i+j) (S.integrand (i+j) _ f b g) v I ∂[rowMul; S.W.P (i+j+1)]) =
    (-1 : ℤ) ^ j • (∫ᵛ g, simplex U (i+j) (S.integrand (i+j) _ f b g) v I ∂[rowMul; S.W.P (i+j+1)])
  simp_rw [← Int.cast_smul_eq_zsmul ℝ, ← VectorMeasure.integral_fun_smul, Int.cast_smul_eq_zsmul]
  exact VectorMeasure.integral_congr_ae (ae_of_all _ he)

end Bost.Index.Setting

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Kernel Bost.An.Ops Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.Index.Concat

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem Rpart_eq (m : ℕ) (L : ℤ → X) {w : ℤ → ℝ} (hL : FiniteJumps L) (hw : OpenCuts w) :
    S.Rpart m L w = Kernel.R S.C (S.lift L) w m 0 := by
  change -(S.coeffC Kernel.cut m L w) = _
  rw [S.coeffC_eq m L hw (tame_lift S hL),neg_neg]

theorem Rpart_shift_eq (m l : ℕ) (L : ℤ → X) {w : ℤ → ℝ} (hL : FiniteJumps L) (hw : OpenCuts w) :
    pull (Reidx.shift l) (S.Rpart m (drop l L)) w = Kernel.R S.C (S.lift L) w m l := by
  let v := w ∘ Reidx.shift (l:ℤ)
  have hv := openCuts_shift hw (show (0:ℤ) ≤ l by positivity)
  have h := S.Rpart_eq m (drop l L) (jumps_drop hL l) hv
  change push (Reidx.shift l) (S.Rpart m (drop l L) v) = _
  rw [show S.Rpart m (drop l L) v = _ from h]
  let F := S.lift L
  let F' := S.lift (drop l L)
  have hF : F' = fun i => F (i+l) := rfl
  have hc := compatible_shift S.C (tame_lift S hL) (l:ℤ)
  have hK (n : ℕ) (j : ℤ) : push (Reidx.shift l) (Kernel.K S.C F' v n j) = Kernel.K S.C F w n (j+l) := by
    induction n using Nat.strong_induction_on generalizing j with
    | h n ih =>
      have ho (i : ℤ) : push (Reidx.shift l) (S.C.omega F' i v) = S.C.omega F (i+l) w := by
        rw [hF]
        exact congrFun (hc.omega i) w
      have hy (i : ℤ) : push (Reidx.shift l) (S.C.y F' i (i+1) v) = S.C.y F (i+l) (i+l+1) w := by
        rw [hF]
        have he := congrFun (hc.y i (i+1)) w
        simpa only [pull,v,F,Reidx.shift_apply,add_right_comm] using he
      match n with
      | 0 => rw [Kernel.K,Kernel.K,map_sub,ho,map_one]
      | 1 => rw [Kernel.K,Kernel.K,map_mul,hy,map_sub,map_one,ho,show j+1+(l:ℤ)=j+l+1 by ring]
      | n+2 =>
        rw [Kernel.K,Kernel.K,map_sub,map_mul,hy,ih _ (by omega),map_sum,show j+1+(l:ℤ)=j+l+1 by ring]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [map_mul,ih _ (by omega),ih _ (by omega),show j+2+(l:ℤ)=j+l+2 by ring,show j+2+k+(l:ℤ)=j+l+2+k by ring]
  have hW (n : ℕ) (j : ℤ) : push (Reidx.shift l) (Kernel.W S.C F' v n j) = Kernel.W S.C F w n (j+l) := by
    cases n with
    | zero => rw [Kernel.W,Kernel.W,_root_.map_zero]
    | succ n => rw [Kernel.W,Kernel.W,map_zsmul,hK,show j+1+(l:ℤ)=j+l+1 by ring]
  have hlen (j : ℤ) (n : ℕ) : Kernel.len v j n = Kernel.len w (j+l) n := by
    unfold Kernel.len v
    simp only [Function.comp_apply,Reidx.shift_apply]
    congr 2; ring
  change push (Reidx.shift l) (Kernel.R S.C F' v m 0) = Kernel.R S.C F w m l
  unfold Kernel.R
  rw [map_neg,_root_.map_add,map_zsmul,map_mul,hW,map_sum]
  simp only [zero_add]
  congr 2
  · rw [Kernel.dcut,Kernel.dcut,push_smul,map_sub,push_dv,push_dv,hlen]
    simp only [Reidx.shift_apply,zero_add]
    congr 2; ring_nf
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_zsmul,push_smul,map_mul,hW,hW,hlen,hlen,hlen]
    simp only [zero_add]
    rw [add_comm (i:ℤ) l]

end Bost.Index.Setting
