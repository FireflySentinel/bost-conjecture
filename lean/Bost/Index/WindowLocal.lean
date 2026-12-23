module

public import Bost.Index.ResidualHorizontal

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical Topology

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
  Bost.LocallyCompact Bost.LocallyCompact.HaarWords

theorem simplexRaw_same_cuts {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {B : ℝ} {v v' : ℤ → ℝ} (hv : v 0 < B) (hc : v' 0 = v 0) (J K : Finset ℤ) :
    ∀ (m : ℕ) (F H : (ℤ → ℝ) → Gr A),
      (∀ w w', Chain m v w → Chain m v' w' →
        (∀ i : ℕ, i < m → w i < w ((i+1:ℕ):ℤ)) →
        (∀ i : ℕ, i < m → w' i < w' ((i+1:ℕ):ℤ)) → w m < B →
        (∀ i : ℤ, 0 ≤ i → i ≤ m → w' i = w i) →
        F w (J ∪ future m) = H w' (K ∪ future m)) →
      simplexRaw B m F v J = simplexRaw B m H v' K
  | 0,F,H,h => by
    have h' := h v v' ⟨fun _ _ => rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
      ⟨fun _ _ => rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
      (fun i hi => (Nat.not_lt_zero i hi).elim) (fun i hi => (Nat.not_lt_zero i hi).elim) (by simpa using hv)
      (fun i hi hj => by obtain rfl : i = 0 := by omega
                         exact hc)
    simpa [future,simplexRaw] using h'
  | m+1,F,H,h => by
    change simplexRaw B m (step B m F) v J = simplexRaw B m (step B m H) v' K
    refine simplexRaw_same_cuts hv hc J K m _ _ fun w w' hw hw' hs hs' hB he => ?_
    have hm : w' m = w m := he m (by omega) le_rfl
    have hIns (J : Finset ℤ) : insert ((m+1:ℕ):ℤ) (J ∪ future m) = J ∪ future (m+1) := by
      ext k
      simp only [Finset.mem_insert,Finset.mem_union,future,Finset.mem_Ioc]
      by_cases hK : k ∈ J
      · simp [hK]
      · simp only [hK, false_or]
        omega
    change (∫ t in w m..B, F (update w ((m+1:ℕ):ℤ) t) (insert ((m+1:ℕ):ℤ) (J ∪ future m))) =
      ∫ t in w' m..B, H (update w' ((m+1:ℕ):ℤ) t) (insert ((m+1:ℕ):ℤ) (K ∪ future m))
    rw [hm,hIns J,hIns K,intervalIntegral.integral_of_le hB.le,intervalIntegral.integral_of_le hB.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    refine h _ _ (hw.update ht.1.le) (hw'.update (hm ▸ ht.1.le)) ?_ ?_ (by rw [update_self]; exact ht.2) ?_
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
      · rw [update_of_ne (by omega),update_of_ne (by omega)]
        exact hs i hlt
      · rw [update_of_ne (by omega),update_self]
        exact ht.1
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
      · rw [update_of_ne (by omega),update_of_ne (by omega)]
        exact hs' i hlt
      · rw [update_of_ne (by omega),update_self,hm]
        exact ht.1
    · intro i hi him
      by_cases hh : i = ((m+1:ℕ):ℤ)
      · rw [hh,update_self,update_self]
      · rw [update_of_ne hh,update_of_ne hh]
        exact he i hi (by omega)

end Bost.Index

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
  Bost.LocallyCompact Bost.LocallyCompact.HaarWords Bost.LocallyCompact.VectorKernelSampling

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

def WindowLocal (f : Form X D) : Prop :=
  ∀ b b' v v' (j : ℤ), FiniteJumps b → FiniteJumps b' → OpenCuts v → OpenCuts v' →
    j < 0 → v j ≤ v 0-1 → v' j ≤ v' 0-1 →
    (∀ i, j < i → i ≤ 0 → b i = b' i) →
    (∀ i, j < i → i ≤ 0 → v i = v' i) → f b v = f b' v'

theorem stateForm_windowLocal {F : State G ℝ} [TopologicalSpace G] (hF : UniformChartTest F) :
    WindowLocal (stateForm (D:=D) S.σ F) := by
  intro b b' v w j hb hb' hv hw hj h₀ h₀' hl ht
  have he := hF.earlyTailLocal (testHistory S.σ b) (testHistory S.σ b') 1 1 v w j hv hw hj h₀ h₀' (fun i hi hi' => by
    rw [testHistory_b S.σ hb,testHistory_b S.σ hb']
    simp only [oldLift,min_eq_left hi',_root_.inv_one,one_mul,hl i hi hi']) ht
  unfold stateForm
  rw [he]

def TranslatedOnOpenCuts (f : Form X D) : Prop :=
  ∀ L v, FiniteJumps L → OpenCuts v → ∀ t, f L (translate v t) = f L v

theorem openCuts_translate {v : ℤ → ℝ} (hv : OpenCuts v) (t : ℝ) :
    OpenCuts (translate v t) := by
  refine ⟨fun i j hij => by change v i+t < v j+t; linarith [hv.strict hij],?_⟩
  obtain ⟨j,hj⟩ := hv.past
  refine ⟨j,?_⟩
  change v j+t < v 0+t-1
  linarith

theorem residual_integrand_translate (kind : ResidualKind) (m : ℕ) {f : Form X D}
    (hf : TranslatedOnOpenCuts f) {b : ℤ → X} (hb : FiniteJumps b)
    (g : Fin (m+1) → Gh) {w : ℤ → ℝ} (hw : OpenCuts w) (t : ℝ) :
    S.integrand m (residualCoeffForm S kind m) f b g (translate w t) =
      S.integrand m (residualCoeffForm S kind m) f b g w := by
  have hL := jumps_ext S hb g
  have hC : residualCoeffForm S kind m (S.ext b g) (translate w t) = residualCoeffForm S kind m (S.ext b g) w := by
    rw [S.residualCoeffForm_eq_core kind m hL (openCuts_translate hw t),S.residualCoeffForm_eq_core kind m hL hw]
    cases kind
    · exact R_translate S.C (tame_lift S hL) w t 0 m
    · exact S_translate S.C (tame_lift S hL) w t 0 m
  have hp : (translate w t ∘ Reidx.shift (m:ℤ)) = translate (w ∘ Reidx.shift (m:ℤ)) t := rfl
  simp only [Setting.integrand,Setting.transport,hC,S.C.translate_z (tame_lift S hL),pull,hp,
    hf _ _ (jumps_col S hb g) (openCuts_shift hw m (by omega)) t]

theorem residual_term_translate (kind : ResidualKind) (m : ℕ) {f : Form X D}
    (hf : TranslatedOnOpenCuts f) (hfPast : ∀ L v w, (∀ i ≤ (0:ℤ), v i = w i) → f L v = f L w) :
    TranslatedOnOpenCuts (oldPart (S.T m 9 (residualCoeffForm S kind m) f)) := by
  intro b v hb hv t
  ext I
  by_cases hI : ∀ i ∈ I, i ≤ 0
  · rw [oldPart_eq _ _ _ _ hI,oldPart_eq _ _ _ _ hI]
    change (∫ᵛ g, simplex ((translate v t) 0+9) m (S.integrand m (residualCoeffForm S kind m) f b g) (translate v t) I
      ∂[rowMul; S.W.P (m+1)]) = ∫ᵛ g, simplex (v 0+9) m (S.integrand m (residualCoeffForm S kind m) f b g) v I
      ∂[rowMul; S.W.P (m+1)]
    apply VectorMeasure.integral_congr_ae
    refine ae_of_all _ fun g => ?_
    let F := S.integrand m (residualCoeffForm S kind m) f b g
    change (-1:ℤ)^(m*I.card) • simplexRaw (v 0+t+9) m F (translate v t) I =
      (-1:ℤ)^(m*I.card) • simplexRaw (v 0+9) m F v I
    rw [show v 0+t+9 = (v 0+9)+t by ring,simplexRaw_translate_fixed]
    congr 1
    refine simplexRaw_congr_strict (by linarith) hI m _ _ fun w K hw hs _ _ => ?_
    have ht := openCuts_tailFix_chain hv hw hs
    have hEq : ∀ i ≤ (m:ℤ), w i = tailFix m w i := fun i hi => (ite_eq_left hi).symm
    have hEq' : ∀ i ≤ (m:ℤ), translate w t i = translate (tailFix m w) t i := fun i hi => by
      change w i+t = tailFix m w i+t
      rw [hEq i hi]
    exact congrArg (fun a : Gr D => a K)
      ((S.residual_integrand_low kind m hb g hfPast _ _ hEq').trans
        ((S.residual_integrand_translate kind m hf hb g ht t).trans
          (S.residual_integrand_low kind m hb g hfPast _ _ hEq).symm))
  · exact (ite_eq_right hI).trans (ite_eq_right hI).symm

theorem residualCore_windowLocal (kind : ResidualKind) (m : ℕ)
    {L L' : ℤ → X} (hL : FiniteJumps L) (hL' : FiniteJumps L')
    {w w' : ℤ → ℝ} (hw : OpenCuts w) (hw' : OpenCuts w') {j : ℤ}
    (h0 : w j ≤ w 0-1) (h0' : w' j ≤ w' 0-1)
    (hLab : ∀ i, j < i → i ≤ m → L i = L' i)
    (hTime : ∀ i, j < i → w i = w' i) :
    residualCore S.C kind (b:=S.lift L) w m = residualCore S.C kind (b:=S.lift L') w' m ∧
      S.C.z (S.lift L) 0 m w = S.C.z (S.lift L') 0 m w' := by
  have ht := tame_lift S hL
  have ht' := tame_lift S hL'
  have hc := earlySameCuts (m:=(m:ℤ)) S.C hw ht ht' (show w j < w 0-7/8 by linarith)
    (fun i hi hm => congrArg S.σ (hLab i hi (by omega)))
  have hc' := earlySameCuts_clocks (m:=(m:ℤ)) S.C ht' hw hw'
    (show w j < w 0-7/8 by linarith) (show w' j < w' 0-7/8 by linarith) hTime
  refine ⟨?_,congrArg Real.exp ((hc.logZ 0 m le_rfl (by omega) le_rfl).trans (hc'.logZ 0 m le_rfl (by omega) le_rfl))⟩
  cases kind
  · exact (hc.R_eq ht ht' m le_rfl (by omega)).trans (hc'.R_eq ht' ht' m le_rfl (by omega))
  · exact (hc.S_eq ht ht' m le_rfl (by omega)).trans (hc'.S_eq ht' ht' m le_rfl (by omega))

theorem residual_integrand_windowLocal (kind : ResidualKind) (m : ℕ) {f : Form X D}
    (hf : WindowLocal f) {b b' : ℤ → X} (hb : FiniteJumps b) (hb' : FiniteJumps b')
    (g : Fin (m+1) → Gh) {w w' : ℤ → ℝ} (hw : OpenCuts w) (hw' : OpenCuts w') {j : ℤ}
    (hj : j < 0) (h0 : w j ≤ w 0-1) (h0' : w' j ≤ w' 0-1)
    (hLab : ∀ i, j < i → i ≤ 0 → b i = b' i)
    (hTime : ∀ i, j < i → w i = w' i) :
    S.integrand m (residualCoeffForm S kind m) f b g w =
      S.integrand m (residualCoeffForm S kind m) f b' g w' := by
  have hL := jumps_ext S hb g
  have hL' := jumps_ext S hb' g
  have hExt (i : ℤ) (hi : j < i) (hm : i ≤ m) : S.ext b g i = S.ext b' g i := by
    by_cases h : i ≤ 0
    · simp only [ext_nonpos S b g h,ext_nonpos S b' g h,hLab i hi h]
    · simp only [Setting.ext,extLabels,ite_eq_right h]
  have hC := S.residualCore_windowLocal kind m hL hL' hw hw' h0 h0' hExt hTime
  have hF := hf (S.col b g) (S.col b' g) (w ∘ Reidx.shift m) (w' ∘ Reidx.shift m) (j-m)
    (jumps_col S hb g) (jumps_col S hb' g) (openCuts_shift hw m (by omega)) (openCuts_shift hw' m (by omega))
    (by omega) (by change w (j-m+m) ≤ w (0+m)-1; rw [sub_add_cancel,zero_add]; linarith [hw.strict.monotone (show (0:ℤ) ≤ m by omega)])
    (by change w' (j-m+m) ≤ w' (0+m)-1; rw [sub_add_cancel,zero_add]; linarith [hw'.strict.monotone (show (0:ℤ) ≤ m by omega)])
    (fun i hi h => by simp only [Setting.col,hExt (i+m) (by omega) (by omega)])
    (fun i hi h => hTime (i+m) (by omega))
  simp only [Setting.integrand,Setting.transport,S.residualCoeffForm_eq_core kind m hL hw,
    S.residualCoeffForm_eq_core kind m hL' hw',hC.1,hC.2,pull,hF]

theorem residual_term_windowLocal (kind : ResidualKind) (m : ℕ) {f : Form X D}
    (hf : WindowLocal f) (hfPast : ∀ L v w, (∀ i ≤ (0:ℤ), v i = w i) → f L v = f L w) :
    WindowLocal (oldPart (S.T m 9 (residualCoeffForm S kind m) f)) := by
  intro b b' v v' j hb hb' hv hv' hj h0 h0' hLab hTime
  have hNow : v' 0 = v 0 := (hTime 0 hj le_rfl).symm
  ext I
  by_cases hI : ∀ i ∈ I, i ≤ 0
  · rw [oldPart_eq _ _ _ _ hI,oldPart_eq _ _ _ _ hI]
    change (∫ᵛ g, simplex (v 0+9) m (S.integrand m (residualCoeffForm S kind m) f b g) v I
      ∂[rowMul; S.W.P (m+1)]) = ∫ᵛ g, simplex (v' 0+9) m (S.integrand m (residualCoeffForm S kind m) f b' g) v' I
      ∂[rowMul; S.W.P (m+1)]
    apply VectorMeasure.integral_congr_ae
    refine ae_of_all _ fun g => ?_
    let F := S.integrand m (residualCoeffForm S kind m) f b g
    let H := S.integrand m (residualCoeffForm S kind m) f b' g
    change (-1:ℤ)^(m*I.card) • simplexRaw (v 0+9) m F v I =
      (-1:ℤ)^(m*I.card) • simplexRaw (v' 0+9) m H v' I
    rw [hNow]
    congr 1
    refine simplexRaw_same_cuts (by linarith) hNow I I m _ _ fun w w' hw hw' hs hs' hB he => ?_
    have htl := openCuts_tailFix_chain hv hw hs
    have htl' := openCuts_tailFix_chain hv' hw' hs'
    have hEq : ∀ i ≤ (m:ℤ), w i = tailFix m w i := fun i hi => (ite_eq_left hi).symm
    have hEq' : ∀ i ≤ (m:ℤ), w' i = tailFix m w' i := fun i hi => (ite_eq_left hi).symm
    have h0w : tailFix m w j ≤ tailFix m w 0-1 := by
      rw [← hEq j (by omega),← hEq 0 (by omega),hw.1 j (Or.inl hj.le),hw.1 0 (Or.inl le_rfl)]
      exact h0
    have h0w' : tailFix m w' j ≤ tailFix m w' 0-1 := by
      rw [← hEq' j (by omega),← hEq' 0 (by omega),hw'.1 j (Or.inl hj.le),hw'.1 0 (Or.inl le_rfl)]
      exact h0'
    have ht (i : ℤ) (hi : j < i) : tailFix m w i = tailFix m w' i := by
      by_cases hm : i ≤ m
      · rw [← hEq i hm,← hEq' i hm]
        by_cases h : i ≤ 0
        · rw [hw.1 i (Or.inl h),hw'.1 i (Or.inl h),hTime i hi h]
        · exact (he i (by omega) hm).symm
      · simp only [tailFix,ite_eq_right hm,he m (by omega) le_rfl]
    rw [show F w = F (tailFix m w) from S.residual_integrand_low kind m hb g hfPast _ _ hEq,
      show H w' = H (tailFix m w') from S.residual_integrand_low kind m hb' g hfPast _ _ hEq']
    exact congrArg (fun a : Gr D => a (I ∪ future m)) (S.residual_integrand_windowLocal kind m hf hb hb' g htl htl' hj h0w h0w' hLab ht)
  · exact (ite_eq_right hI).trans (ite_eq_right hI).symm

theorem terminalClockLocal_of_windowLocal {f : Form X D} (hf : WindowLocal f) :
    S.TerminalClockLocal f := by
  intro b hb m g w hw hLong i hi
  let j : ℤ := i-m
  have hv0 : w i < w m-1 := by linarith [hw.strict hi]
  have hLm := jumps_col S hb g
  have hT : ∀ᶠ t in 𝓝 (w i), t < w m-1 := Iio_mem_nhds hv0
  filter_upwards [hw.perturb i,hT] with t ht hT'
  have hEq : (update w i t ∘ Reidx.shift (m:ℤ)) j = t := by
    change update w i t (i-m+m) = t
    rw [sub_add_cancel,update_self]
  have hEq₀ : (update w i t ∘ Reidx.shift (m:ℤ)) 0 = w m := by
    change update w i t (0+m) = w m
    rw [zero_add,update_of_ne (by omega)]
  have hW : f (S.col b g) (update w i t ∘ Reidx.shift (m:ℤ)) =
      f (S.col b g) (w ∘ Reidx.shift (m:ℤ)) :=
    hf _ _ _ _ j hLm hLm (openCuts_shift ht m (by omega)) (openCuts_shift hw m (by omega))
      (by dsimp [j]; omega) (by rw [hEq,hEq₀]; exact hT'.le) (by change w (i-m+m) ≤ w (0+m)-1; rw [sub_add_cancel,zero_add]; exact hv0.le)
      (fun _ _ _ => rfl) (fun k hk _ => by change update w i t (k+m) = w (k+m); rw [update_of_ne (by dsimp [j] at hk; omega)])
  change push (Reidx.shift (m:ℤ)) (f (S.col b g) (update w i t ∘ Reidx.shift (m:ℤ))) =
    push (Reidx.shift (m:ℤ)) (f (S.col b g) (w ∘ Reidx.shift (m:ℤ)))
  rw [hW]

end Bost.Index.Setting
