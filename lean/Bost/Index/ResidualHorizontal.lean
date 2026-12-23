module

public import Bost.Index.SimplexHorizontal
public import Bost.An.Ops.InteriorK

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
  Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem interior_integrand_horizontal (m : ℕ) (a : Form X ℝ) {f : Form X D}
    {b : ℤ → X} (g : Fin (m+1) → Gh) {w : ℤ → ℝ} {U : Finset ℤ}
    (ha : Gr.interior U (a (S.ext b g) w) = 0)
    (hf : Gr.interior (U.image (·-(m:ℤ))) (f (S.col b g) (w ∘ Reidx.shift m)) = 0) :
    Gr.interior U (S.integrand m a f b g w) = 0 := by
  simp only [Setting.integrand,interior_mul,Ops.Node.interior_map,Ops.Node.interior_smul,
    ha,smul_zero,map_zero,zero_mul,pull,interior_push_shift,hf,mul_zero,add_zero]

theorem interior_kernelR (C : Conn G) {b : ℤ → G} (hb : Tame b)
    (v : ℤ → ℝ) (m : ℕ) {U : Finset ℤ}
    (hJ : hb.toFinset ⊆ U) (hU : Finset.Icc 0 (m:ℤ) ⊆ U) :
    Gr.interior U (Kernel.R C b v m 0) = 0 := by
  have ht (i : ℤ) (hi : 0 ≤ i) (hm : i ≤ m) : i ∈ U :=
    hU (Finset.mem_Icc.mpr ⟨hi,hm⟩)
  have hw (n : ℕ) (l : ℤ) (hl : 0 ≤ l) (hm : l+n ≤ m) : Gr.interior U (Kernel.W C b v n l) = 0 :=
    interior_W C hb hJ v n l (fun i hi he => ht i (by omega) (by omega))
  have hd : Gr.interior U (dcut v 0 m) = 0 := by
    simp [dcut,Ops.Node.interior_smul,interior_dv,ht _ le_rfl (by omega),ht (m:ℤ) (by omega) le_rfl]
  rw [Kernel.R,map_neg,map_add,map_zsmul,interior_mul,hd,hw m 0 le_rfl (by omega),map_sum,
    Finset.sum_eq_zero]
  · simp
  · intro i hi
    have := Finset.mem_range.mp hi
    rw [map_zsmul,Ops.Node.interior_smul,interior_mul,hw i 0 le_rfl (by omega),
      hw (m-i) (0+i) (by omega) (by omega)]
    simp

omit [CompleteSpace D] in
theorem contraction_support_of_window {f : Form X D} (hf : HorizontalOnOpenCuts f)
    (hRecent : RecentOnOpenCuts f) (hDeg : ∀ L w I, (∃ i ∈ I, 0 < i) → f L w I = 0)
    {b : ℤ → X} (hb : FiniteJumps b) {w : ℤ → ℝ} (hw : OpenCuts w)
    {U : Finset ℤ} (hU : ∀ i, i ≤ 0 → w 0-1 < w i → i ∈ U) :
    Gr.interior U (f b w) = 0 := by
  apply interior_zero_of_supported _ (hf b w hb hw)
  intro I i hi hn
  by_cases h : 0 < i
  · exact hDeg b w I ⟨i,hi,h⟩
  · exact hRecent b w I hb hw i hi (le_of_not_gt (fun he => hn (hU i (by omega) he)))

theorem interior_integrand_window (m : ℕ) (a : Form X ℝ) {f : Form X D}
    (hf : HorizontalOnOpenCuts f) (hRecent : RecentOnOpenCuts f)
    (hDeg : ∀ L w I, (∃ i ∈ I, 0 < i) → f L w I = 0)
    {b : ℤ → X} (hb : FiniteJumps b) (g : Fin (m+1) → Gh) {w : ℤ → ℝ} (hw : OpenCuts w)
    (U : Finset ℤ) (hU : ∀ i, i ≤ 0 → w 0-1 < w i → i ∈ U)
    (ha : Gr.interior (U ∪ future m) (a (S.ext b g) w) = 0) :
    Gr.interior (U ∪ future m) (S.integrand m a f b g w) = 0 := by
  apply S.interior_integrand_horizontal m a g ha
  refine contraction_support_of_window hf hRecent hDeg (jumps_col S hb g)
    (openCuts_shift hw m (by omega)) ?_
  intro i hi h
  change w (0+(m:ℤ))-1 < w (i+m) at h
  rw [zero_add] at h
  refine Finset.mem_image.mpr ⟨i+m,?_,by omega⟩
  by_cases h₀ : i+m ≤ 0
  · exact Finset.mem_union_left _ (hU _ h₀ (lt_of_le_of_lt (by linarith [hw.strict.monotone (show (0:ℤ) ≤ m by omega)]) h))
  · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega,by omega⟩)

theorem residual_even_interior (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b)
    (g : Fin (m+1) → Gh) {w : ℤ → ℝ} (hw : OpenCuts w) {U : Finset ℤ}
    (hU : ∀ i : ℤ, i ≤ m → (0 ≤ i ∨ w 0-1 < w i) → i ∈ U) :
    Gr.interior U (residualCoeffForm S .even m (S.ext b g) w) = 0 := by
  let L := S.ext b g
  have hL := jumps_ext S hb g
  let ht := tame_lift S hL
  apply interior_zero_of_supported
  · intro I i hi hnot
    by_cases hm : i ≤ m
    · have h : w i ≤ w 0-1 := le_of_not_gt (fun e => hnot (hU i hm (Or.inr e)))
      exact S.residualCoeffForm_recent .even m hL hw hi h
    · rw [S.residualCoeffForm_eq_core .even m hL hw]
      apply (residualCore_based S.C .even ht m).zero w I i hi
      intro he
      rcases Finset.mem_union.mp he with he|he
      · exact hm (ext_jump_le S b g (ht.mem_toFinset.mp he))
      · exact hm (Finset.mem_Icc.mp he).2
  · filter_upwards [eventually_ge_atTop (ht.toFinset ∪ Finset.Icc 0 (m:ℤ))] with U' hU'
    rw [S.residualCoeffForm_eq_core .even m hL hw]
    exact interior_kernelR S.C ht w m
      (fun i hi => hU' (Finset.mem_union_left _ hi)) (fun i hi => hU' (Finset.mem_union_right _ hi))

theorem Wpart_interior (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b)
    (g : Fin (m+1) → Gh) {w : ℤ → ℝ} (hw : OpenCuts w) {U : Finset ℤ}
    (hU : ∀ i : ℤ, i ≤ m → (0 ≤ i ∨ w 0-1 < w i) → i ∈ U) :
    Gr.interior U ((Wpart S m) (S.ext b g) w) = 0 := by
  let L := S.ext b g
  let b' := S.lift L
  let ht := tame_lift S (jumps_ext S hb g)
  change Gr.interior U (chiT Kernel.cut m w • S.coeffW m L w) = 0
  rw [S.coeffW_zero_eq m L hw ht,Ops.Node.interior_smul]
  suffices Gr.interior U (Kernel.W S.C b' w m 0) = 0 by rw [this,smul_zero]
  apply interior_zero_of_supported
  · intro I i hi hnot
    by_cases hm : i ≤ m
    · have h : w i ≤ w 0-1 := le_of_not_gt (fun e => hnot (hU i hm (Or.inr e)))
      have hk : w (i+1-1) < w 0-7/8 := by rw [add_sub_cancel_right]; linarith
      let a := trimHistory (i+1) b'
      let ha := tame_trimHistory (k:=i+1) ht
      have hc := earlySameCuts (m:=(m:ℤ)) S.C hw ht ha hk
        (fun j hj _ => by simp [trimHistory,max_eq_left (by omega : i+1 ≤ j)])
      rw [hc.W_eq ht ha m (l:=0) le_rfl (by omega)]
      let V := ha.toFinset ∪ Finset.Icc 0 (m:ℤ)
      have hz : i ∉ V := by
        intro he
        rcases Finset.mem_union.mp he with he|he
        · exact (ha.mem_toFinset.mp he) (by simp [trimHistory])
        · have hneg := hw.strict.lt_iff_lt.mp (show w i < w 0 by linarith)
          exact hneg.not_ge (Finset.mem_Icc.mp he).1
      exact (Based.kernelW S.C (s:=V) (fun j hj => Finset.mem_union_left _ (ha.mem_toFinset.mpr hj)) ha m 0
        (fun j hj h' => Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hj,by omega⟩))).zero w I i hi hz
    · let V := ht.toFinset ∪ Finset.Icc 0 (m:ℤ)
      have hz : i ∉ V := by
        intro he
        rcases Finset.mem_union.mp he with he|he
        · exact hm (ext_jump_le S b g (ht.mem_toFinset.mp he))
        · exact hm (Finset.mem_Icc.mp he).2
      exact (Based.kernelW S.C (s:=V) (fun j hj => Finset.mem_union_left _ (ht.mem_toFinset.mpr hj)) ht m 0
        (fun j hj h' => Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hj,by omega⟩))).zero w I i hi hz
  · exact (basic_W S.C ht m 0).horizontal.mono fun W hW => hW w

theorem T_horizontalOnOpenCuts (m : ℕ) (a : Form X ℝ) {f : Form X D}
    (hf : HorizontalOnOpenCuts f) (hRecent : RecentOnOpenCuts f)
    (hDeg : ∀ L w I, (∃ i ∈ I, 0 < i) → f L w I = 0)
    (hA : ∀ b, FiniteJumps b → ∀ g : Fin (m+1) → Gh, ∀ w, OpenCuts w →
      ∀ U : Finset ℤ, (∀ i : ℤ, i ≤ m → (0 ≤ i ∨ w 0-1 < w i) → i ∈ U) →
        Gr.interior U (a (S.ext b g) w) = 0)
    (hLow : ∀ b, FiniteJumps b → ∀ g : Fin (m+1) → Gh, LowEq m (S.integrand m a f b g))
    (hSmooth : ∀ b, FiniteJumps b → ∀ g : Fin (m+1) → Gh, GCD 0 (S.integrand m a f b g))
    (hInt : ∀ b, FiniteJumps b → ∀ v, OpenCuts v → ∀ I, (S.W.P (m+1)).Integrable
      (fun g => simplex (v 0+9) m (S.integrand m a f b g) v I)) :
    HorizontalOnOpenCuts (oldPart (S.T m 9 a f)) := by
  intro b v hb hv
  obtain ⟨j,hj⟩ := hv.past
  filter_upwards [eventually_ge_atTop (Finset.Icc j 0)] with V hV
  let U := V.filter (· ≤ 0)
  have hU (i : ℤ) (hi : i ∈ U) : i ≤ 0 := (Finset.mem_filter.mp hi).2
  have hWin (i : ℤ) (hi : i ≤ 0) (h : v 0-1 < v i) : i ∈ U :=
    Finset.mem_filter.mpr ⟨hV (Finset.mem_Icc.mpr ⟨(hv.strict.lt_iff_lt.mp (hj.trans h)).le,hi⟩),hi⟩
  have hFilter : Gr.interior V (oldPart (S.T m 9 a f) b v) =
      Gr.interior U (oldPart (S.T m 9 a f) b v) := by
    simp only [Gr.interior_apply]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
    ext I
    by_cases h : i ∈ I
    · simp only [ins_apply,ite_eq_left h,Gr.zero_apply]
    · rw [ins_apply,ite_eq_right h]
      suffices oldPart (S.T m 9 a f) b v (insert i I) = 0 by rw [this,smul_zero,Gr.zero_apply]
      exact ite_eq_right (fun hI => hnot (Finset.mem_filter.mpr ⟨hi,hI i (Finset.mem_insert_self _ _)⟩))
  rw [hFilter,interior_oldPart hU,S.T_interior m 9 a f b v U hU (hSmooth b hb) (hInt b hb v hv)]
  ext I
  by_cases hI : ∀ i ∈ I, i ≤ 0
  · change (if ∀ i ∈ I, i ≤ (0:ℤ) then _ else 0) = 0
    rw [ite_eq_left hI]
    rw [← (VectorMeasure.integral_zero (μ := S.W.P (m+1)) (B := rowMul) : _ = (0:D))]
    apply VectorMeasure.integral_congr_ae
    refine ae_of_all _ fun g => ?_
    let F := fun w => Gr.interior (U ∪ future m) (S.integrand m a f b g w)
    change (-1:ℤ)^m • ((-1:ℤ)^(m*I.card) • simplexRaw (v 0+9) m F v I) = 0
    have he : simplexRaw (v 0+9) m F v I = simplexRaw (v 0+9) m (fun _ => 0) v I := by
      refine simplexRaw_congr_strict (by linarith) hI m _ _ fun w K hw hs _ _ => ?_
      have ht := openCuts_tailFix_chain hv hw hs
      have hEq : ∀ i ≤ (m:ℤ), w i = tailFix m w i := fun i hi => (ite_eq_left hi).symm
      have hWin' (i : ℤ) (hi : i ≤ 0) (h : tailFix m w 0-1 < tailFix m w i) : i ∈ U :=
        hWin i hi (by simpa only [← hEq i (by omega),← hEq 0 (by omega), hw.1 i (Or.inl hi),hw.1 0 (Or.inl le_rfl)] using h)
      have hBound (i : ℤ) (hi : i ≤ m) (ho : 0 ≤ i ∨ tailFix m w 0-1 < tailFix m w i) : i ∈ U ∪ future m := by
        rcases lt_or_ge 0 i with hp|hn
        · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨hp,hi⟩)
        · rcases ho with he|he
          · exact Finset.mem_union_left _ (hWin' _ hn (by rw [le_antisymm hn he]; linarith))
          · exact Finset.mem_union_left _ (hWin' _ hn he)
      rw [show F w = F (tailFix m w) from congrArg (Gr.interior (U ∪ future m)) (hLow b hb g _ _ hEq),
        show F (tailFix m w) = 0 from S.interior_integrand_window m a hf hRecent hDeg hb g ht U hWin' (hA b hb g _ ht _ hBound)]
    rw [he, show simplexRaw (v 0+9) m (fun _ => (0:Gr D)) v = 0 from simplexRaw_eq_zero _ _ _ (fun _ _ _ => rfl) v,
      Gr.zero_apply,smul_zero,smul_zero]
  · exact ite_eq_right hI

theorem residual_even_horizontal (m : ℕ) {f : Form X D}
    (hf : HorizontalOnOpenCuts f) (hRecent : RecentOnOpenCuts f)
    (hDeg : ∀ L w I, (∃ i ∈ I, 0 < i) → f L w I = 0)
    (hPast : ∀ L v w, (∀ i ≤ (0:ℤ), v i = w i) → f L v = f L w)
    (hF : ∀ L, FiniteJumps L → GCD 0 (f L))
    (hInt : ∀ b, FiniteJumps b → ∀ v, OpenCuts v → ∀ I, (S.W.P (m+1)).Integrable
      (fun g => simplex (v 0+9) m (S.integrand m (residualCoeffForm S .even m) f b g) v I)) :
    HorizontalOnOpenCuts (oldPart (S.T m 9 (residualCoeffForm S .even m) f)) := by
  refine S.T_horizontalOnOpenCuts m _ hf hRecent hDeg (fun b hb g w hw U hU =>
    S.residual_even_interior m hb g hw hU) (fun b hb g => S.residual_integrand_low .even m hb g hPast) ?_ hInt
  intro b hb g
  rw [integrand_eq]
  exact gcd_igr S m (jumps_ext S hb g) (gcd0_residualCoeffForm S .even m (jumps_ext S hb g))
    (hF _ (jumps_col S hb g))

theorem Wpart_horizontal (m : ℕ) {f : Form X D}
    (hf : HorizontalOnOpenCuts f) (hRecent : RecentOnOpenCuts f)
    (hDeg : ∀ L w I, (∃ i ∈ I, 0 < i) → f L w I = 0)
    (hPast : ∀ L v w, (∀ i ≤ (0:ℤ), v i = w i) → f L v = f L w)
    (hF : ∀ L, FiniteJumps L → GCD 0 (f L))
    (hInt : ∀ b, FiniteJumps b → ∀ v, OpenCuts v → ∀ I, (S.W.P (m+1)).Integrable
      (fun g => simplex (v 0+9) m (S.integrand m (Wpart S m) f b g) v I)) :
    HorizontalOnOpenCuts (oldPart (S.T m 9 (Wpart S m) f)) := by
  refine S.T_horizontalOnOpenCuts m _ hf hRecent hDeg (fun b hb g w hw U hU =>
    S.Wpart_interior m hb g hw hU) ?_ ?_ hInt
  · intro b hb g v w h
    have hz := z_past S b g h
    have he := ev_time_past S (Setting.w_homog m) (jumps_ext S hb g) h
    have hcut : chiT Kernel.cut m v = chiT Kernel.cut m w := by simp only [chiT,h _ le_rfl,h 0 (by omega)]
    have hp : f (S.col b g) (v ∘ Reidx.shift m) = f (S.col b g) (w ∘ Reidx.shift m) :=
      hPast _ _ _ fun i hi => h (i+m) (by omega)
    simp only [integrand,transport,Wpart,cut,coeffW,hz,he,hcut,pull,hp]
  · intro b hb g
    rw [integrand_eq]
    exact gcd_igr S m (jumps_ext S hb g) ((gcd1_cut_ev S cutoff_cut m (Ser.w m) (jumps_ext S hb g)).of_le (by simp))
      (hF _ (jumps_col S hb g))

end Bost.Index.Setting
