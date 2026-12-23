module

public import Bost.Index.WindowLocal

@[expose] public section

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Classical

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.Index.Concat Bost.LocallyCompact

theorem slide_notMem (U : Finset ℤ) (v : ℤ → ℝ) (t : ℝ) {i : ℤ} (hi : i ∉ U) :
    slide U v t i = v i := by simp [slide,updateFinset,hi]

theorem slide_zero (U : Finset ℤ) (v : ℤ → ℝ) : slide U v 0 = v := by
  funext i
  by_cases hi : i ∈ U
  · rw [slide_mem v 0 hi,add_zero]
  · exact slide_notMem U v 0 hi

theorem openCuts_slide_eventually {v : ℤ → ℝ} (hv : OpenCuts v) (U : Finset ℤ) :
    ∀ᶠ t in 𝓝 (0:ℝ), OpenCuts (slide U v t) := by
  have hc (i : ℤ) : Continuous (fun t => slide U v t i) := by
    by_cases hi : i ∈ U
    · rw [show (fun t => slide U v t i) = fun t => v i+t from funext fun t => slide_mem v t hi]
      fun_prop
    · simp only [slide_notMem U v _ hi]
      exact continuous_const
  have hStep (i : ℤ) : ∀ᶠ t in 𝓝 (0:ℝ), slide U v t i < slide U v t (i+1) :=
    (isOpen_lt (hc i) (hc (i+1))).eventually_mem (by simpa only [Set.mem_ofPred_eq,slide_zero] using hv.strict (show i < i+1 by omega))
  obtain ⟨j,hj⟩ := hv.past
  have hPast : ∀ᶠ t in 𝓝 (0:ℝ), slide U v t j < slide U v t 0-1 :=
    (isOpen_lt (hc j) ((hc 0).sub continuous_const)).eventually_mem (by simpa only [Set.mem_ofPred_eq,Pi.sub_apply,slide_zero] using hj)
  let V := U ∪ U.image (·-1)
  have hFin := (V.eventually_all).mpr fun i _ => hStep i
  filter_upwards [hFin,hPast] with t ht hJ
  refine ⟨strictMono_int_of_lt_succ (fun i => ?_),⟨j,hJ⟩⟩
  by_cases hi : i ∈ V
  · exact ht i hi
  · have hi₀ : i ∉ U := fun h => hi (Finset.mem_union_left _ h)
    have hi₁ : i+1 ∉ U := fun h => hi (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i+1,h,by omega⟩))
    rw [slide_notMem U v t hi₀,slide_notMem U v t hi₁]
    exact hv.strict (by omega)

end Bost.Index

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.Index.Concat Bost.LocallyCompact
  Bost.LocallyCompact.VectorKernelSampling

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

omit [CompleteSpace D] in
theorem d_interior_window {f : Form X D} (hf : HorizontalOnOpenCuts f) (hRecent : RecentOnOpenCuts f)
    (hLoc : WindowLocal f) (hTrans : TranslatedOnOpenCuts f)
    (hDeg : ∀ L w I, (∃ i ∈ I, 0 < i) → f L w I = 0)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v)
    (hF : GCD 1 (f b)) {j : ℤ} (hj : v j < v 0-1) {U : Finset ℤ}
    (hU : Finset.Icc j 0 ⊆ U) :
    Gr.interior U (d (f b) v) = 0 := by
  have hj₀ := hv.strict.lt_iff_lt.mp (show v j < v 0 by linarith)
  have hCon {w : ℤ → ℝ} (hw : OpenCuts w) (h : w j < w 0-1) : Gr.interior U (f b w) = 0 :=
    contraction_support_of_window hf hRecent hDeg hb hw (fun i hi hh =>
      hU (Finset.mem_Icc.mpr ⟨(hw.strict.lt_iff_lt.mp (h.trans hh)).le,hi⟩))
  have hd : d (fun w => Gr.interior U (f b w)) v = 0 := by
    ext I
    rw [d_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hc (k : ℤ) : Continuous fun t => update v i t k := by
      by_cases H : k = i <;> simp [H] <;> fun_prop
    have hNear : ∀ᶠ t in 𝓝 (v i), update v i t j < update v i t 0-1 :=
      (isOpen_lt (hc j) ((hc 0).sub continuous_const)).eventually_mem (by simpa only [Set.mem_ofPred_eq,Pi.sub_apply,update_eq_self] using hj)
    have he : (fun t => Gr.interior U (f b (update v i t)) (I.erase i)) =ᶠ[𝓝 (v i)] fun _ => 0 := by
      filter_upwards [hv.perturb i,hNear] with t ht hJ
      rw [hCon ht hJ,Gr.zero_apply]
    rw [pd,he.deriv_eq,deriv_const,smul_zero]
  have hslide : (fun t => f b (slide U v t)) =ᶠ[𝓝 (0:ℝ)] fun _ => f b v := by
    filter_upwards [openCuts_slide_eventually hv U] with t ht
    have hclock (i : ℤ) (hi : j ≤ i) (hi₀ : i ≤ 0) : slide U v t i = translate v t i :=
      slide_mem v t (hU (Finset.mem_Icc.mpr ⟨hi,hi₀⟩))
    have hJ : slide U v t j ≤ slide U v t 0-1 := by
      rw [hclock j le_rfl hj₀.le,hclock 0 hj₀.le le_rfl]
      change v j+t ≤ v 0+t-1
      linarith
    have hJ' : translate v t j ≤ translate v t 0-1 := by change v j+t ≤ v 0+t-1; linarith
    exact (hLoc b b _ _ j hb hb ht (openCuts_translate hv t) hj₀ hJ hJ'
      (fun _ _ _ => rfl) (fun i hi hi' => hclock i hi.le hi')).trans (hTrans b v hb hv t)
  have hCard := cartan hF U v
  rw [hd,add_zero] at hCard
  rw [hCard]
  ext I
  simp only [Gr.sum_apply,gpd_apply,Gr.zero_apply]
  have he := sum_pd (hF I) U v
  have heq : (fun t => f b (slide U v t) I) =ᶠ[𝓝 (0:ℝ)] fun _ => f b v I :=
    hslide.mono fun t ht => congrArg (fun a : Gr D => a I) ht
  rw [← he.deriv,heq.deriv_eq,deriv_const]

theorem covPast_interior_window {f : Form X D} (hf : HorizontalOnOpenCuts f) (hRecent : RecentOnOpenCuts f)
    (hLoc : WindowLocal f) (hTrans : TranslatedOnOpenCuts f)
    (hDeg : ∀ L w I, (∃ i ∈ I, 0 < i) → f L w I = 0)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v)
    (hF : GCD 1 (f b)) {j : ℤ} (hj : v j < v 0-1) {U : Finset ℤ}
    (hU : Finset.Icc j 0 ⊆ U) :
    Gr.interior U (S.covPast f b v) = 0 := by
  let L := S.lift (trunc 0 b)
  have hL := tame_lift S (jumps_trunc hb 0)
  have hj₀ := hv.strict.lt_iff_lt.mp (show v j < v 0 by linarith)
  have hConn : Gr.interior U (S.C.form L 0 v) = 0 := by
    apply interior_zero_of_supported
    · intro I i hi hn
      by_cases hCard : I.card = 1
      · obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hCard
        have e : i = r := Finset.mem_singleton.mp (hr ▸ hi)
        subst r
        rw [hr,Conn.form,oneForm_singleton]
        have hi₀ : i ≠ 0 := fun e => hn (e.symm ▸ hU (Finset.mem_Icc.mpr ⟨hj₀.le,le_rfl⟩))
        have hA : S.C.a v L (v 0) i = 0 := by
          by_cases h : 0 ≤ i
          · apply S.C.jump
            simp [L,Setting.lift,trunc,min_eq_right h,min_eq_right (by omega : (0:ℤ) ≤ i+1)]
          · have hi' : i < j := by by_contra! he; exact hn (hU (Finset.mem_Icc.mpr ⟨he,by omega⟩))
            apply S.C.window _ _ _ _ hL hv.strict.monotone
            intro he
            linarith [he.1,hv.strict.monotone hi'.le]
        simp [Conn.endpoint,hA,Ne.symm hi₀]
      · exact oneForm_of_card_ne _ hCard
    · exact (S.C.basic_form hL 0).horizontal.mono fun V hV => hV v
  have hConn' : Gr.interior U (S.C.liftForm D L 0 v) = 0 := by
    rw [Conn.liftForm,Node.interior_map,hConn,map_zero]
  have hF' : Gr.interior U (f b v) = 0 :=
    contraction_support_of_window hf hRecent hDeg hb hv (fun i hi hh =>
      hU (Finset.mem_Icc.mpr ⟨(hv.strict.lt_iff_lt.mp (hj.trans hh)).le,hi⟩))
  unfold covPast cov
  rw [map_add,d_interior_window hf hRecent hLoc hTrans hDeg hb hv hF hj hU,interior_mul]
  change 0 + (Gr.interior U (S.C.liftForm D L 0 v) * f b v +
      bar (S.C.liftForm D L 0 v) * Gr.interior U (f b v)) = 0
  rw [hConn',hF',zero_mul,mul_zero,add_zero,add_zero]

theorem D_horizontal (f : Form X D)
    (hf : HorizontalOnOpenCuts f) (hRecent : RecentOnOpenCuts f)
    (hLoc : WindowLocal f) (hTrans : TranslatedOnOpenCuts f)
    (hDeg : ∀ L w I, (∃ i ∈ I, 0 < i) → f L w I = 0)
    (hF : ∀ b, FiniteJumps b → GCD 1 (f b))
    (hInt : ∀ b, FiniteJumps b → ∀ v, OpenCuts v → ∀ I, (S.W.P 1).Integrable
      (fun g => S.integrand 0 1 (S.covPast f) b g v I)) :
    HorizontalOnOpenCuts (oldPart (S.D f)) := by
  intro b v hb hv
  obtain ⟨j,hj⟩ := hv.past
  filter_upwards [eventually_ge_atTop (Finset.Icc j 0)] with V hV
  let U := V.filter (· ≤ 0)
  have hU (i : ℤ) (hi : i ∈ U) : i ≤ 0 := (Finset.mem_filter.mp hi).2
  have hU' : Finset.Icc j 0 ⊆ U := fun i hi => Finset.mem_filter.mpr ⟨hV hi,(Finset.mem_Icc.mp hi).2⟩
  have hFilter : Gr.interior V (oldPart (S.D f) b v) = Gr.interior U (oldPart (S.D f) b v) := by
    simp only [Gr.interior_apply]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn => ?_
    ext I
    by_cases hh : i ∈ I
    · simp only [ins_apply,ite_eq_left hh,Gr.zero_apply]
    · rw [ins_apply,ite_eq_right hh]
      suffices oldPart (S.D f) b v (insert i I) = 0 by rw [this,smul_zero,Gr.zero_apply]
      exact ite_eq_right (fun hI => hn (Finset.mem_filter.mpr ⟨hi,hI i (Finset.mem_insert_self _ _)⟩))
  rw [hFilter,interior_oldPart hU,S.D_eq_P_covPast,Setting.P,Setting.T]
  rw [show (fun g : Fin 1 → Gh => simplex (v 0+0) 0 (S.integrand 0 1 (S.covPast f) b g) v) =
      fun g => S.integrand 0 1 (S.covPast f) b g v from funext fun g => by ext I; simp [simplex,simplexRaw],Increments.vint]
  change (⟨fun I => if ∀ i ∈ I, i ≤ (0:ℤ) then Gr.interior U
    (⟨fun J => ∫ᵛ g, S.integrand 0 1 (S.covPast f) b g v J ∂[rowMul; S.W.P 1]⟩ : Gr D) I else 0⟩ : Gr D) = 0
  rw [interior_vectorIntegral _ _ _ (hInt b hb v hv)]
  ext I
  by_cases hI : ∀ i ∈ I, i ≤ 0
  · simp only [ite_eq_left hI,Gr.zero_apply]
    rw [← (VectorMeasure.integral_zero (μ := S.W.P 1) (B := rowMul) : _ = (0:D))]
    apply VectorMeasure.integral_congr_ae
    refine ae_of_all _ fun g => ?_
    have hC := S.covPast_interior_window hf hRecent hLoc hTrans hDeg (jumps_col S hb g) hv
      (hF _ (jumps_col S hb g)) hj hU'
    have he : S.integrand 0 1 (S.covPast f) b g v = S.covPast f (S.col b g) v := by
      simp only [Setting.integrand,Setting.transport_zero,one_smul,Pi.one_apply,map_one,one_mul,pull_shift_zero, Nat.cast_zero]
    change Gr.interior U (S.integrand 0 1 (S.covPast f) b g v) I = 0
    rw [he,hC,Gr.zero_apply]
  · simp only [ite_eq_right hI,Gr.zero_apply]

end Bost.Index.Setting
