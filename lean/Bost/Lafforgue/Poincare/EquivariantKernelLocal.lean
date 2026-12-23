module

public import Bost.Lafforgue.Poincare.EquivariantKOp

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem schP_local_bound {ρ R : ℝ} (hR : ρ+Real.sqrt 2 ≤ R) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ x c : V, C.dist x c ≤ ρ → ∀ F : V → ℝ≥0∞, ∀ M : ℝ≥0∞,
      (∀ z ∈ C.schBall c R, F z ≤ M) → ∀ y ∈ C.schBall c R, C.schP x F y ≤ D*M := by
  obtain ⟨Ct,hCt,hCtb⟩ := C.sch_tauW_le
  let κ := ENNReal.ofReal Ct * ENNReal.ofReal (2*R)
  let D := κ * C.vol (Metric.closedBall (0:V) R)
  refine ⟨D,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (C.sch_vol_closedBall_ne_top R),fun x c hx F M hF y hy => ?_⟩
  have hI (z : V) : (C.schBall c R).indicator F z ≤ M := by
    by_cases hz : z ∈ C.schBall c R
    · rw [indicator_of_mem hz]; exact hF z hz
    · rw [indicator_of_notMem hz]; exact zero_le
  calc C.schP x F y = C.schPSet (Ioc (0:ℝ) 1) x F y := rfl
    _ ≤ κ * ∫⁻ u in C.schBall c R, ∫⁻ t in Ioc (0:ℝ) 1, (C.schBall c R).indicator F (C.geod u t y) ∂volume ∂C.vol :=
      C.schPSet_le_ball measurableSet_Ioc Subset.rfl hCtb hx hR F y hy
    _ ≤ κ * ∫⁻ _u in C.schBall c R, ∫⁻ _t in Ioc (0:ℝ) 1, M ∂volume ∂C.vol :=
      mul_le_mul_right (lintegral_mono fun u => lintegral_mono fun t => hI _) _
    _ = D*M := by rw [setLIntegral_const, setLIntegral_const,Real.volume_Ioc,C.sch_vol_ball]; simp [D]; ring

theorem chainFrom_local_bound (j : ℕ) {ρ R : ℝ} (hR : ρ+Real.sqrt 2 ≤ R) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ (H : V → TForm V) (c : V) (M : ℝ≥0∞),
      (∀ x, C.dist x c ≤ ρ → ∀ y ∈ C.schBall c R, C.schNrm (H x) y ≤ M) →
      ∀ xs : Fin (j+1) → V, (∀ i, C.dist (xs i) c ≤ ρ) → ∀ y ∈ C.schBall c R,
      C.schNrm (C.chainFrom H j xs) y ≤ D*M := by
  induction j with
  | zero => exact ⟨1,ENNReal.one_ne_top,fun H c M hH xs hxs y hy => by simpa only [one_mul,chainFrom] using hH (xs 0) (hxs 0) y hy⟩
  | succ j ih =>
    obtain ⟨A,hA,hAb⟩ := C.schP_local_bound hR
    obtain ⟨B,hB,hBb⟩ := ih
    let N : ℝ≥0∞ := (Module.finrank ℝ V+1 : ℝ≥0∞)
    refine ⟨N*A*B,ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp [N]) hA) hB,
      fun H c M hH xs hxs y hy => ?_⟩
    calc C.schNrm (C.chainFrom H (j+1) xs) y ≤ N*C.schP (xs (Fin.last (j+1))) (C.schNrm (C.chainFrom H j (Fin.init xs))) y :=
      C.sch_nrm_avgHom _ _ _
      _ ≤ N*(A*(B*M)) := mul_le_mul_right (hAb _ c (hxs _) _ _
        (hBb H c M hH (Fin.init xs) (fun i => hxs i.castSucc)) y hy) _
      _ = _ := by ring

theorem KlocFrom_local_bound (R : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ H : V → TForm V, ∀ M : ℝ≥0∞,
      (∀ x, ‖x‖ ≤ R+Real.sqrt 2 → ∀ y, ‖y‖ ≤ R+2*Real.sqrt 2 → C.schNrm (H x) y ≤ M) →
      ∀ y, ‖y‖ ≤ R → ‖C.frmT (C.KlocFrom H) y‖ₑ ≤ D*M := by
  choose B hB hBb using fun j => C.chainFrom_local_bound j (ρ := R+Real.sqrt 2) (R := R+2*Real.sqrt 2) (by ring_nf; exact le_rfl)
  obtain ⟨K,hK,hKb⟩ := C.schNrm_termKFrom
  obtain ⟨A,hA,hAb⟩ := C.sch_enorm_frmT
  let W := C.vol (Metric.closedBall (0:V) (Real.sqrt 2))
  have hW : W ≠ ∞ := C.sch_vol_closedBall_ne_top _
  let Cj := fun j : ℕ => K^(j+1)*B j*W^(j+1)
  have hCj (j : ℕ) : Cj j ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hK) (hB j)) (ENNReal.pow_ne_top hW)
  let N := (Module.finrank ℝ V+1 : ℝ≥0∞)
  let D := A*N*∑ j ∈ Finset.range (Module.finrank ℝ V+1), Cj j
  refine ⟨D,ENNReal.mul_ne_top (ENNReal.mul_ne_top hA (by simp [N])) (ENNReal.sum_ne_top.2 fun j _ => hCj j),fun H M hH y hy => ?_⟩
  have hterm (j : ℕ) : ∫⁻ xs, C.schNrm (C.termKFrom H j xs) y ∂(Measure.pi fun _ : Fin (j+1) => C.vol) ≤ Cj j * M := by
    calc _ ≤ (∫⁻ xs, K^(j+1)*(C.schS j y (Real.sqrt 2)).indicator (fun xs => B j*M) xs ∂(Measure.pi fun _ : Fin (j+1) => C.vol)) := by
          refine lintegral_mono fun xs => (hKb j xs H y).trans ?_
          apply mul_le_mul_right
          by_cases hx : xs ∈ C.schS j y (Real.sqrt 2)
          · rw [indicator_of_mem hx,indicator_of_mem hx]
            have hx' (i : Fin (j+1)) : C.dist (xs i) 0 ≤ R+Real.sqrt 2 := by
              have h := C.dist_triangle (xs i) y 0
              rw [C.dist_comm y 0,C.dist_zero_left] at h
              linarith [show C.dist (xs i) y ≤ Real.sqrt 2 from hx i]
            apply hBb j H 0 M _ xs hx' y
            · show C.dist 0 y ≤ R+2*Real.sqrt 2
              rw [C.dist_zero_left]; linarith [Real.sqrt_nonneg 2]
            · intro x hx z hz
              rw [C.dist_comm x 0,C.dist_zero_left] at hx
              have hz' : C.dist 0 z ≤ R+2*Real.sqrt 2 := hz
              rw [C.dist_zero_left] at hz'
              exact hH x hx z hz'
          · rw [indicator_of_notMem hx,indicator_of_notMem hx]
      _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hK),lintegral_indicator_const (C.sch_measurableSet_S j y _),C.sch_pi_S]
        dsimp [Cj,W]; ring
  have hk (k : ℕ) (hk : k ∈ Finset.range (Module.finrank ℝ V+1)) :
      ‖((C.KlocFrom H) k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ ≤
        ∑ j ∈ Finset.range (Module.finrank ℝ V+1), Cj j*M := by
    refine (C.sch_enorm_frame_sum_le _ (fun j => ((-1:ℝ)^j)) _ y (fun j => by simp)).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    refine (sch_enorm_clm_integral_le _ (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (𝕜 := ℝ) (ι := Fin k) (F := ℂ) ((C.frame y).symm : V →L[ℝ] V)) _).trans ?_
    exact (lintegral_mono fun xs => C.sch_term_le_nrm (C.termKFrom H j xs) (Finset.mem_range.1 hk) y).trans (hterm j)
  calc _ ≤ A * C.schNrm (C.KlocFrom H) y := hAb _ _
    _ ≤ A * ∑ _k ∈ Finset.range (Module.finrank ℝ V+1), ∑ j ∈ Finset.range (Module.finrank ℝ V+1), Cj j*M :=
      mul_le_mul_right (Finset.sum_le_sum hk) _
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul]; dsimp [D,N]; push_cast; ring

theorem avgHom_local {x c : V} {ρ R : ℝ} (hx : C.dist x c ≤ ρ) (hR : ρ+Real.sqrt 2 ≤ R)
    {ω η : TForm V} (h : ∀ z ∈ C.schBall c R, ∀ k, ω k z = η k z) (k : ℕ) {y : V} (hy : y ∈ C.schBall c R) :
    C.avgHom x ω k y = C.avgHom x η k y := by
  unfold avgHom
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  change C.tauW x u • C.radialAt u ω k y = C.tauW x u • C.radialAt u η k y
  by_cases hτ : C.tauW x u = 0
  · rw [hτ]; exact (zero_smul ℝ (C.radialAt u ω k y)).trans (zero_smul ℝ (C.radialAt u η k y)).symm
  have hu : C.dist u c ≤ R := by
    have h1 := C.sch_dist_le_of_tauW_ne' hτ
    have h2 := C.dist_triangle u x c
    linarith
  have hyc : C.dist y c ≤ R := by
    have : C.dist c y ≤ R := hy
    rwa [C.dist_comm]
  rw [C.sch_radialAt_eq,C.sch_radialAt_eq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hzg : C.geod u t y ∈ C.schBall c R := by
    show C.dist c (C.geod u t y) ≤ R
    rw [C.dist_comm]
    exact C.sch_dist_geod_le_of_le u y c (Ioc_subset_Icc_self ht) hyc hu
  simp only [schG,h _ hzg]

theorem avgHom_local_ae {x c : V} {ρ R : ℝ} (hx : C.dist x c ≤ ρ) (hR : ρ+Real.sqrt 2 ≤ R)
    {ω η : TForm V} (h : ∀ᵐ z ∂C.vol, z ∈ C.schBall c R → ∀ k, ω k z = η k z) (k : ℕ) {y : V} (hy : y ∈ C.schBall c R) :
    C.avgHom x ω k y = C.avgHom x η k y := by
  classical
  let ζ : TForm V := fun k z => if z ∈ C.schBall c R then η k z else ω k z
  have hζ : ∀ᵐ z ∂C.vol, ∀ k, ω k z = ζ k z := by
    filter_upwards [h] with z hz k
    by_cases hzm : z ∈ C.schBall c R
    · simp [ζ,hzm,hz hzm k]
    · simp [ζ,hzm]
  rw [C.sch_avgHom_congr hζ]
  exact C.avgHom_local (ω := ζ) (η := η) hx hR (fun z hz k => by simp [ζ,hz]) k hy

theorem chainFrom_local_ae {H G : V → TForm V} {ρ R : ℝ} {c : V} (hR : ρ+Real.sqrt 2 ≤ R)
    (h : ∀ x, C.dist x c ≤ ρ → ∀ᵐ z ∂C.vol, z ∈ C.schBall c R → ∀ k, H x k z = G x k z)
    (j : ℕ) (xs : Fin (j+1) → V) (hxs : ∀ i, C.dist (xs i) c ≤ ρ) :
    ∀ᵐ y ∂C.vol, y ∈ C.schBall c R → ∀ k, C.chainFrom H j xs k y = C.chainFrom G j xs k y := by
  induction j with
  | zero => exact h (xs 0) (hxs 0)
  | succ j ih =>
    exact .of_forall fun y hy k => C.avgHom_local_ae (hxs _) hR (ih (Fin.init xs) (fun i => hxs i.castSucc)) k hy

theorem termKFrom_zero_outside (H : V → TForm V) (j : ℕ) (xs : Fin (j+1) → V) (k : ℕ) (y : V)
    (h : xs ∉ C.schS j y (Real.sqrt 2)) : C.termKFrom H j xs k y = 0 := by
  obtain ⟨K,hK,hKb⟩ := C.schNrm_termKFrom
  have hn := hKb j xs H y
  rw [indicator_of_notMem h,mul_zero] at hn
  have hb := C.sch_enorm_le_nrm (C.termKFrom H j xs) k y
  rw [nonpos_iff_eq_zero.1 hn,mul_zero] at hb
  rw [← ofReal_norm] at hb
  exact norm_eq_zero.1 ((ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 hb)).antisymm (norm_nonneg _))

theorem wedges_at_congr (j : ℕ) (xs : Fin (j+1) → V) {ω η : TForm V} {y : V}
    (h : ∀ k, ω k y = η k y) (k : ℕ) : C.wedges j xs ω k y = C.wedges j xs η k y := by
  induction j generalizing ω η with
  | zero => exact h k
  | succ j ih =>
    simp only [wedges,Function.comp_apply]
    apply ih
    intro k
    cases k with
    | zero => rfl
    | succ k => simp only [TForm.wedge,h]

theorem KlocFrom_local_congr_ae (R : ℝ) {H G : V → TForm V}
    (hH : ∀ k, StronglyMeasurable fun q : V × V => H q.1 k q.2)
    (hG : ∀ k, StronglyMeasurable fun q : V × V => G q.1 k q.2)
    (h : ∀ x, ‖x‖ ≤ R+Real.sqrt 2 → ∀ᵐ z ∂C.vol, ‖z‖ ≤ R+2*Real.sqrt 2 → ∀ k, H x k z = G x k z) :
    ∀ᵐ y ∂C.vol, ‖y‖ ≤ R → ∀ k, C.KlocFrom H k y = C.KlocFrom G k y := by
  have ht (j k : ℕ) : ∀ᵐ y ∂C.vol, ∀ᵐ xs ∂Measure.pi (fun _ : Fin (j+1) => C.vol),
        ‖y‖ ≤ R → C.termKFrom H j xs k y = C.termKFrom G j xs k y := by
    have hm : MeasurableSet {q : (Fin (j+1) → V) × V | ‖q.2‖ ≤ R → C.termKFrom H j q.1 k q.2 = C.termKFrom G j q.1 k q.2} := by
      have he : {q : (Fin (j+1) → V) × V | ‖q.2‖ ≤ R → C.termKFrom H j q.1 k q.2 = C.termKFrom G j q.1 k q.2} =
        {q | ‖q.2‖ ≤ R}ᶜ ∪ {q | C.termKFrom H j q.1 k q.2 = C.termKFrom G j q.1 k q.2} := by
          ext q; simp [imp_iff_not_or]
      rw [he]
      exact (measurableSet_le (measurable_snd.norm) measurable_const).compl.union
        ((C.termKFrom_measurable H hH j k).measurableSet_eq_fun (C.termKFrom_measurable G hG j k))
    refine (Measure.ae_ae_comm hm).1 (.of_forall fun xs => ?_)
    by_cases hx : ∀ i : Fin (j+1), ‖xs i‖ ≤ R+Real.sqrt 2
    · have hxs (i : Fin (j+1)) : C.dist (xs i) 0 ≤ R+Real.sqrt 2 := by rw [C.dist_comm,C.dist_zero_left]; exact hx i
      have h' : ∀ x, C.dist x 0 ≤ R+Real.sqrt 2 → ∀ᵐ z ∂C.vol, z ∈ C.schBall 0 (R+2*Real.sqrt 2) → ∀ k, H x k z = G x k z := by
        intro x hx'
        rw [C.dist_comm,C.dist_zero_left] at hx'
        filter_upwards [h x hx'] with z hz hz'
        exact hz (by have h'' : C.dist 0 z ≤ _ := hz'; rwa [C.dist_zero_left] at h'')
      filter_upwards [C.chainFrom_local_ae (c := (0:V)) (ρ := R+Real.sqrt 2) (R := R+2*Real.sqrt 2)
        (by ring_nf; exact le_rfl) h' j xs hxs] with y hy hy'
      have hyB : y ∈ C.schBall 0 (R+2*Real.sqrt 2) := by
        show C.dist 0 y ≤ R+2*Real.sqrt 2
        rw [C.dist_zero_left]; linarith [Real.sqrt_nonneg 2]
      simp only [termKFrom,TForm.smulFun,C.wedges_at_congr j xs (hy hyB) k]
    · refine .of_forall fun y hy => ?_
      have hnot : xs ∉ C.schS j y (Real.sqrt 2) := by
        intro hS
        apply hx
        intro i
        have htri := C.dist_triangle 0 y (xs i)
        rw [C.dist_zero_left,C.dist_zero_left,C.dist_comm y (xs i)] at htri
        linarith [show C.dist (xs i) y ≤ Real.sqrt 2 from hS i]
      rw [C.termKFrom_zero_outside H j xs k y hnot,C.termKFrom_zero_outside G j xs k y hnot]
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (ht j)] with y hy hy' k
  simp only [KlocFrom]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact integral_congr_ae ((hy j k).mono fun xs hxs => hxs hy')

theorem frmT_KlocFrom_local_congr_ae (R : ℝ) {H G : V → TForm V}
    (hH : ∀ k, StronglyMeasurable fun q : V × V => H q.1 k q.2)
    (hG : ∀ k, StronglyMeasurable fun q : V × V => G q.1 k q.2)
    (h : ∀ x, ‖x‖ ≤ R+Real.sqrt 2 → ∀ᵐ z ∂C.vol, ‖z‖ ≤ R+2*Real.sqrt 2 → ∀ k, H x k z = G x k z) :
    ∀ᵐ y ∂C.vol, ‖y‖ ≤ R → C.frmT (C.KlocFrom H) y = C.frmT (C.KlocFrom G) y := by
  filter_upwards [C.KlocFrom_local_congr_ae R hH hG h] with y hy hy'
  ext k v
  simp only [frmT,frm,PiLp.toLp_apply,hy hy']

end Chart

end Bost.Lafforgue
