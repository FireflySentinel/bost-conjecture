module

public import Bost.Lafforgue.Poincare.EquivariantKernelLocal

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

def BoundedBase (H : V → TForm V) : Prop := ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ x y, C.schNrm (H x) y ≤ M

theorem chainFrom_boundedLocal (H : V → TForm V) (hH : C.BoundedBase H) (j : ℕ) (xs : Fin (j+1) → V) :
    C.SchLocal (C.schNrm (C.chainFrom H j xs)) := by
  obtain ⟨M,hM,hMb⟩ := hH
  intro c R
  let ρ := ∑ i, C.dist (xs i) c
  have hρ : ∀ i, C.dist (xs i) c ≤ ρ := fun i => Finset.single_le_sum (fun j _ => C.sch_dist_nonneg _ _) (Finset.mem_univ i)
  let R' := max R (ρ+Real.sqrt 2)
  obtain ⟨D,hD,hDb⟩ := C.chainFrom_local_bound j (ρ := ρ) (R := R') (le_max_right _ _)
  have hsub : C.schBall c R ⊆ C.schBall c R' := fun z hz => (show C.dist c z ≤ R from hz).trans (le_max_left _ _)
  calc _ ≤ ∫⁻ y in C.schBall c R, D*M ∂C.vol := setLIntegral_mono' (C.sch_measurableSet_ball _ _) fun y hy =>
    hDb H c M (fun x _ z _ => hMb x z) xs hρ y (hsub hy)
    _ = D*M*C.vol (C.schBall c R) := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hD.lt_top hM.lt_top) (C.sch_vol_ball_lt_top _ _)

theorem chainFrom_add_ae (H G : V → TForm V) (hH : ∀ k, StronglyMeasurable fun q : V × V => H q.1 k q.2)
    (hG : ∀ k, StronglyMeasurable fun q : V × V => G q.1 k q.2) (hHb : C.BoundedBase H) (hGb : C.BoundedBase G)
    (j : ℕ) (xs : Fin (j+1) → V) :
    ∀ᵐ y ∂C.vol, ∀ k, C.chainFrom (H+G) j xs k y = C.chainFrom H j xs k y + C.chainFrom G j xs k y := by
  induction j with
  | zero => exact .of_forall fun y k => rfl
  | succ j ih =>
    let A := C.chainFrom H j (Fin.init xs)
    let B := C.chainFrom G j (Fin.init xs)
    have hA : ∀ k, StronglyMeasurable (A k) := fun k => (C.chainFrom_measurable H hH j k).comp_measurable
      (measurable_const.prodMk measurable_id : Measurable fun y : V => (Fin.init xs,y))
    have hB : ∀ k, StronglyMeasurable (B k) := fun k => (C.chainFrom_measurable G hG j k).comp_measurable
      (measurable_const.prodMk measurable_id : Measurable fun y : V => (Fin.init xs,y))
    have hAl := C.chainFrom_boundedLocal H hHb j (Fin.init xs)
    have hBl := C.chainFrom_boundedLocal G hGb j (Fin.init xs)
    simp only [chainFrom]
    rw [C.sch_avgHom_congr (ih (Fin.init xs))]
    filter_upwards [C.sch_chain_ae_lt_top (C.sch_measurable_nrm hA) hAl 0 (fun _ => xs (Fin.last (j+1))),
      C.sch_chain_ae_lt_top (C.sch_measurable_nrm hB) hBl 0 (fun _ => xs (Fin.last (j+1)))] with y hy hy'
    exact fun k => C.sch_avgHom_add_at hA hB _ y hy hy' k

theorem chainFrom_smul (a : ℂ) (H : V → TForm V) (j : ℕ) (xs : Fin (j+1) → V) :
    C.chainFrom (a • H) j xs = a • C.chainFrom H j xs := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [chainFrom,ih,C.sch_avgHom_smul]

theorem termKFrom_integrable_bounded (H : V → TForm V) (hH : ∀ k, StronglyMeasurable fun q : V × V => H q.1 k q.2)
    (hHb : C.BoundedBase H) (j k : ℕ) (y : V) : Integrable (fun xs => C.termKFrom H j xs k y)
      (Measure.pi fun _ : Fin (j+1) => C.vol) := by
  obtain ⟨M,hM,hMb⟩ := hHb
  obtain ⟨D,hD,hDb⟩ := C.chainFrom_local_bound j (ρ := Real.sqrt 2) (R := Real.sqrt 2+Real.sqrt 2) le_rfl
  obtain ⟨K,hK,hKb⟩ := C.schNrm_termKFrom
  let A : ℝ≥0∞ := ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k * K^(j+1)*D*M
  have hA : A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) (ENNReal.pow_ne_top hK)) hD) hM
  refine ⟨((C.termKFrom_measurable H hH j k).comp_measurable
    (measurable_id.prodMk measurable_const : Measurable fun xs : Fin (j+1) → V => (xs,y))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc _ ≤ ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator (fun _ => A) xs ∂(Measure.pi fun _ : Fin (j+1) => C.vol) := by
        refine lintegral_mono fun xs => ?_
        by_cases hx : xs ∈ C.schS j y (Real.sqrt 2)
        · rw [indicator_of_mem hx]
          have h := hKb j xs H y
          rw [indicator_of_mem hx] at h
          have hy : y ∈ C.schBall y (Real.sqrt 2+Real.sqrt 2) := by
            show C.dist y y ≤ _; rw [C.dist_self]; positivity
          calc _ ≤ ‖(C.frame y : V →L[ℝ] V)‖ₑ^k * C.schNrm (C.termKFrom H j xs) y := C.sch_enorm_le_nrm _ _ _
            _ ≤ ‖(C.frame y : V →L[ℝ] V)‖ₑ^k * (K^(j+1)*C.schNrm (C.chainFrom H j xs) y) := mul_le_mul_right h _
            _ ≤ ‖(C.frame y : V →L[ℝ] V)‖ₑ^k * (K^(j+1)*(D*M)) :=
              mul_le_mul_right (mul_le_mul_right (hDb H y M (fun x _ z _ => hMb x z) xs hx y hy) _) _
            _ = _ := by dsimp [A]; ring
        · rw [indicator_of_notMem hx,C.termKFrom_zero_outside H j xs k y hx,sch_enorm_zero]
    _ = A * C.vol (Metric.closedBall (0:V) (Real.sqrt 2))^(j+1) := by
      rw [lintegral_indicator_const (C.sch_measurableSet_S j y _),C.sch_pi_S]
    _ < ∞ := ENNReal.mul_lt_top hA.lt_top (ENNReal.pow_lt_top (C.sch_vol_closedBall_ne_top _).lt_top)

theorem KlocFrom_add_ae (H G : V → TForm V) (hH : ∀ k, StronglyMeasurable fun q : V × V => H q.1 k q.2)
    (hG : ∀ k, StronglyMeasurable fun q : V × V => G q.1 k q.2) (hHb : C.BoundedBase H) (hGb : C.BoundedBase G) :
    ∀ᵐ y ∂C.vol, ∀ k, C.KlocFrom (H+G) k y = C.KlocFrom H k y + C.KlocFrom G k y := by
  have ht : ∀ j k : ℕ, ∀ᵐ y ∂C.vol, ∀ᵐ xs ∂(Measure.pi fun _ : Fin (j + 1) => C.vol),
      C.termKFrom (H+G) j xs k y = C.termKFrom H j xs k y + C.termKFrom G j xs k y := by
    intro j k
    have hm : MeasurableSet {q : (Fin (j + 1) → V) × V |
        C.termKFrom (H+G) j q.1 k q.2 = C.termKFrom H j q.1 k q.2 + C.termKFrom G j q.1 k q.2} :=
      (C.termKFrom_measurable (H+G) (fun k => (hH k).add (hG k)) j k).measurableSet_eq_fun
        ((C.termKFrom_measurable H hH j k).add (C.termKFrom_measurable G hG j k))
    refine (Measure.ae_ae_comm hm).1 (.of_forall fun xs => ?_)
    filter_upwards [C.chainFrom_add_ae H G hH hG hHb hGb j xs] with y hy
    simp only [termKFrom,TForm.smulFun,C.sch_wedges_at_add j xs y hy,smul_add]
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (ht j)] with y hy k
  simp only [KlocFrom,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_congr_ae (hy j k),integral_add (C.termKFrom_integrable_bounded H hH hHb j k y)
    (C.termKFrom_integrable_bounded G hG hGb j k y)]
  exact smul_add ((-1:ℝ)^j) _ _

theorem KlocFrom_smul (a : ℂ) (H : V → TForm V) : C.KlocFrom (a • H) = a • C.KlocFrom H := by
  funext k y
  simp only [KlocFrom,Pi.smul_apply,termKFrom,C.chainFrom_smul,C.sch_wedges_smul,sch_smulFun_smul,
    integral_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end Chart

end Bost.Lafforgue
