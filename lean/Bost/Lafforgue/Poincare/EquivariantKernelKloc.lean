module

public import Bost.Lafforgue.Poincare.EquivariantKernelChain

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem schNrm_termKFrom : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (j : ℕ) (xs : Fin (j + 1) → V) (H : V → TForm V) (y : V),
    C.schNrm (C.termKFrom H j xs) y ≤
      K ^ (j + 1) * (C.schS j y (Real.sqrt 2)).indicator
        (fun xs => C.schNrm (C.chainFrom H j xs) y) xs := by
  obtain ⟨B, hB, hBb⟩ := C.sch_wedges_bound
  obtain ⟨Ct, hCt, hCtb⟩ := C.sch_enorm_tauW_le
  refine ⟨Ct + B, ENNReal.add_ne_top.2 ⟨hCt, hB⟩, fun j xs H y => ?_⟩
  have heq : C.schNrm (C.termKFrom H j xs) y =
      ‖C.tauW (xs 0) y‖ₑ * C.schNrm (C.wedges j xs (C.chainFrom H j xs)) y :=
    C.sch_nrm_smulFun _ _ y
  by_cases hS : xs ∈ C.schS j y (Real.sqrt 2)
  · rw [Set.indicator_of_mem hS, heq, pow_succ', mul_assoc]
    exact mul_le_mul' ((hCtb _ _).trans le_self_add)
      ((hBb j xs _ y).trans (mul_le_mul_left (pow_le_pow_left₀ zero_le le_add_self _) _))
  · rw [heq]
    obtain ⟨i, hi⟩ := C.sch_dist_lt_of_not_mem_S hS
    by_cases hi0 : i = 0
    · subst hi0
      rw [C.sch_enorm_tauW_le_of_dist _ _ hi, zero_mul]
      exact zero_le
    · rw [C.sch_wedges_zero j xs _ y ⟨i, hi0, hi⟩, mul_zero]
      exact zero_le

theorem schNrm_KlocFromSet : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ T : Set ℝ, MeasurableSet T → T ⊆ Ioc (0:ℝ) 1 → ∀ (ω : TForm V) (_hω : ∀ k, StronglyMeasurable (ω k)) (y : V),
    C.schNrm (C.KlocFrom (fun x => C.avgHomSet T x ω)) y ≤
      K * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schTSet T j (C.schNrm ω) y := by
  obtain ⟨K, hK, hKb⟩ := C.schNrm_termKFrom
  set N : ℝ≥0∞ := (Module.finrank ℝ V + 1 : ℝ≥0∞)
  have hN : N ≠ ∞ := by simp [N]
  refine ⟨N * (K * N + 1) ^ (Module.finrank ℝ V + 1),
    ENNReal.mul_ne_top hN (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hK hN,
      ENNReal.one_ne_top⟩)), fun T hT hTs ω hω y => ?_⟩
  have hterm : ∀ j : ℕ, ∫⁻ xs, C.schNrm (C.termKFrom (fun x => C.avgHomSet T x ω) j xs) y
      ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) ≤ (K * N) ^ (j + 1) * C.schTSet T j (C.schNrm ω) y := by
    intro j
    have hKj : K ^ (j + 1) ≠ ∞ := ENNReal.pow_ne_top hK
    have hNj : N ^ (j + 1) ≠ ∞ := ENNReal.pow_ne_top hN
    calc ∫⁻ xs, C.schNrm (C.termKFrom (fun x => C.avgHomSet T x ω) j xs) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)
        ≤ ∫⁻ xs, K ^ (j + 1) * (C.schS j y (Real.sqrt 2)).indicator
            (fun xs => N ^ (j + 1) * C.schChainSet T j xs (C.schNrm ω) y) xs
            ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
          exact lintegral_mono fun xs => (hKb j xs (fun x => C.avgHomSet T x ω) y).trans
            (mul_le_mul_right (Set.indicator_mono (fun xs => C.schNrm_chainFromSet hT hTs ω hω j xs y) xs) _)
      _ = (K * N) ^ (j + 1) * C.schTSet T j (C.schNrm ω) y := by
          rw [lintegral_const_mul' _ _ hKj, sch_lintegral_indicator_mul _ _ hNj, mul_pow,
            mul_assoc]
          rfl
  have hk : ∀ k ∈ Finset.range (Module.finrank ℝ V + 1),
      ‖(C.KlocFrom (fun x => C.avgHomSet T x ω) k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ ≤
        ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          ∫⁻ xs, C.schNrm (C.termKFrom (fun x => C.avgHomSet T x ω) j xs) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
    intro k hk
    refine (C.sch_enorm_frame_sum_le _ (fun j => ((-1 : ℝ) ^ j)) _ y (fun j => by simp)).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    refine (sch_enorm_clm_integral_le _ (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (𝕜 := ℝ) (ι := Fin k) (F := ℂ) ((C.frame y).symm : V →L[ℝ] V)) _).trans ?_
    exact lintegral_mono fun xs => C.sch_term_le_nrm _ (Finset.mem_range.1 hk) y
  calc C.schNrm (C.KlocFrom (fun x => C.avgHomSet T x ω)) y
      ≤ ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          ∫⁻ xs, C.schNrm (C.termKFrom (fun x => C.avgHomSet T x ω) j xs) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
        Finset.sum_le_sum hk
    _ = N * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          ∫⁻ xs, C.schNrm (C.termKFrom (fun x => C.avgHomSet T x ω) j xs) y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
    _ ≤ N * ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
          (K * N) ^ (j + 1) * C.schTSet T j (C.schNrm ω) y := by
        gcongr with j
        exact hterm j
    _ ≤ N * ((K * N + 1) ^ (Module.finrank ℝ V + 1) *
          ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), C.schTSet T j (C.schNrm ω) y) := by
        gcongr
        exact sch_sum_pow_le _ _ _
    _ = _ := (mul_assoc _ _ _).symm

theorem termKFromSet_integrable {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioc (0:ℝ) 1) {ω : TForm V} (hω : ∀ k, StronglyMeasurable (ω k)) (j k : ℕ) (y : V)
    (hfin : C.schTSet T j (C.schNrm ω) y < ∞) :
    Integrable (fun xs => C.termKFrom (fun x => C.avgHomSet T x ω) j xs k y) (Measure.pi fun _ : Fin (j + 1) => C.vol) := by
  obtain ⟨K, hK, hKb⟩ := C.schNrm_termKFrom
  have hN : (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1) ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have hmap : Measurable fun xs : Fin (j + 1) → V => (xs, y) := measurable_id.prodMk measurable_const
  have hm : StronglyMeasurable fun xs : Fin (j + 1) → V => C.termKFrom (fun x => C.avgHomSet T x ω) j xs k y := by
    simpa only [Function.comp_def] using (C.termKFrom_measurable _ (C.avgHomSet_measurable T ω hω) j k).comp_measurable hmap
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  let A : ℝ≥0∞ := ‖(C.frame y : V →L[ℝ] V)‖ₑ ^ k * K ^ (j + 1) * (Module.finrank ℝ V + 1 : ℝ≥0∞) ^ (j + 1)
  have hA : A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) (ENNReal.pow_ne_top hK)) hN
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hA.lt_top hfin)
  unfold schTSet
  rw [← lintegral_const_mul' _ _ hA]
  refine lintegral_mono fun xs => ?_
  refine (C.sch_enorm_le_nrm _ k y).trans ((mul_le_mul_right (hKb j xs (fun x => C.avgHomSet T x ω) y) _).trans ?_)
  by_cases hx : xs ∈ C.schS j y (Real.sqrt 2)
  · rw [indicator_of_mem hx, indicator_of_mem hx, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (C.schNrm_chainFromSet hT hTs ω hω j xs y) _) _ |>.trans_eq (by ring)
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero, mul_zero]

theorem KlocFrom_split {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {ω : TForm V}
    (hω : ∀ k, StronglyMeasurable (ω k)) (hωl : C.SchLocal (C.schNrm ω)) :
    ∀ᵐ y ∂C.vol, ∀ k, C.Kloc ω k y = C.KlocFrom (fun x => C.avgHomSet (Ioc 0 b) x ω) k y +
      C.KlocFrom (fun x => C.avgHomSet (Ioc b 1) x ω) k y := by
  have h1 : Ioc (0:ℝ) b ⊆ Ioc 0 1 := fun t ht => ⟨ht.1,ht.2.trans hb'⟩
  have h2 : Ioc b 1 ⊆ Ioc 0 1 := fun t ht => ⟨hb.trans_lt ht.1,ht.2⟩
  let A := fun x => C.avgHomSet (Ioc 0 b) x ω
  let B := fun x => C.avgHomSet (Ioc b 1) x ω
  have hterm : ∀ j k : ℕ, ∀ᵐ y ∂C.vol, ∀ᵐ xs ∂(Measure.pi fun _ : Fin (j + 1) => C.vol),
      C.termK j xs ω k y = C.termKFrom A j xs k y + C.termKFrom B j xs k y := by
    intro j k
    have hm : MeasurableSet {q : (Fin (j + 1) → V) × V |
        C.termK j q.1 ω k q.2 = C.termKFrom A j q.1 k q.2 + C.termKFrom B j q.1 k q.2} :=
      (C.sch_sm_termK ω hω j k).measurableSet_eq_fun
        ((C.termKFrom_measurable A (C.avgHomSet_measurable _ ω hω) j k).add
          (C.termKFrom_measurable B (C.avgHomSet_measurable _ ω hω) j k))
    refine (Measure.ae_ae_comm hm).1 (ae_of_all _ fun xs => ?_)
    filter_upwards [C.chainFrom_split hb hb' hω hωl j xs] with y hy
    simp only [termK,termKFrom,TForm.smulFun,C.sch_wedges_at_add j xs y hy,smul_add,A,B]
  filter_upwards [ae_all_iff.2 (fun j => ae_all_iff.2 (hterm j)),
    ae_all_iff.2 (C.sch_T_ae_finite (C.sch_measurable_nrm hω) hωl)] with y hy hfin
  intro k
  simp only [Kloc,KlocFrom,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiA := C.termKFromSet_integrable measurableSet_Ioc h1 hω j k y ((C.schTSet_le h1 j (C.schNrm ω) y).trans_lt (hfin j))
  have hiB := C.termKFromSet_integrable measurableSet_Ioc h2 hω j k y ((C.schTSet_le h2 j (C.schNrm ω) y).trans_lt (hfin j))
  rw [integral_congr_ae (hy j k),integral_add hiA hiB]
  exact smul_add ((-1:ℝ)^j) _ _

end Chart

end Bost.Lafforgue
