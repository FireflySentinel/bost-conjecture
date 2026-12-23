module

public import Bost.An.RowsNum
public import Bost.LocallyCompact.HaarDegreeBound

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

namespace Bost.LocallyCompact

def orderedTimeSimplex (m : ℕ) (T : ℝ) : Set (Fin m → ℝ) :=
  {t | Monotone t ∧ ∀ i, t i ∈ Icc 0 T}

def previousTime {m : ℕ} (t : Fin m → ℝ) (i : Fin m) : ℝ :=
  if i.1 = 0 then 0 else t ⟨i.1-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

def durationMap {m : ℕ} (t : Fin m → ℝ) : Fin m → NNReal :=
  fun i => Real.toNNReal (t i-previousTime t i)

def durationCumulative {m : ℕ} (u : Fin m → NNReal) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.Iic i, (u j : ℝ)

theorem durationMap_durationCumulative {m : ℕ} (u : Fin m → NNReal) :
    durationMap (durationCumulative u) = u := by
  funext i
  have h (k : Fin m) : durationCumulative u k-previousTime (durationCumulative u) k = u k := by
    by_cases hk : k.val = 0
    · have he : Finset.Iic k = {k} := by
        ext j
        simp only [Finset.mem_Iic,Finset.mem_singleton,Fin.ext_iff]
        change j.val ≤ k.val ↔ j.val = k.val
        omega
      simp only [durationCumulative,previousTime,hk,ite_true,he,Finset.sum_singleton,sub_zero]
    · let j : Fin m := ⟨k.val-1,by omega⟩
      have hj : k ∉ Finset.Iic j := by
        intro h
        have ht : k ≤ j := Finset.mem_Iic.mp h
        rw [Fin.le_def] at ht
        change k.val ≤ k.val-1 at ht
        omega
      have hset : Finset.Iic k = insert k (Finset.Iic j) := by
        ext l
        simp only [Finset.mem_insert,Finset.mem_Iic,Fin.ext_iff]
        change l.val ≤ k.val ↔ l.val = k.val ∨ l.val ≤ k.val-1
        omega
      have hp : previousTime (durationCumulative u) k = durationCumulative u j := by
        simp only [previousTime,ite_eq_right hk,j]
      rw [hp,durationCumulative,hset,Finset.sum_insert hj]
      exact add_sub_cancel_right _ _
  apply NNReal.coe_injective
  rw [durationMap,h i,Real.coe_toNNReal _ (NNReal.coe_nonneg (u i))]

theorem durationCumulative_mem_simplex {m : ℕ} (u : Fin m → NNReal) {T : ℝ}
    (hT : (∑ j, (u j : ℝ)) ≤ T) : durationCumulative u ∈ orderedTimeSimplex m T := by
  refine ⟨fun i j h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr h)
    (fun k _ _ => NNReal.coe_nonneg (u k)),fun i => ⟨Finset.sum_nonneg (fun k _ => NNReal.coe_nonneg (u k)),?_⟩⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic i))
    (fun k _ _ => NNReal.coe_nonneg (u k))).trans hT

theorem durationCumulative_strict {m : ℕ} (u : Fin m → NNReal) (hu : ∀ i, (0:ℝ) < u i) :
    StrictMono (durationCumulative u) ∧ ∀ i, 0 < durationCumulative u i := by
  have hsingle (s : Finset (Fin m)) (i : Fin m) (hi : i ∈ s) : (u i:ℝ) ≤ ∑ k ∈ s, (u k:ℝ) :=
    Finset.single_le_sum (fun k _ => NNReal.coe_nonneg (u k)) hi
  refine ⟨?_,fun i => (hu i).trans_le (hsingle _ i (Finset.mem_Iic.mpr le_rfl))⟩
  intro i j hij
  have hsub : Finset.Iic i ⊆ Finset.Iic j := Finset.Iic_subset_Iic.mpr hij.le
  have hmem : j ∈ Finset.Iic j \ Finset.Iic i := Finset.mem_sdiff.mpr
    ⟨Finset.mem_Iic.mpr le_rfl,fun hj => hij.not_ge (Finset.mem_Iic.mp hj)⟩
  have hdiff : 0 < ∑ k ∈ Finset.Iic j \ Finset.Iic i, (u k:ℝ) := (hu j).trans_le (hsingle _ j hmem)
  rw [durationCumulative,durationCumulative,← Finset.sum_sdiff hsub]
  linarith

theorem durationCumulative_durationMap {m : ℕ} {T : ℝ} {t : Fin m → ℝ}
    (ht : t ∈ orderedTimeSimplex m T) (i : Fin m) : durationCumulative (durationMap t) i = t i := by
  have h (j : ℕ) (hj : j < m) : durationCumulative (durationMap t) ⟨j,hj⟩ = t ⟨j,hj⟩ := by
    induction j with
    | zero =>
      have hset : Finset.Iic (⟨0,hj⟩ : Fin m) = {⟨0,hj⟩} := by
        ext i
        simp only [Finset.mem_Iic,Finset.mem_singleton,Fin.ext_iff]
        change i.val ≤ 0 ↔ i.val = 0
        omega
      rw [durationCumulative,hset,Finset.sum_singleton,durationMap,previousTime]
      simp only [ite_true,sub_zero]
      exact Real.coe_toNNReal _ (ht.2 _).1
    | succ j ih =>
      let a : Fin m := ⟨j+1,hj⟩
      let b : Fin m := ⟨j,by omega⟩
      have hset : Finset.Iic a = insert a (Finset.Iic b) := by
        ext i
        simp only [Finset.mem_Iic,Finset.mem_insert,Fin.ext_iff]
        change i.val ≤ j+1 ↔ i.val = j+1 ∨ i.val ≤ j
        omega
      have hnot : a ∉ Finset.Iic b := by
        rw [Finset.mem_Iic]
        change ¬ j+1 ≤ j
        omega
      have hab : b ≤ a := by change j ≤ j+1; omega
      change durationCumulative (durationMap t) a = t a
      rw [durationCumulative,hset,Finset.sum_insert hnot]
      change (durationMap t a:ℝ)+durationCumulative (durationMap t) b = t a
      rw [ih b.isLt]
      have he : previousTime t a = t b := by simp [previousTime,a,b]
      rw [durationMap,he,Real.coe_toNNReal _ (sub_nonneg.mpr (ht.1 hab)),sub_add_cancel]
  exact h i.val i.isLt

theorem measurable_durationMap (m : ℕ) : Measurable (durationMap (m := m)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hm : Measurable (fun t : Fin m → ℝ => previousTime t i) := by
    by_cases hi : i.val = 0
    · simpa only [previousTime,ite_eq_left hi] using (measurable_const (a := (0:ℝ)))
    · simpa only [previousTime,ite_eq_right hi] using measurable_pi_apply
        (⟨i.1-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin m)
  exact continuous_real_toNNReal.measurable.comp ((measurable_pi_apply i).sub hm)

def durationMeasure (m : ℕ) (T : ℝ) : Measure (Fin m → NNReal) :=
  (volume.restrict (orderedTimeSimplex m T)).map durationMap

theorem isCompact_orderedTimeSimplex (m : ℕ) (T : ℝ) : IsCompact (orderedTimeSimplex m T) := by
  have he : orderedTimeSimplex m T = {t | Monotone t} ∩ Icc (fun _ : Fin m => (0:ℝ)) (fun _ => T) := by
    ext t
    simp [orderedTimeSimplex,Pi.le_def,forall_and]
  rw [he]
  exact isCompact_Icc.inter_left isClosed_monotone

instance (m : ℕ) (T : ℝ) : IsFiniteMeasure (durationMeasure m T) := by
  let : IsFiniteMeasure (volume.restrict (orderedTimeSimplex m T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_orderedTimeSimplex m T).measure_lt_top⟩
  unfold durationMeasure
  infer_instance

theorem ae_durationMeasure_sum_le (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ u ∂durationMeasure m T, (∑ i, (u i:ℝ)) ≤ T := by
  unfold durationMeasure
  have hm : MeasurableSet {u : Fin m → NNReal | (∑ i, (u i:ℝ)) ≤ T} :=
    isClosed_le (continuous_finsetSum _ fun i _ => NNReal.continuous_coe.comp (continuous_apply i)) continuous_const |>.measurableSet
  rw [ae_map_iff (measurable_durationMap m).aemeasurable hm]
  filter_upwards [ae_restrict_mem (isCompact_orderedTimeSimplex m T).measurableSet] with t ht
  cases m with
  | zero => simpa using hT
  | succ m =>
    have h := durationCumulative_durationMap ht (Fin.last m)
    have hset : Finset.Iic (Fin.last m) = Finset.univ := by
      ext i
      simp only [Finset.mem_Iic,Finset.mem_univ,iff_true]
      exact Fin.le_last i
    rw [durationCumulative,hset] at h
    rw [h]
    exact (ht.2 (Fin.last m)).2

theorem durationMeasure_mass_le (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (durationMeasure m T).real univ ≤ T^m/(m.factorial:ℝ) := by
  have h := Bost.An.lintegral_ordered_le (fun _ : Fin m → ℝ => (1:ℝ≥0∞)) measurable_const
    (fun _ _ => rfl) 0 T
  simp only [lintegral_const,one_mul,Measure.restrict_apply_univ] at h
  have hcube : volume (Set.univ.pi (fun _ : Fin m => Icc (0:ℝ) T)) = ENNReal.ofReal (T^m) := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc,sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [ENNReal.ofReal_pow hT]
  rw [hcube] at h
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (pow_nonneg hT _)] at ht
  rw [durationMeasure,Measure.real,Measure.map_apply (measurable_durationMap m) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]
  exact (le_div_iff₀ (by exact_mod_cast m.factorial_pos)).mpr (by simpa only [orderedTimeSimplex,mul_comm] using ht)

end Bost.LocallyCompact
