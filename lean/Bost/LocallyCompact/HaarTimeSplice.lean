module

public import Bost.LocallyCompact.HaarTimeSimplex
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

noncomputable section
open Function Set MeasureTheory

namespace Bost.LocallyCompact

def lastAbsolute (m : ℕ) (t : Fin m → ℝ) : ℝ :=
  if hm : 0 < m then t ⟨m-1,by omega⟩ else 0

theorem continuous_lastAbsolute (m : ℕ) : Continuous (lastAbsolute m) := by
  by_cases hm : 0 < m
  · have he : lastAbsolute m = fun t => t ⟨m-1,by omega⟩ := by ext t; simp [lastAbsolute,hm]
    rw [he]
    exact continuous_apply _
  · have he : lastAbsolute m = fun _ => 0 := by ext t; simp [lastAbsolute,hm]
    rw [he]
    exact continuous_const

def timeTranslation (m k : ℕ) : ((Fin m → ℝ) × (Fin k → ℝ)) ≃ᵐ ((Fin m → ℝ) × (Fin k → ℝ)) where
  toFun z := (z.1,(fun _ => lastAbsolute m z.1)+z.2)
  invFun z := (z.1,-(fun _ => lastAbsolute m z.1)+z.2)
  left_inv z := by simp [← add_assoc]
  right_inv z := by simp [← add_assoc]
  measurable_toFun := measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun _ => (continuous_lastAbsolute m).measurable.comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun _ => (continuous_lastAbsolute m).measurable.comp measurable_fst).neg.add measurable_snd)

private theorem volumePreserving_timeTranslation (m k : ℕ) :
    MeasurePreserving (timeTranslation m k) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).skew_product (timeTranslation m k).measurable.snd
    (Filter.Eventually.of_forall fun t => map_add_left_eq_self volume (fun _ : Fin k => lastAbsolute m t))

def timeSplice (m k : ℕ) : ((Fin m → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin (m+k) → ℝ) :=
  (timeTranslation m k).trans <| (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => ℝ)).symm.trans <|
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m+k) => ℝ) finSumFinEquiv

@[simp] theorem timeSplice_left (m k : ℕ) (z : (Fin m → ℝ) × (Fin k → ℝ)) (i : Fin m) :
    timeSplice m k z (i.castAdd k) = z.1 i := by
  have h := finSumFinEquiv_apply_left (n := k) i
  rw [← h,timeSplice,MeasurableEquiv.trans_apply,MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

@[simp] theorem timeSplice_right (m k : ℕ) (z : (Fin m → ℝ) × (Fin k → ℝ)) (i : Fin k) :
    timeSplice m k z (i.natAdd m) = lastAbsolute m z.1+z.2 i := by
  have h := finSumFinEquiv_apply_right (m := m) i
  rw [← h,timeSplice,MeasurableEquiv.trans_apply,MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem volumePreserving_timeSplice (m k : ℕ) : MeasurePreserving (timeSplice m k) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (m+k) => ℝ) finSumFinEquiv).comp
    ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin k => ℝ)).comp
      (volumePreserving_timeTranslation m k))

theorem durationMap_timeSplice_left {m k : ℕ} (z : (Fin m → ℝ) × (Fin k → ℝ)) (i : Fin m) :
    durationMap (timeSplice m k z) (i.castAdd k) = durationMap z.1 i := by
  unfold durationMap previousTime
  rw [timeSplice_left]
  by_cases hi : i.val = 0
  · simp only [Fin.val_castAdd,hi,ite_true]
  · simp only [Fin.val_castAdd,hi,ite_false]
    have he : (⟨i.val-1,by omega⟩ : Fin (m+k)) = (⟨i.val-1,by omega⟩ : Fin m).castAdd k := rfl
    rw [he,timeSplice_left]

theorem durationMap_timeSplice_right {m k : ℕ} (z : (Fin m → ℝ) × (Fin k → ℝ)) (i : Fin k) :
    durationMap (timeSplice m k z) (i.natAdd m) = durationMap z.2 i := by
  unfold durationMap previousTime
  rw [timeSplice_right]
  simp only [Fin.val_natAdd]
  by_cases hi : i.val = 0
  · simp only [hi,add_zero,ite_true]
    by_cases hm : m = 0
    · simp [hm,lastAbsolute]
    · rw [ite_eq_right hm]
      have he : (⟨m-1,by omega⟩ : Fin (m+k)) = (⟨m-1,by omega⟩ : Fin m).castAdd k := rfl
      rw [he,timeSplice_left,lastAbsolute,dite_eq_left (Nat.pos_of_ne_zero hm),add_sub_cancel_left,sub_zero]
  · simp only [hi,ite_false,ite_eq_right (by omega : m+i.val ≠ 0)]
    have he : (⟨m+i.val-1,by omega⟩ : Fin (m+k)) = (⟨i.val-1,by omega⟩ : Fin k).natAdd m := by
      ext
      simp only [Fin.val_natAdd]
      omega
    rw [he,timeSplice_right,add_sub_add_left_eq_sub]

theorem mem_timeSplice_image (m k : ℕ) (T U : ℝ) (w : Fin (m+k) → ℝ) :
    w ∈ timeSplice m k '' (orderedTimeSimplex m T ×ˢ orderedTimeSimplex k U) ↔
      Monotone w ∧ (∀ i : Fin m, w (i.castAdd k) ∈ Icc 0 T) ∧
        (∀ j : Fin k, w (j.natAdd m)-lastAbsolute m (fun i => w (i.castAdd k)) ∈ Icc 0 U) := by
  constructor
  · rintro ⟨z,⟨ht,hu⟩,rfl⟩
    simp only [timeSplice_left,timeSplice_right,add_sub_cancel_left]
    refine ⟨?_,ht.2,hu.2⟩
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simpa only [timeSplice_left] using ht.1 (show i ≤ j from hij)
      | right j =>
        have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
        have hi : i ≤ (⟨m-1,by omega⟩ : Fin m) := by change i.val ≤ m-1; omega
        simpa only [timeSplice_left,timeSplice_right,lastAbsolute,dite_eq_left hm] using
          (ht.1 hi).trans (le_add_of_nonneg_right ((hu.2 j).1))
    | right i =>
      induction j using Fin.addCases with
      | left j => have h : m+i.val ≤ j.val := hij; omega
      | right j =>
        have h : m+i.val ≤ m+j.val := hij
        simpa only [timeSplice_right] using add_le_add_right (hu.1 (by change i.val ≤ j.val; omega)) (lastAbsolute m z.1)
  · rintro ⟨hw,ht,hu⟩
    let a := fun i : Fin m => w (i.castAdd k)
    let b := fun j : Fin k => w (j.natAdd m)-lastAbsolute m a
    refine ⟨(a,b),⟨⟨fun i j h => hw (show i.castAdd k ≤ j.castAdd k from h),ht⟩,
      ⟨fun i j h => sub_le_sub_right (hw (show i.natAdd m ≤ j.natAdd m by change m+i.val ≤ m+j.val; omega)) _,hu⟩⟩,?_⟩
    funext i
    induction i using Fin.addCases with
    | left i => rw [timeSplice_left]
    | right i => rw [timeSplice_right]; dsimp only [b]; ring

theorem map_orderedTimeSplice (m k : ℕ) (T U : ℝ) :
    ((volume.restrict (orderedTimeSimplex m T)).prod (volume.restrict (orderedTimeSimplex k U))).map (timeSplice m k) =
      volume.restrict (timeSplice m k '' (orderedTimeSimplex m T ×ˢ orderedTimeSimplex k U)) := by
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  exact ((volumePreserving_timeSplice m k).restrict_image_emb (timeSplice m k).measurableEmbedding _).map_eq

theorem integral_orderedTimeSplice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (m k : ℕ) (T U : ℝ) (f : (Fin (m+k) → ℝ) → V) :
    (∫ z, f (timeSplice m k z) ∂(volume.restrict (orderedTimeSimplex m T)).prod
        (volume.restrict (orderedTimeSimplex k U))) =
      ∫ w in timeSplice m k '' (orderedTimeSimplex m T ×ˢ orderedTimeSimplex k U), f w := by
  rw [← (timeSplice m k).measurableEmbedding.integral_map,map_orderedTimeSplice]

end Bost.LocallyCompact
