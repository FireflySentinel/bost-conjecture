module

public import Bost.Index.ConcatSimplex
public import Bost.An.Ops.Columns
public import Bost.LocallyCompact.HaarTimeSplice

@[expose] public section

noncomputable section
open Set Function MeasureTheory Topology
open scoped Interval

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact

theorem mem_orderedTimeSimplex_snoc {m : ℕ} {T : ℝ} (t : Fin m → ℝ) (r : ℝ) :
    Fin.snoc t r ∈ orderedTimeSimplex (m+1) T ↔
      t ∈ orderedTimeSimplex m T ∧ r ∈ Icc (lastAbsolute m t) T := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i j hij
      simpa only [Fin.snoc_castSucc] using h.1 (show i.castSucc ≤ j.castSucc from hij)
    · intro i
      simpa only [Fin.snoc_castSucc] using h.2 i.castSucc
    · by_cases hm : 0 < m
      · rw [lastAbsolute,dite_eq_left hm]
        simpa only [Fin.snoc_castSucc,Fin.snoc_last] using h.1
          (show (⟨m-1,by omega⟩ : Fin m).castSucc ≤ Fin.last m by exact Fin.le_last _)
      · simpa only [lastAbsolute,dite_eq_right hm,Fin.snoc_last] using (h.2 (Fin.last m)).1
    · simpa only [Fin.snoc_last] using (h.2 (Fin.last m)).2
  · rintro ⟨ht,hr⟩
    have hr0 : 0 ≤ r := by
      by_cases hm : 0 < m
      · exact (ht.2 (⟨m-1,by omega⟩)).1.trans (by simpa [lastAbsolute,hm] using hr.1)
      · simpa [lastAbsolute,hm] using hr.1
    refine ⟨?_,?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        have e : j = Fin.last m := le_antisymm (Fin.le_last _) hij
        rw [e]
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
          rw [Fin.snoc_castSucc,Fin.snoc_last]
          exact (ht.1 (show i ≤ (⟨m-1,by omega⟩ : Fin m) by change i.val ≤ m-1; omega)).trans
            (by simpa [lastAbsolute,hm] using hr.1)
        | cast j => simpa only [Fin.snoc_castSucc] using ht.1 (show i ≤ j from hij)
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using (show r ∈ Icc 0 T from ⟨hr0,hr.2⟩)
      | cast i => simpa only [Fin.snoc_castSucc] using ht.2 i

theorem integral_orderedTimeSimplex_snoc {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] (m : ℕ) (T : ℝ) (f : (Fin (m+1) → ℝ) → A)
    (hf : IntegrableOn f (orderedTimeSimplex (m+1) T)) :
    (∫ z in orderedTimeSimplex (m+1) T, f z) =
      ∫ t in orderedTimeSimplex m T, ∫ r in Icc (lastAbsolute m t) T, f (Fin.snoc t r) := by
  let E := orderedTimeSimplex (m+1) T
  let P := ℝ × (Fin m → ℝ)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).symm
  let F : P → A := E.indicator f ∘ e
  have he (p : P) : e p = Fin.snoc p.2 p.1 := by
    change @Fin.insertNth m (fun _ => ℝ) (Fin.last m) p.1 p.2 = _
    exact Fin.insertNth_last' _ _
  have hE : MeasurableSet E := (isCompact_orderedTimeSimplex (m+1) T).measurableSet
  have hpres : MeasurePreserving e (volume : Measure P) volume := (volume_preserving_piFinSuccAbove _ _).symm
  have hF : Integrable F (volume : Measure P) :=
    hpres.integrable_comp_of_integrable ((integrable_indicator_iff hE).mpr hf)
  calc
    _ = ∫ z : P, F z := by
      rw [← integral_indicator hE]
      exact (hpres.integral_comp e.measurableEmbedding _).symm
    _ = ∫ t : Fin m → ℝ, ∫ r : ℝ, F (r,t) := by
      rw [Measure.volume_eq_prod] at hF ⊢
      exact integral_prod_symm F hF
    _ = _ := by
      rw [← integral_indicator (isCompact_orderedTimeSimplex m T).measurableSet]
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      by_cases ht : t ∈ orderedTimeSimplex m T
      · rw [indicator_of_mem ht,← integral_indicator measurableSet_Icc]
        apply integral_congr_ae
        refine ae_of_all _ fun r => ?_
        change E.indicator f (e (r,t)) = (Icc (lastAbsolute m t) T).indicator (fun r => f (Fin.snoc t r)) r
        rw [he]
        have hiff := (mem_orderedTimeSimplex_snoc t r).trans (and_iff_right ht)
        by_cases hr : r ∈ Icc (lastAbsolute m t) T
        · rw [indicator_of_mem hr,indicator_of_mem (hiff.mpr hr)]
        · rw [indicator_of_notMem hr,indicator_of_notMem (fun h => hr (hiff.mp h))]
      · rw [indicator_of_notMem ht]
        have hzero (r : ℝ) : F (r,t) = 0 := by
          change E.indicator f (e (r,t)) = 0
          rw [he]
          exact indicator_of_notMem (fun h => ht ((mem_orderedTimeSimplex_snoc t r).mp h).1) _
        simp only [hzero,integral_zero]

def putCuts {m : ℕ} (v : ℤ → ℝ) (t : Fin m → ℝ) (i : ℤ) : ℝ :=
  if h : 0 < i ∧ i ≤ m then v 0 + t ⟨(i-1).toNat,by omega⟩ else v i

theorem putCuts_zero {m : ℕ} (v : ℤ → ℝ) (t : Fin m → ℝ) : putCuts v t 0 = v 0 := by simp [putCuts]

theorem putCuts_snoc {m : ℕ} (v : ℤ → ℝ) (t : Fin m → ℝ) (r : ℝ) :
    putCuts v (Fin.snoc t r) = Function.update (putCuts v t) (m+1 : ℤ) (v 0+r) := by
  funext i
  by_cases hi : i = m+1
  · rw [hi,update_self]
    unfold putCuts
    rw [dite_eq_left (by omega : 0 < (m+1:ℤ) ∧ (m+1:ℤ) ≤ (m+1:ℕ))]
    have hidx : (⟨((m+1:ℤ)-1).toNat,by omega⟩ : Fin (m+1)) = Fin.last m := by apply Fin.ext; simp
    rw [hidx,Fin.snoc_last]
  · rw [update_of_ne hi]
    by_cases h : 0 < i ∧ i ≤ m
    · unfold putCuts
      rw [dite_eq_left (by omega : 0 < i ∧ i ≤ (m+1:ℕ)),dite_eq_left h]
      have hidx : (⟨(i-1).toNat,by omega⟩ : Fin (m+1)) = (⟨(i-1).toNat,by omega⟩ : Fin m).castSucc := rfl
      rw [hidx,Fin.snoc_castSucc]
    · have h' : ¬(0 < i ∧ i ≤ (m+1:ℕ)) := by omega
      unfold putCuts
      rw [dite_eq_right h,dite_eq_right h']

theorem putCuts_last {m : ℕ} (v : ℤ → ℝ) (t : Fin m → ℝ) :
    putCuts v t m = v 0+lastAbsolute m t := by
  by_cases hm : 0 < m
  · unfold putCuts lastAbsolute
    rw [dite_eq_left (by omega : 0 < (m:ℤ) ∧ (m:ℤ) ≤ m),dite_eq_left hm]
    congr 2
    apply Fin.ext
    change ((m:ℤ)-1).toNat = m-1
    omega
  · have hm' : m = 0 := by omega
    subst m
    simp [putCuts,lastAbsolute]

theorem continuous_putCuts {m : ℕ} (v : ℤ → ℝ) (i : ℤ) : Continuous fun t : Fin m → ℝ => putCuts v t i := by
  unfold putCuts
  split
  · fun_prop
  · exact continuous_const

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem continuous_cutEvaluation {m : ℕ} (F : (ℤ → ℝ) → Gr A) (hF : GCD 0 F) (v : ℤ → ℝ) (J : Finset ℤ) :
    Continuous fun t : Fin m → ℝ => F (putCuts v t) J := by
  let K := future m
  let f : (K → ℝ) → A := fun u => F (Function.updateFinset v K u) J
  have hc : Continuous f := ((hF J) K v).continuous
  let q (t : Fin m → ℝ) (i : K) := putCuts v t i
  have hq : Continuous q := continuous_pi fun i => continuous_putCuts v i
  have he (t : Fin m → ℝ) : Function.updateFinset v K (q t) = putCuts v t := by
    funext i
    by_cases hi : i ∈ K
    · simp only [Function.updateFinset,dite_eq_left hi,q]
    · have h : ¬ (0 < i ∧ i ≤ m) := by simpa [K,future] using hi
      simp only [Function.updateFinset,dite_eq_right hi,putCuts,dite_eq_right h]
  simpa only [Function.comp_def,f,he] using hc.comp hq

theorem simplexRaw_integral (U : ℝ) (v : ℤ → ℝ) (hU : v 0 ≤ U) (m : ℕ)
    (F : (ℤ → ℝ) → Gr A) (hF : GCD 0 F) (I : Finset ℤ) :
    simplexRaw U m F v I = ∫ t in orderedTimeSimplex m (U-v 0), F (putCuts v t) (I ∪ future m) := by
  induction m generalizing F I with
  | zero =>
    have hE : orderedTimeSimplex 0 (U-v 0) = univ := by ext t; simp [orderedTimeSimplex,Monotone]
    have hcut (t : Fin 0 → ℝ) : putCuts v t = v := by funext i; simp [putCuts]
    simp only [simplexRaw,hE,Measure.restrict_univ,hcut,future]
    rw [integral_const]
    have hm : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by simp [volume_pi]
    simp [Measure.real,hm]
  | succ m ih =>
    let S := orderedTimeSimplex m (U-v 0)
    let J := I ∪ future m
    let f (z : Fin (m+1) → ℝ) := F (putCuts v z) (I ∪ future (m+1))
    have hf : Continuous f := continuous_cutEvaluation F hF v _
    have hi : IntegrableOn f (orderedTimeSimplex (m+1) (U-v 0)) := hf.continuousOn.integrableOn_compact (isCompact_orderedTimeSimplex _ _)
    change simplexRaw U m (Concat.step U m F) v I = _
    rw [ih _ (Concat.gcd_step hF U m),integral_orderedTimeSimplex_snoc m (U-v 0) f hi]
    refine setIntegral_congr_fun (isCompact_orderedTimeSimplex m (U-v 0)).measurableSet fun t ht => ?_
    have hle : lastAbsolute m t ≤ U-v 0 := by
      by_cases hm : 0 < m
      · simpa [lastAbsolute,hm] using (ht.2 ⟨m-1,by omega⟩).2
      · simpa [lastAbsolute,hm] using sub_nonneg.mpr hU
    have hJ : insert (m+1 : ℤ) (I ∪ future m) = I ∪ future (m+1) := by
      ext i
      simp only [Finset.mem_insert,Finset.mem_union,future,Finset.mem_Ioc]
      push_cast
      by_cases h : i ∈ I <;> simp only [h,true_or,or_true,false_or] ; omega
    simp only [Concat.step,Gr.mk_apply,putCuts_last,f,Nat.cast_succ,hJ]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle]
    simp_rw [putCuts_snoc]
    have he := intervalIntegral.integral_comp_add_left (a := lastAbsolute m t) (b := U-v 0)
      (f := fun r : ℝ => F (Function.update (putCuts v t) (m+1 : ℤ) r) (I ∪ future (m+1))) (v 0)
    rw [show v 0+(U-v 0) = U by ring] at he
    exact he.symm

end Bost.Index
