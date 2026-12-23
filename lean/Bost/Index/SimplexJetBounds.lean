module

public import Bost.Index.SimplexDuration
public import Bost.Index.ConcatBounds
public import Bost.Index.VectorJetBounds
public import OAI.Analysis.Conductivity.Variational.CompactParametricIntegral

@[expose] public section

noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

def putFib (m : ℕ) (i : ℤ) : Finset ℤ :=
  if i = 0 then Finset.Icc 0 m else if 0 < i ∧ i ≤ m then ∅ else {i}

theorem putFib_card (m : ℕ) (i : ℤ) : (putFib m i).card ≤ m+1 := by
  unfold putFib
  split_ifs with h₁ h₂
  · rw [Int.card_Icc]; omega
  · simp
  · simp

theorem putCuts_update {m : ℕ} (v : ℤ → ℝ) (t : Fin m → ℝ) (i : ℤ) (s : ℝ) :
    putCuts (update v i s) t = updateFinset (putCuts v t) (putFib m i) (fun j => putCuts v t j+(s-v i)) := by
  funext j
  by_cases hj : 0 < j ∧ j ≤ m
  · by_cases hi : i = 0
    · subst i
      have hj' : j ∈ Finset.Icc (0:ℤ) m := Finset.mem_Icc.mpr ⟨hj.1.le,hj.2⟩
      simp [putCuts,hj,putFib,hj',updateFinset]; ring
    · have hij : j ∉ putFib m i := by
        unfold putFib
        rw [ite_eq_right hi]
        split_ifs with h
        · simp
        · exact fun hh => h ((Finset.mem_singleton.mp hh) ▸ hj)
      simp [putCuts,hj,updateFinset,hij,update_of_ne (Ne.symm hi)]
  · by_cases hi : i=j
    · subst i
      have hh : j ∈ putFib m j := by
        by_cases hz : j=0
        · simp [putFib,hz]
        · simp [putFib,hz,hj]
      simp [putCuts,hj,updateFinset,hh]
    · have hh : j ∉ putFib m i := by
        by_cases hz : i = 0
        · subst i
          simp only [putFib,ite_eq_left,Finset.mem_Icc]
          omega
        · unfold putFib
          rw [ite_eq_right hz]
          split_ifs <;> simp [Ne.symm hi]
      simp [putCuts,hj,updateFinset,hh,update_of_ne (Ne.symm hi)]

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem pd_putCuts {m : ℕ} {f : (ℤ → ℝ) → E} (hf : CD 1 f) (v : ℤ → ℝ) (t : Fin m → ℝ) (i : ℤ) :
    pd i (fun w => f (putCuts w t)) v = ∑ j ∈ putFib m i, pd j f (putCuts v t) := by
  let S := putFib m i
  let w := putCuts v t
  let p (s : ℝ) (j : S) := w j+(s-v i)
  have hp : HasDerivAt p (fun _ => 1) (v i) := hasDerivAt_pi.mpr fun j => by
    dsimp [p]
    simpa using ((hasDerivAt_id' (v i)).sub_const (v i)).const_add (w j)
  have hbase : updateFinset w S (p (v i)) = w := by
    simp only [p,sub_self,add_zero]; exact updateFinset_self S w
  have hd := ((hf S w).differentiable one_ne_zero (p (v i))).hasFDerivAt.comp_hasDerivAt (v i) hp
  unfold pd
  simp only [putCuts_update]
  refine hd.deriv.trans ?_
  have he : (fun _ : S => (1:ℝ)) = ∑ j : S, Pi.single j 1 := by funext j; simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum,← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := hf.pd_eq_fderiv le_rfl j.2 w (p (v i))
  rw [hbase] at h
  exact h.symm

omit [CompleteSpace E] in
theorem cd_putCuts_joint {m : ℕ} {f : (ℤ → ℝ) → E} (hf : CD ∞ f) (S : Finset ℤ) (v : ℤ → ℝ) :
    ContDiff ℝ ∞ fun z : (S → ℝ) × (Fin m → ℝ) => f (putCuts (updateFinset v S z.1) z.2) := by
  let T := S ∪ future m
  apply hf.contDiff_comp T v
  · intro z i hi
    have hi₁ : i ∉ S := fun h => hi (Finset.mem_union_left _ h)
    have hi₂ : ¬ (0 < i ∧ i ≤ m) := fun h => hi (Finset.mem_union_right _ (by simpa [future] using h))
    simp [putCuts,hi₁,hi₂,updateFinset]
  · intro i hi
    unfold putCuts
    split
    · exact ((contDiff_updateFinset_apply S v 0).comp contDiff_fst).add ((contDiff_pi.mp contDiff_id _).comp contDiff_snd)
    · exact (contDiff_updateFinset_apply S v i).comp contDiff_fst

omit [CompleteSpace E] in
theorem cd_putCuts {m : ℕ} {f : (ℤ → ℝ) → E} (hf : CD ∞ f) (t : Fin m → ℝ) : CD ∞ (fun w => f (putCuts w t)) :=
  fun S v => (cd_putCuts_joint hf S v).comp (contDiff_id.prodMk contDiff_const)

theorem cd_integral_putCuts {m : ℕ} {f : (ℤ → ℝ) → E} (hf : CD ∞ f) (B : ℝ) :
    CD ∞ (fun v => ∫ t in orderedTimeSimplex m B, f (putCuts v t)) := fun S v =>
  OAI.ScalarConductivity.contDiff_compact_integral (μ := volume) (cd_putCuts_joint hf S v) (isCompact_orderedTimeSimplex m B)

omit [CompleteSpace E] in
theorem pd_integral_putCuts {m : ℕ} {f : (ℤ → ℝ) → E} (hf : CD ∞ f) (B : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    pd i (fun w => ∫ t in orderedTimeSimplex m B, f (putCuts w t)) v =
      ∑ j ∈ putFib m i, ∫ t in orderedTimeSimplex m B, pd j f (putCuts v t) := by
  let S := orderedTimeSimplex m B
  let μ := (volume : Measure (Fin m → ℝ)).restrict S
  let g (z : ℝ × (Fin m → ℝ)) := f (putCuts (update v i z.1) z.2)
  let d (z : ℝ × (Fin m → ℝ)) := ∑ j ∈ putFib m i, pd j f (putCuts (update v i z.1) z.2)
  let U : Finset ℤ := {i}
  let p (z : ℝ × (Fin m → ℝ)) : (U → ℝ) × (Fin m → ℝ) := (fun _ => z.1,z.2)
  have hp : ContDiff ℝ ∞ p := (contDiff_pi.mpr fun _ => contDiff_fst).prodMk contDiff_snd
  have he (s : ℝ) : updateFinset v U (fun _ => s) = update v i s := by
    funext j
    by_cases h : j=i <;> simp [updateFinset,U,h]
  have hg : Continuous g := by
    have hh := ((cd_putCuts_joint hf U v).comp hp).continuous
    simpa only [p,he,g,Function.comp_def] using hh
  have hdj (j : ℤ) : Continuous (fun z : ℝ × (Fin m → ℝ) => pd j f (putCuts (update v i z.1) z.2)) := by
    have hh := ((cd_putCuts_joint (hf.pd (by simp) j) U v).comp hp).continuous
    simpa only [p,he,Function.comp_def] using hh
  have hd : Continuous d := continuous_finsetSum _ (fun j _ => hdj j)
  have hder (z : ℝ) (t : Fin m → ℝ) : HasDerivAt (fun u => g (u,t)) (d (z,t)) z := by
    have h := (cd_putCuts hf t).hasDerivAt_update (by simp : (1:WithTop ℕ∞) ≤ ∞) i v z
    have heq := pd_putCuts (hf.of_le (by simp)) (update v i z) t i
    rw [heq] at h
    exact h
  have hgi (z : ℝ) : Integrable (fun t => g (z,t)) μ :=
    (hg.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact (isCompact_orderedTimeSimplex m B)
  have hdi (z : ℝ) : Integrable (fun t => d (z,t)) μ :=
    (hd.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact (isCompact_orderedTimeSimplex m B)
  have hS := isCompact_orderedTimeSimplex m B
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (v i) 1).prod hS).exists_bound_of_continuousOn hd.continuousOn
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun z t => g (z,t)) (F' := fun z t => d (z,t)) (bound := fun _ => M)
    (closedBall_mem_nhds (v i) (by norm_num : 0 < (1:ℝ)))
    (Eventually.of_forall fun z => (hgi z).aestronglyMeasurable) (hgi (v i)) (hdi (v i)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ := volume) hS.measurableSet] with t ht z hz; exact hM (z,t) ⟨hz,ht⟩)
    (integrable_const M) (Eventually.of_forall fun t z _ => hder z t)).2.deriv
  have h' : pd i (fun w => ∫ t in S, f (putCuts w t)) v = ∫ t in S, ∑ j ∈ putFib m i, pd j f (putCuts v t) := by
    simpa only [g,d,update_eq_self,Gr.pd,S,μ] using h
  rw [h',integral_finsetSum]
  intro j _
  have hc := (hdj j |>.comp (continuous_const.prodMk continuous_id (f := fun _ : Fin m → ℝ => v i))).continuousOn.integrableOn_compact (μ := volume) hS
  simpa only [Function.comp_def,update_eq_self,id_eq,IntegrableOn,S] using hc

theorem clockJet_integral_putCuts_bound {m : ℕ} {f : (ℤ → ℝ) → E} (hf : CD ∞ f) (B : ℝ) (L : List ℤ) (v : ℤ → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ t ∈ orderedTimeSimplex m B, ∀ K : List ℤ, K.length ≤ L.length → ‖clockJet K f (putCuts v t)‖ ≤ M) :
    ‖clockJet L (fun w => ∫ t in orderedTimeSimplex m B, f (putCuts w t)) v‖ ≤
      (m+1:ℝ)^L.length*M*(volume : Measure (Fin m → ℝ)).real (orderedTimeSimplex m B) := by
  induction L using List.reverseRecOn generalizing f with
  | nil =>
    simp only [clockJet,List.length_nil,pow_zero,one_mul]
    rw [← measureReal_restrict_apply_univ]
    have hS := isCompact_orderedTimeSimplex m B
    let : IsFiniteMeasure (volume.restrict (orderedTimeSimplex m B)) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
    exact norm_integral_le_of_norm_le_const (by
      filter_upwards [ae_restrict_mem (μ := volume) (isCompact_orderedTimeSimplex m B).measurableSet] with t ht
      exact h t ht [] (by simp))
  | append_singleton L i ih =>
    rw [clockJet_append]
    change ‖clockJet L (pd i (fun w => ∫ t in orderedTimeSimplex m B, f (putCuts w t))) v‖ ≤ _
    rw [show pd i (fun w => ∫ t in orderedTimeSimplex m B, f (putCuts w t)) = fun w =>
      ∑ j ∈ putFib m i, ∫ t in orderedTimeSimplex m B, pd j f (putCuts w t) from funext (fun w => pd_integral_putCuts hf B w i)]
    rw [clockJet_sum_vector _ L _ (fun j _ => cd_integral_putCuts (hf.pd (by simp) j) B)]
    have ht (j : ℤ) := ih (hf.pd (by simp) j) (fun t ht K hK => by
      rw [← show clockJet [j] f = pd j f from rfl,← clockJet_append]
      exact h t ht (K++[j]) (by simpa using hK))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ht j).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,List.length_append,List.length_singleton,pow_succ]
    have hc : ((putFib m i).card:ℝ) ≤ (m+1:ℝ) := by exact_mod_cast putFib_card m i
    calc
      _ ≤ (m+1:ℝ)*((m+1:ℝ)^L.length*M*(volume : Measure (Fin m → ℝ)).real (orderedTimeSimplex m B)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring

end Calculus

theorem orderedTimeSimplex_volume_le (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (volume : Measure (Fin m → ℝ)).real (orderedTimeSimplex m B) ≤ B^m/m.factorial := by
  let F : (ℤ → ℝ) → Gr ℝ := fun _ => ⟨fun _ => 1⟩
  have h₁ := simplexRaw_norm_le' (U := B) (v := 0) (by simpa using hB) m F 0 (fun _ => 1) (fun _ => zero_le_one)
    (fun w K _ _ => by simp [F]) ∅
  have he := simplexRaw_integral B (0:ℤ → ℝ) (by simpa using hB) m F (GCD.const _) ∅
  simp only [Pi.zero_apply,sub_zero,F,integral_const,smul_eq_mul,mul_one] at he
  rw [measureReal_restrict_apply_univ] at he
  rw [he,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] at h₁
  simpa using h₁

end Bost.Index
