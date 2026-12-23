module

public import Bost.Analytic.KasparovResolventEstimates
public import Bost.LocallyCompact.HaarModerateQuasicentral
public import Bost.LocallyCompact.HaarModerateResolvent

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology CStarAlgebra

namespace Bost.LocallyCompact

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ]

open OAI.Quasicentral Bost.Analytic

include μ in
omit [T2Space G] in
theorem exists_haarEquivariantQuasicentralContraction (J : OAI.Pureness.ClosedStarIdeal A)
    (hJ : ∀ g a, a ∈ J.ideal → α g a ∈ J.ideal)
    {K : Set G} (hK : IsCompact K) (F W : Finset A) (hW : ∀ x ∈ W, x ∈ J.ideal)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ J.ideal, 0 ≤ v ∧ v ≤ 1 ∧
      (∀ g ∈ K, ‖α g v-v‖ < ε) ∧ (∀ a ∈ F, ‖a*v-v*a‖ < ε) ∧ (∀ x ∈ W, ‖x-v*x‖ < ε) := by
  obtain ⟨w⟩ := exists_haarModerateWeight μ hK
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  let N := n+1
  have hN : 0 < N := Nat.succ_pos n
  have hN' : (N : ℝ)⁻¹ < ε := by simpa only [N,Nat.cast_succ,one_div] using hn
  let S : ℝ := ∑ x ∈ W, ‖x‖
  let t := 2*(S+1)/ε
  have hS : 0 ≤ S := Finset.sum_nonneg (fun x _ => norm_nonneg x)
  have ht : 0 ≤ t := by unfold t; positivity
  have hT (x : A) (hx : x ∈ W) : ‖x‖/(1+t) < ε/2 := by
    have hS' : ‖x‖ ≤ S := Finset.single_le_sum (fun z _ => norm_nonneg z) hx
    have he : (ε/2)*t = S+1 := by unfold t; field_simp
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [mul_add,mul_one,he]
    linarith
  let M := t*w.factor^N
  let δ := ε/(2*(M+1))
  have hM : 0 ≤ M := mul_nonneg ht (pow_nonneg (zero_le_one.trans w.factor_one_le) _)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨e,he,hF',hW'⟩ := w.exists_quasicentralAverageSequence α J hJ F W hW
  let H (k : ℕ) := w.averageAction α (e k)
  have hApproxF : ∀ᶠ k in atTop, ∀ a ∈ F, ‖a*H k-H k*a‖ < δ := by
    apply (eventually_all_finset F).mpr
    intro a ha
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (hF' a ha) δ hδ)
  have hApproxW : ∀ᶠ k in atTop, ∀ x ∈ W, ‖x-H k*x‖ < ε/2 := by
    apply (eventually_all_finset W).mpr
    intro x hx
    simpa only [dist_eq_norm,norm_sub_rev] using (Metric.tendsto_nhds.mp (hW' x hx) (ε/2) (by positivity))
  obtain ⟨k,hkF,hkW⟩ := (hApproxF.and hApproxW).exists
  let v := logarithmicAverage w.factor t (H k) N
  have hHp : 0 ≤ H k := w.averageAction_nonnegative α (he k).2.1
  refine ⟨v,w.logarithmicAverage_mem_ideal α J (he k).2.1 (fun g => hJ g _ (he k).1) ht N,
    logarithmicAverage_nonneg _ _ _ _,logarithmicAverage_le_one _ _ _ hN,?_,?_,?_⟩
  · exact fun g hg => (w.uniform_logarithmicAverage_invariance α (he k).2.1 ht N g hg).trans_lt hN'
  · intro a ha
    have hErr := norm_logarithmicAverage_commutator_le hHp w.factor_one_le ht hN a
    change ‖a*v-v*a‖ ≤ M*‖a*H k-H k*a‖ at hErr
    have hΔ : (M+1)*δ=ε/2 := by unfold δ; field_simp
    refine hErr.trans_lt ?_
    calc
      _ ≤ M*δ := mul_le_mul_of_nonneg_left (hkF a ha).le hM
      _ ≤ (M+1)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := hΔ
      _ < ε := by linarith
  · intro x hx
    rw [show x-v*x=(1-v)*x by rw [sub_mul,one_mul]]
    exact (norm_one_sub_logarithmicAverage_mul_le hHp w.factor_one_le ht hN x).trans_lt
      ((add_lt_add (hT x hx) (hkW x hx)).trans_eq (by ring))

end Bost.LocallyCompact
