module

public import Bost.LocallyCompact.CosetScoreJetChart
public import Bost.LocallyCompact.CosetTerminalJets

@[expose] public section

noncomputable section
open Set Metric
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An

theorem exists_centreSelect_directionalJet_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
      {r : ℝ}, 0 < r → (∀ z : X, (ball z (2*r)).Finite) → (∀ z : X, (ball z (4*r)).Finite) →
      ∀ (o : X) {N : ℕ}, (∀ z : X, (ball z (4*r)).ncard ≤ N) → ∀ (P : G →₀ ℝ), IsProb P →
      ∀ js : List (G × G), js.length = m →
      (∑ᶠ y, |dirD (fun P y => centreSelect r (P.mapDomain (· • o)) y)
        (js.map fun j => jump j.1 j.2) P y|) ≤ C*(1+N)^m := by
  obtain ⟨C,hC,hest⟩ := exists_terminalScoreProbability_jet_bound m
  refine ⟨C,hC,fun {G X} _ _ _ {r} hr h₂ h₄ o {N} hN P hP js hm => ?_⟩
  subst m
  let J := js.map fun j => jump j.1 j.2
  let U := P.support ∪ (J.toFinset.biUnion Finsupp.support)
  let δ := fun g : G => g • o
  let F := fun (Q : G →₀ ℝ) y => centreSelect r (Q.mapDomain δ) y
  have hPU : P.support ⊆ U := Finset.subset_union_left
  have hJU (j : G →₀ ℝ) (hj : j ∈ J) : j.support ⊆ U :=
    fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,List.mem_toFinset.mpr hj,hx⟩)
  obtain ⟨S,hS⟩ := centreScore_finite_support hr (U.image δ) h₂
  have hoff (Q : G →₀ ℝ) (hQ : Q.support ⊆ U) (y : X) (hy : y ∉ S) :
      centreScore r (Q.mapDomain δ) y = 0 :=
    hS (Q.mapDomain δ) (Finsupp.mapDomain_support.trans (Finset.image_subset_image hQ)) y hy
  have hzero (Q : G →₀ ℝ) (hQ : Q.support ⊆ U) (y : X) (hy : y ∉ S) : F Q y = 0 :=
    centreSelect_zero (by rw [hoff Q hQ y hy]; norm_num)
  have hchart (y : S) (Q : G →₀ ℝ) (hQ : Q.support ⊆ U) :
      F Q y.1 = terminalScoreProbability (centreScoreLinear r o S Q) y := by
    have hsupport : Function.support (centreNumerator r (Q.mapDomain δ)) ⊆ ↑S :=
      fun t ht => Classical.byContradiction fun h => ht (centreNumerator_zero (by rw [hoff Q hQ t h]; norm_num))
    have hterm (i : S) : centreNumerator r (Q.mapDomain δ) i.1 = (scoreCutoff 0.58 0.69 (centreScoreLinear r o S Q i))^2 := by
      rw [centreScoreLinear_apply]
      unfold centreNumerator scoreCutoff
      norm_num [δ]
    unfold F centreSelect terminalScoreProbability
    rw [finsum_eq_sum_of_support_subset _ hsupport,← Finset.sum_coe_sort]
    simp_rw [hterm]
    rfl
  exact (finsum_dirD_le_of_scoreChart r o S U P hPU js hJU F _ contDiff_terminalScoreProbability hzero hchart).trans
    (hest _ (card_scoreChart_ge_le hr (by norm_num) o S h₄ hN P hP))

end Bost.LocallyCompact
