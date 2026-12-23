module

public import Bost.LocallyCompact.CosetGibbsDirectionalJets

@[expose] public section

noncomputable section
open Set Metric
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]

theorem finsum_dirD_le_of_scoreChart (r : ℝ) (o : X) (S : Finset X) (U : Finset G)
    (P : G →₀ ℝ) (hP : P.support ⊆ U) (js : List (G × G))
    (hJ : ∀ j ∈ js.map (fun j => jump j.1 j.2), j.support ⊆ U)
    (f : (G →₀ ℝ) → X → ℝ) (g : S → (S → ℝ) → ℝ) (hg : ∀ y, ContDiff ℝ ∞ (g y))
    (hzero : ∀ (Q : G →₀ ℝ), Q.support ⊆ U → ∀ y ∉ S, f Q y = 0)
    (he : ∀ (y : S) (Q : G →₀ ℝ), Q.support ⊆ U → f Q y = g y (centreScoreLinear r o S Q)) :
    (∑ᶠ y, |dirD f (js.map fun j => jump j.1 j.2) P y|) ≤
      ∑ y, ‖iteratedFDeriv ℝ js.length (g y) (centreScoreLinear r o S P)‖ := by
  let J := js.map fun j => jump j.1 j.2
  let L := centreScoreLinear (G := G) r o S
  let R := fun y => |dirD f J P y|
  have hR : Function.support R ⊆ (↑S : Set X) := by
    intro y hy
    by_contra hn
    have hz := dirD_congr_of_support f (fun _ (_ : Unit) => (0:ℝ)) J P hP hJ y () (fun Q hQ => hzero Q hQ y hn)
    exact hy (by rw [show R y = |dirD f J P y| from rfl,hz,dirD_zero,abs_zero])
  have hprod : (∏ j : Fin J.length, ‖L (J.get j)‖) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    let a := js.get ⟨j.val,by simpa [J] using j.isLt⟩
    simpa only [J,List.get_eq_getElem,List.getElem_map,a,L] using norm_centreScoreLinear_jump_le r o S a.1 a.2
  have hlen : J.length = js.length := List.length_map _
  change (∑ᶠ y, R y) ≤ _
  rw [finsum_eq_sum_of_support_subset _ hR,← Finset.sum_coe_sort,← hlen]
  refine Finset.sum_le_sum fun y _ => ?_
  change |dirD f J P y.1| ≤ _
  rw [dirD_congr_of_support f (fun Q (_ : Unit) => g y (L Q)) J P hP hJ y.1 () (he y),
    dirD_comp_scoreLinear (g y) (hg y) L J P]
  let D := iteratedFDeriv ℝ J.length (g y) (L P)
  change ‖D (fun j => L (J.get j))‖ ≤ ‖D‖
  exact (D.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg D) hprod)

theorem card_scoreChart_ge_le {r a : ℝ} (hr : 0 < r) (ha : 1/2 < a) (o : X) (S : Finset X)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    (P : G →₀ ℝ) (hP : IsProb P) :
    (Finset.univ.filter (fun i : S => a ≤ centreScoreLinear r o S P i)).card ≤ N := by
  let A := Finset.univ.filter (fun i : S => a ≤ centreScoreLinear r o S P i)
  change A.card ≤ N
  by_cases hA : A.Nonempty
  · obtain ⟨u,hu⟩ := hA
    let B := (h₄ u.1).toFinset
    have hp := isProb_mapDomain (fun g : G => g • o) hP
    have hscore (i : S) (hi : i ∈ A) : 1/2 < centreScore r (P.mapDomain (· • o)) i.1 := by
      rw [← centreScoreLinear_apply r o S P i]
      exact ha.trans_le (Finset.mem_filter.mp hi).2
    have hmap : MapsTo (Subtype.val : S → X) (A : Set S) B := fun i hi => (h₄ u.1).mem_toFinset.mpr
      (centreScore_centres_close hr _ hp.1 hp.2 (hscore i hi) (hscore u hu))
    exact (Finset.card_le_card_of_injOn _ hmap Subtype.val_injective.injOn).trans (by
      simpa only [B,ncard_eq_toFinset_card _ (h₄ u.1)] using hN u.1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA,Finset.card_empty]
    exact Nat.zero_le _

end Bost.LocallyCompact
