module

public import Bost.LocallyCompact.CosetFitDirectionalJets
public import Bost.LocallyCompact.CosetGibbsJets

@[expose] public section

noncomputable section
open Set Metric
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An

variable {G : Type*} [Group G]

omit [Group G] in
theorem dirD_congr_of_support {U : Finset G} {A B : Type*} (F : (G →₀ ℝ) → A → ℝ) (K : (G →₀ ℝ) → B → ℝ)
    (J : List (G →₀ ℝ)) (P : G →₀ ℝ) (hP : P.support ⊆ U) (hJ : ∀ J₀ ∈ J, J₀.support ⊆ U)
    (a : A) (b : B) (he : ∀ Q : G →₀ ℝ, Q.support ⊆ U → F Q a = K Q b) :
    dirD F J P a = dirD K J P b := by
  induction J generalizing P with
  | nil => exact he _ hP
  | cons j J ih =>
    simp only [dirD]
    congr 1
    funext t
    apply ih
    · exact Finsupp.support_add.trans (Finset.union_subset hP
        (Finsupp.support_smul.trans (hJ j (by simp))))
    · intro j' hj'
      exact hJ j' (List.mem_cons_of_mem _ hj')

omit [Group G] in
theorem dirD_zero (J : List (G →₀ ℝ)) (P : G →₀ ℝ) :
    dirD (fun _ (_ : Unit) => (0:ℝ)) J P () = 0 := by
  induction J generalizing P with
  | nil => rfl
  | cons j J ih => simp only [dirD,ih,deriv_const]

theorem exists_cosetGibbs_directionalJet_bound {a b c : ℝ} (ha : 1/2 < a) (hab : a < b) (hbc : b ≤ c) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
      {r Λ : ℝ}, 0 < r → 0 ≤ Λ →
      (∀ z : X, (ball z (2*r)).Finite) → (∀ z : X, (ball z (4*r)).Finite) →
      ∀ (o : X) {N : ℕ}, (∀ z : X, (ball z (4*r)).ncard ≤ N) →
      ∀ (P : G →₀ ℝ), IsProb P → ∀ js : List (G × G), js.length = m →
      (∑ᶠ y, |dirD (fun P y => cosetGibbs r Λ a b c (P.mapDomain (· • o)) y)
        (js.map fun j => jump j.1 j.2) P y|) ≤ C*((1+Λ)*(1+N))^m := by
  obtain ⟨C,hC,hest⟩ := exists_gibbsProbability_score_jet_bound hab hbc m
  refine ⟨C,hC,fun {G X} _ _ _ {r Λ} hr hΛ h₂ h₄ o {N} hN P hP js hm => ?_⟩
  subst m
  let J := js.map fun j => jump j.1 j.2
  let U := P.support ∪ (J.toFinset.biUnion Finsupp.support)
  let δ := fun g : G => g • o
  let F := fun (Q : G →₀ ℝ) y => cosetGibbs r Λ a b c (Q.mapDomain δ) y
  have hPU : P.support ⊆ U := Finset.subset_union_left
  have hJU (j : G →₀ ℝ) (hj : j ∈ J) : j.support ⊆ U :=
    fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,List.mem_toFinset.mpr hj,hx⟩)
  obtain ⟨S,hS⟩ := centreScore_finite_support hr (U.image δ) h₂
  have hS' (Q : G →₀ ℝ) (hQ : Q.support ⊆ U) :
      Function.support (cosetWeight r Λ a b c (Q.mapDomain δ)) ⊆ S := by
    intro y hy
    by_contra hn
    have hz := hS (Q.mapDomain δ) (Finsupp.mapDomain_support.trans (Finset.image_subset_image hQ)) y hn
    exact hy (cosetWeight_zero hab (hz.trans_le (by linarith)))
  have hz (y : X) (hy : y ∉ S) : dirD F J P y = 0 := by
    have hZ (Q : G →₀ ℝ) (hQ : Q.support ⊆ U) : F Q y = 0 := by
      have hW : cosetWeight r Λ a b c (Q.mapDomain δ) y = 0 :=
        Function.notMem_support.mp (fun h => hy (hS' Q hQ h))
      simp [F,cosetGibbs,hW]
    have he := dirD_congr_of_support F (fun _ (_ : Unit) => (0:ℝ)) J P hPU hJU y () hZ
    exact he.trans (dirD_zero J P)
  let L := centreScoreLinear (G := G) r o S
  let p := L P
  let weight := fun (y : S) (x : S → ℝ) => gibbsProbability Λ c (scoreCutoff a b ∘ x) x (.inr y)
  have hchart (y : S) (Q : G →₀ ℝ) (hQ : Q.support ⊆ U) : F Q y.1 = weight y (L Q) := by
    have he : L Q = fun j => centreScore r (Q.mapDomain δ) j.1 := funext fun j => centreScoreLinear_apply r o S Q j
    change cosetGibbs r Λ a b c (Q.mapDomain δ) y.1 = gibbsProbability Λ c (scoreCutoff a b ∘ L Q) (L Q) (.inr y)
    rw [cosetGibbs_finset_eq _ S (hS' Q hQ) y,he]
    rfl
  have hp := isProb_mapDomain δ hP
  have hcount : (Finset.univ.filter fun y : S => p y ∈ Icc a b).card ≤ N := by
    let A := Finset.univ.filter fun y : S => p y ∈ Icc a b
    by_cases hA : A.Nonempty
    · obtain ⟨u,hu⟩ := hA
      have hsu : a ≤ centreScore r (P.mapDomain δ) u.1 := by
        rw [← centreScoreLinear_apply r o S P u]
        exact ((Finset.mem_filter.mp hu).2).1
      let B := (h₄ u.1).toFinset
      have hmap : MapsTo (Subtype.val : S → X) (A : Set S) B := by
        intro v hv
        have hsv : a ≤ centreScore r (P.mapDomain δ) v.1 := by
          rw [← centreScoreLinear_apply r o S P v]
          exact ((Finset.mem_filter.mp hv).2).1
        exact (h₄ u.1).mem_toFinset.mpr
          (centreScore_centres_close hr (P.mapDomain δ) hp.1 hp.2 (ha.trans_le hsv) (ha.trans_le hsu))
      exact (Finset.card_le_card_of_injOn _ hmap Subtype.val_injective.injOn).trans (by
        simpa only [B,ncard_eq_toFinset_card _ (h₄ u.1)] using hN u.1)
    · change A.card ≤ N
      rw [Finset.not_nonempty_iff_eq_empty.mp hA,Finset.card_empty]
      exact Nat.zero_le _
  have hF (y : S) : ContDiff ℝ ∞ (weight y) := by
    unfold weight gibbsProbability gibbsNormalizer gibbsRaw scoreCutoff
    apply ContDiff.div
    · exact ((Real.smoothTransition.contDiff.comp
        (((ContinuousLinearMap.proj y : (S → ℝ) →L[ℝ] ℝ).contDiff.sub contDiff_const).div_const _)).pow _).mul
        (by fun_prop)
    · exact ContDiff.sum fun i _ => by cases i <;> fun_prop
    · exact fun x => (gibbsNormalizer_pos Λ c (scoreCutoff a b ∘ x) x).ne'
  have hprod : (∏ j : Fin J.length, ‖L (J.get j)‖) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    let a := js.get ⟨j.val,by simpa [J] using j.isLt⟩
    simpa only [J,List.get_eq_getElem,List.getElem_map,a,L] using norm_centreScoreLinear_jump_le r o S a.1 a.2
  let U₀ := fun y => |dirD F J P y|
  have hU₀ : Function.support U₀ ⊆ (↑S : Set X) :=
    fun y h => Classical.byContradiction fun hn => h (by simp [U₀,hz y hn])
  change (∑ᶠ y, U₀ y) ≤ _
  rw [finsum_eq_sum_of_support_subset _ hU₀,← Finset.sum_coe_sort]
  refine (Finset.sum_le_sum (g := fun y : S => ‖iteratedFDeriv ℝ J.length (weight y) p‖)
    (fun y _ => ?_)).trans ?_
  · change |dirD F J P y.1| ≤ ‖iteratedFDeriv ℝ J.length (weight y) p‖
    rw [dirD_congr_of_support F (fun Q (_ : Unit) => weight y (L Q)) J P hPU hJU y.1 () (hchart y),
      dirD_comp_scoreLinear (weight y) (hF y) L J P]
    let Df := iteratedFDeriv ℝ J.length (weight y) p
    change ‖Df (fun j => L (J.get j))‖ ≤ ‖Df‖
    exact (Df.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg Df) hprod)
  · have hlen : J.length = js.length := List.length_map _
    rw [hlen]
    exact hest hΛ p hcount

end Bost.LocallyCompact
