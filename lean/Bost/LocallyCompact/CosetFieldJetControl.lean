module

public import Bost.LocallyCompact.CosetTerminalDirectionalJets
public import Bost.LocallyCompact.CosetJetProduct
public import Bost.An.Conn.VectorBound

@[expose] public section

noncomputable section
open Set Metric
open scoped Classical

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

private theorem sum_le_finsum_of_nonneg {I : Type*} (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hfinite : (Function.support f).Finite) (S : Finset I) :
    (∑ i ∈ S, f i) ≤ ∑ᶠ i, f i := by
  rw [finsum_eq_sum_of_support_subset _ (s := S ∪ hfinite.toFinset)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => hf i)
  · exact fun i hi => Finset.mem_union_right _ (hfinite.mem_toFinset.mpr hi)

private theorem support_abs_finite {I : Type*} (f : I → ℝ)
    (hfinite : (Function.support f).Finite) : (Function.support (fun i => |f i|)).Finite :=
  hfinite.subset fun i hi hx => hi (by simp [hx])

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]

private theorem cosetGibbs_LF {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (o : X) (Λ c : ℝ) :
    LF (fun y (P : G →₀ ℝ) => cosetGibbs r Λ a b c (P.mapDomain (· • o)) y) := by
  intro S
  obtain ⟨T,hT⟩ := centreScore_finite_support hr (S.image (· • o)) h₂
  refine ⟨T,fun P hP y hy => ?_⟩
  have hz := hT _ (Finsupp.mapDomain_support.trans (Finset.image_subset_image hP)) y hy
  simp [cosetGibbs,cosetWeight_zero hab (hz.trans_le ha)]

private theorem cosetFitCoordinate_finite {r : ℝ} (hr : 0 < r) (Λ : ℝ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (z : X) : (Function.support (cosetFitCoordinate hr Λ h₄ h₆ P z)).Finite := by
  refine (((finiteScoreBall h₆ z).finite_toSet.image some).insert none).subset ?_
  intro y hy
  cases y with
  | none => exact mem_insert _ _
  | some x =>
    apply mem_insert_of_mem
    apply mem_image_of_mem
    by_contra ht
    change x ∉ finiteScoreBall h₆ z at ht
    exact hy (by simp only [cosetFitCoordinate,dite_eq_right ht])

private theorem fitCoordinate_dirD_bound {r Λ : ℝ} (hr : 0 < r)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (o : X) (P : G →₀ ℝ) (z : X) (J : List (G →₀ ℝ)) {B : ℝ}
    (h : ∀ i : Option (finiteScoreBall h₆ z),
      |dirD (fun P i => cosetLocalFit hr Λ h₄ h₆ (P.mapDomain (· • o)) z i) J P i| ≤
        B*cosetLocalFit hr Λ h₄ h₆ (P.mapDomain (· • o)) z i) (y : Option X) :
    |dirD (fun P (xy : X × Option X) => cosetFitCoordinate hr Λ h₄ h₆
      (P.mapDomain (· • o)) xy.1 xy.2) J P (z,y)| ≤
        B*cosetFitCoordinate hr Λ h₄ h₆ (P.mapDomain (· • o)) z y := by
  let U := fun (P : G →₀ ℝ) (xy : X × Option X) => cosetFitCoordinate hr Λ h₄ h₆ (P.mapDomain (· • o)) xy.1 xy.2
  let V := fun (P : G →₀ ℝ) i => cosetLocalFit hr Λ h₄ h₆ (P.mapDomain (· • o)) z i
  change |dirD U J P (z,y)| ≤ _
  cases y with
  | none => rw [dirD_congr_coord U V J P (z,none) none (fun _ => rfl)]; exact h none
  | some x =>
    by_cases hx : x ∈ finiteScoreBall h₆ z
    · rw [dirD_congr_coord U V J P (z,some x) (some ⟨x,hx⟩) (fun _ => by simp only [U,V,cosetFitCoordinate,dite_eq_left hx])]
      simpa only [cosetFitCoordinate,dite_eq_left hx] using h (some ⟨x,hx⟩)
    · rw [dirD_congr_coord U (fun _ (_ : Unit) => (0:ℝ)) J P (z,some x) ()
        (fun _ => by simp only [U,cosetFitCoordinate,dite_eq_right hx]),dirD_zero]
      simp only [cosetFitCoordinate,dite_eq_right hx,mul_zero,abs_zero,le_refl]

theorem exists_terminalField_control (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
      {r : ℝ} (hr : 0 < r) (h₂ : ∀ z : X, (ball z (2*r)).Finite) (_ : ∀ z : X, (ball z (4*r)).Finite)
      (o : X) {N : ℕ}, (∀ z : X, (ball z (4*r)).ncard ≤ N) →
      Var.Control n (C*(1+N)^n) ((CosetSpatialField.terminalField hr h₂).pullback (G := G) o).Y := by
  choose A hA he using exists_centreSelect_directionalJet_bound
  let C := 1+∑ j ∈ Finset.range (n+1), A j
  have hc : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hA j)
  refine ⟨C,hc,fun {G X} _ _ _ _ {r} hr h₂ h₄ o {N} hN P hP js hj => ?_⟩
  have h₁ : A js.length ≤ C := (Finset.single_le_sum (f := A) (fun j _ => hA j)
    (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
  have hn : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact (he js.length hr h₂ h₄ o hN P hP js rfl).trans
    (mul_le_mul h₁ (pow_le_pow_right₀ hn hj) (by positivity) (zero_le_one.trans hc))

theorem exists_intermediateField_control (n : ℕ) :
    ∃ C : ℝ, ∃ d : ℕ, 1 ≤ C ∧
      ∀ {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
      {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ) (h₂ : ∀ z : X, (ball z (2*r)).Finite)
      (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
      (o : X) {N : ℕ}, (∀ z : X, (ball z (4*r)).ncard ≤ N) →
      Var.Control n (C*((1+Λ)*(1+N))^n*(1+Λ)^d)
        ((CosetSpatialField.intermediateField hr (zero_lt_one.trans_le hΛ) h₂ h₄ h₆).pullback (G := G) o).Y := by
  choose A hA ha using (fun j => exists_cosetGibbs_directionalJet_bound
    (by norm_num : (1/2:ℝ)<0.70) (by norm_num : (0.70:ℝ)<0.75) (by norm_num : (0.75:ℝ)≤0.80) j)
  choose B hB hb using (fun j => exists_cosetGibbs_directionalJet_bound
    (by norm_num : (1/2:ℝ)<0.55) (by norm_num : (0.55:ℝ)<0.60) (by norm_num : (0.60:ℝ)≤0.65) j)
  choose Q d hQ hq using exists_cosetLocalFit_directionalJet_bound
  let T := Finset.range (n+1)
  let A₀ := 1+∑ j ∈ T, A j
  let B₀ := 1+∑ j ∈ T, B j
  let Q₀ := 1+∑ j ∈ T, Q j
  let d₀ := ∑ j ∈ T, d j
  have hA₀ : 1 ≤ A₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hA j)
  have hB₀ : 1 ≤ B₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hB j)
  have hQ₀ : 1 ≤ Q₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => zero_le_one.trans (hQ j))
  let C := A₀+(2:ℝ)^n*B₀*Q₀
  have hC : 1 ≤ C := hA₀.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C,d₀,hC, fun {G X} _ _ _ _ {r Λ} hr hΛ h₂ h₄ h₆ o {N} hN P hP js hjs => ?_⟩
  let J := js.map fun j => jump j.1 j.2
  let D := (1+Λ)*(1+(N:ℝ))
  let H := (1+Λ)^d₀
  have hΛ₁ : 1 ≤ 1+Λ := le_add_of_nonneg_right (zero_le_one.trans hΛ)
  have hN₁ : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hΛ₁ hN₁
  have hH : 1 ≤ H := one_le_pow₀ hΛ₁
  let upper := fun (P : G →₀ ℝ) (y : X) => cosetGibbs r Λ 0.70 0.75 0.80 (P.mapDomain (· • o)) y
  let lower := fun (P : G →₀ ℝ) (y : X) => cosetGibbs r Λ 0.55 0.60 0.65 (P.mapDomain (· • o)) y
  let fit := fun (P : G →₀ ℝ) (xy : X×Option X) => cosetFitCoordinate hr Λ h₄ h₆ (P.mapDomain (· • o)) xy.1 xy.2
  let F := (CosetSpatialField.intermediateField hr (zero_lt_one.trans_le hΛ) h₂ h₄ h₆).pullback (G := G) o
  have hupper (S : Finset X) : (∑ y ∈ S, |dirD upper J P y|) ≤ A₀*D^n := by
    have hs : (Function.support (fun y => dirD upper J P y)).Finite :=
      (lf_dirD upper (cosetGibbs_LF hr (by norm_num) (by norm_num) h₂ o Λ 0.80) J).finite P
    have hbound : A js.length ≤ A₀ := (Finset.single_le_sum (f := A) (fun j _ => hA j)
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
    refine (sum_le_finsum_of_nonneg _ (fun _ => abs_nonneg _) (support_abs_finite _ hs) S).trans ?_
    exact (ha js.length hr (by positivity) h₂ h₄ o hN P hP js rfl).trans
      (mul_le_mul hbound (pow_le_pow_right₀ hD hjs) (by positivity) (zero_le_one.trans hA₀))
  have hlower (S : Finset X) (K : List (G →₀ ℝ)) (hK : K.Sublist J) :
      (∑ z ∈ S, |dirD lower K P z|) ≤ B₀*D^n := by
    obtain ⟨ks,hks,rfl⟩ := List.sublist_map_iff.mp hK
    have hk := hks.length_le.trans hjs
    have hs : (Function.support (fun z => dirD lower (ks.map fun j => jump j.1 j.2) P z)).Finite :=
      (lf_dirD lower (cosetGibbs_LF hr (by norm_num) (by norm_num) h₂ o Λ 0.65) _).finite P
    have hbound : B ks.length ≤ B₀ := (Finset.single_le_sum (f := B) (fun j _ => hB j)
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
    refine (sum_le_finsum_of_nonneg _ (fun _ => abs_nonneg _) (support_abs_finite _ hs) S).trans ?_
    exact (hb ks.length hr (by positivity) h₂ h₄ o hN P hP ks rfl).trans
      (mul_le_mul hbound (pow_le_pow_right₀ hD hk) (by positivity) (zero_le_one.trans hB₀))
  have hfit (K : List (G →₀ ℝ)) (hK : K.Sublist J) (xy : X×Option X) :
      |dirD fit K P xy| ≤ (Q₀*H)*fit P xy := by
    obtain ⟨ks,hks,rfl⟩ := List.sublist_map_iff.mp hK
    have hk := hks.length_le.trans hjs
    have hkT : ks.length ∈ T := Finset.mem_range.mpr (by omega)
    have hq' : Q ks.length ≤ Q₀ :=
      (Finset.single_le_sum (f := Q) (fun j _ => zero_le_one.trans (hQ j)) hkT).trans (le_add_of_nonneg_left zero_le_one)
    have hd' : d ks.length ≤ d₀ := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hkT
    obtain ⟨z,y⟩ := xy
    refine fitCoordinate_dirD_bound hr h₄ h₆ o P z _ (B := Q₀*H) (fun i => ?_) y
    exact (hq ks.length hr hΛ h₄ h₆ o z P ks rfl i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hq' (pow_le_pow_right₀ hΛ₁ hd') (by positivity) (zero_le_one.trans hQ₀))
      ((cosetLocalFit_mem hr Λ h₄ h₆ _ z).1 i))
  have hprod (S : Finset (X×Option X)) :
      (∑ xy ∈ S, |dirD (fun P xy => lower P xy.1 * fit P xy) J P xy|) ≤
        (2:ℝ)^n*(B₀*D^n)*(Q₀*H) := by
    let S₁ := S.image Prod.fst
    let S₂ := S.image Prod.snd
    have hsubset : S ⊆ S₁.product S₂ := fun xy hxy =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hxy,Finset.mem_image_of_mem _ hxy⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun xy _ _ => abs_nonneg _)).trans ?_
    refine (sum_abs_dirD_fiber_mul_le lower fit
      (fun z => sm_mapDomain (· • o) (F := fun U => cosetGibbs r Λ 0.55 0.60 0.65 U z)
        fun S => cosetGibbs_smooth hr (by norm_num) (by norm_num) h₂ S z)
      (fun xy => sm_mapDomain (· • o) (F := fun U => cosetFitCoordinate hr Λ h₄ h₆ U xy.1 xy.2)
        fun S => cosetFitCoordinate_smooth hr (zero_lt_one.trans_le hΛ) h₄ h₆ S xy.1 xy.2)
      J P S₁ S₂ (by positivity) (fun z => ?_) (hlower S₁) hfit).trans ?_
    · exact (sum_le_finsum_of_nonneg _ (cosetFitCoordinate_nonneg hr Λ h₄ h₆ _ z)
        (cosetFitCoordinate_finite hr Λ h₄ h₆ _ z) S₂).trans_eq (cosetFitCoordinate_sum hr Λ h₄ h₆ _ z)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by simpa [J] using hjs)) (by positivity)) (by positivity)
  have hfin : (Function.support (fun i : X ⊕ (X×Option X) => dirD F.Y J P i)).Finite :=
    (lf_dirD F.Y F.finite_supp J).finite P
  change (∑ᶠ i : X ⊕ (X×Option X), |dirD F.Y J P i|) ≤ C*D^n*H
  have hfini := support_abs_finite _ hfin
  let S : Finset (X ⊕ (X×Option X)) := hfini.toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun i hi => hfini.mem_toFinset.mpr hi)]
  conv_lhs => rw [← S.toLeft_disjSum_toRight]
  rw [Finset.sum_disjSum]
  have hl (y : X) : dirD F.Y J P (.inl y) = dirD upper J P y :=
    dirD_congr_coord _ _ _ _ _ _ (fun _ => rfl)
  have hr' (xy : X×Option X) : dirD F.Y J P (.inr xy) =
      dirD (fun P xy => lower P xy.1 * fit P xy) J P xy :=
    dirD_congr_coord _ _ _ _ _ _ (fun _ => rfl)
  simp_rw [hl,hr']
  refine (add_le_add (hupper S.toLeft) (hprod S.toRight)).trans ?_
  change A₀*D^n+(2:ℝ)^n*(B₀*D^n)*(Q₀*H) ≤ (A₀+(2:ℝ)^n*B₀*Q₀)*D^n*H
  have hh : A₀*D^n ≤ (A₀*D^n)*H := le_mul_of_one_le_right (by positivity) hH
  calc
    _ ≤ (A₀*D^n)*H+(2:ℝ)^n*(B₀*D^n)*(Q₀*H) :=
      add_le_add hh (le_refl _)
    _ = _ := by ring

end Bost.LocallyCompact
