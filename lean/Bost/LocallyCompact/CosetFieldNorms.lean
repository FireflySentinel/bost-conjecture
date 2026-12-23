module

public import Bost.LocallyCompact.CosetFieldFisher
public import Bost.LocallyCompact.CosetCurvatureRepresentation

@[expose] public section

noncomputable section
open Set Metric MeasureTheory Function
open scoped Classical ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Cn

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

def fitLabelEmbedding {r : ℝ} (T : Finset X) (h₆ : ∀ z : X, (ball z (6*r)).Finite) :
    (T ⊕ FitIndex T h₆) ↪ (X ⊕ (X × Option X)) where
  toFun := Sum.elim (fun y => Sum.inl y.1) (fun j => Sum.inr (j.1.1,j.2.map Subtype.val))
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      | inr b => contradiction
    | inr a =>
      cases b with
      | inl b => contradiction
      | inr b =>
        obtain ⟨a,u⟩ := a
        obtain ⟨b,v⟩ := b
        have hb : a = b := Subtype.ext (congrArg Prod.fst (Sum.inr.inj h))
        subst b
        have huv := congrArg Prod.snd (Sum.inr.inj h)
        have hv : u = v := by cases u <;> cases v <;> simp_all
        subst v
        rfl

private theorem intermediateField_apply_chart {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (T : Finset X) (P : X →₀ ℝ)
    (i : T ⊕ FitIndex T h₆) :
    (CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆).field P (fitLabelEmbedding T h₆ i) =
      Sum.elim (fun y : T => cosetGibbs r Λ 0.70 0.75 0.80 P y.1)
        (fun j : FitIndex T h₆ => cosetGibbs r Λ 0.55 0.60 0.65 P j.1.1 *
          cosetLocalFit hr Λ h₄ h₆ P j.1.1 j.2) i := by
  cases i with
  | inl i => rfl
  | inr i =>
    obtain ⟨z,h⟩ := i
    cases h with
    | none => rfl
    | some x =>
      change cosetGibbs r Λ 0.55 0.60 0.65 P z.1 *
        (if h : x.1 ∈ finiteScoreBall h₆ z.1 then cosetLocalFit hr Λ h₄ h₆ P z.1 (some ⟨x.1,h⟩) else 0) =
        cosetGibbs r Λ 0.55 0.60 0.65 P z.1 * cosetLocalFit hr Λ h₄ h₆ P z.1 (some x)
      rw [dite_eq_left x.2]

private theorem intermediateField_support {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (T : Finset X) (P : X →₀ ℝ)
    (hu : support (cosetWeight r Λ 0.70 0.75 0.80 P) ⊆ T)
    (hd : support (cosetWeight r Λ 0.55 0.60 0.65 P) ⊆ T) :
    support ((CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆).field P)
      ⊆ Finset.univ.map (fitLabelEmbedding T h₆) := by
  intro x hx
  cases x with
  | inl y =>
    have hy : y ∈ T := hu (fun h => hx (by change cosetGibbs r Λ 0.70 0.75 0.80 P y = 0; simp [cosetGibbs,h]))
    exact Finset.mem_map.mpr ⟨Sum.inl ⟨y,hy⟩,Finset.mem_univ _,rfl⟩
  | inr zx =>
    obtain ⟨z,x⟩ := zx
    have hz : z ∈ T := hd (fun h => hx (by
      change cosetGibbs r Λ 0.55 0.60 0.65 P z * cosetFitCoordinate hr Λ h₄ h₆ P z x = 0
      simp [cosetGibbs,h]))
    cases x with
    | none => exact Finset.mem_map.mpr ⟨Sum.inr ⟨⟨z,hz⟩,none⟩,Finset.mem_univ _,rfl⟩
    | some x =>
      have h : x ∈ finiteScoreBall h₆ z := by
        by_contra h
        exact hx (by
          change cosetGibbs r Λ 0.55 0.60 0.65 P z * cosetFitCoordinate hr Λ h₄ h₆ P z (some x) = 0
          simp [cosetFitCoordinate,h])
      exact Finset.mem_map.mpr ⟨Sum.inr ⟨⟨z,hz⟩,some ⟨x,h⟩⟩,Finset.mem_univ _,rfl⟩

omit [IsIsometricSMul G X] in
private theorem sum_le_finsum_of_support_subset {I : Type*} (T : Finset I) {f : I → ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : (support f).Finite) : ∑ i ∈ T, f i ≤ ∑ᶠ i, f i := by
  rw [finsum_eq_sum_of_support_subset _ (s := T ∪ h.toFinset)
    (fun i hi => Finset.mem_union_right _ (h.mem_toFinset.mpr hi))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => hf i)

theorem intermediateField_mass {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (P : X →₀ ℝ) (T : Finset (X ⊕ (X × Option X))) :
    (∑ i : T, (CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆).field P i.1) ≤ 2 := by
  let F := CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆
  obtain ⟨U,hU⟩ := centreScore_finite_support hr P.support h₂
  have hU₀ {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) :
      support (cosetWeight r Λ a b c P) ⊆ U := by
    intro y hy
    by_contra! h
    exact hy (cosetWeight_zero hab ((hU P Subset.rfl y h).trans_le ha))
  have hF := intermediateField_support (G := G) hr hΛ h₂ h₄ h₆ U P
    (hU₀ (by norm_num) (by norm_num)) (hU₀ (by norm_num) (by norm_num))
  have hn (i) : 0 ≤ F.field P i := by
    cases i with
    | inl y => exact cosetGibbs_nonneg r Λ 0.70 0.75 0.80 P y
    | inr zx =>
      exact mul_nonneg (cosetGibbs_nonneg r Λ 0.55 0.60 0.65 P zx.1)
        (cosetFitCoordinate_nonneg hr Λ h₄ h₆ P zx.1 zx.2)
  change (∑ i : T, F.field P i.1) ≤ 2
  rw [Finset.sum_coe_sort (f := F.field P)]
  refine (sum_le_finsum_of_support_subset T hn (Finset.finite_toSet _ |>.subset hF)).trans ?_
  rw [finsum_eq_sum_of_support_subset _ hF,Finset.sum_map]
  change (∑ i : U ⊕ FitIndex U h₆,
    (CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆).field P (fitLabelEmbedding U h₆ i)) ≤ 2
  simp_rw [intermediateField_apply_chart (G := G) hr hΛ h₂ h₄ h₆]
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [Sum.elim_inl,Sum.elim_inr]
  have hh (z : U) : (∑ x : Option (finiteScoreBall h₆ z.1),
      cosetGibbs r Λ 0.55 0.60 0.65 P z.1*cosetLocalFit hr Λ h₄ h₆ P z.1 x) =
      cosetGibbs r Λ 0.55 0.60 0.65 P z.1 := by
    rw [← Finset.mul_sum,(cosetLocalFit_mem hr Λ h₄ h₆ P z.1).2,mul_one]
  simp_rw [hh]
  have hbnd {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) : (∑ y : U, cosetGibbs r Λ a b c P y.1) ≤ 1 := by
    have hz : support (cosetGibbs r Λ a b c P) ⊆ U := fun y hy =>
      hU₀ (c := c) ha hab (fun h => hy (by simp [cosetGibbs,h]))
    rw [Finset.sum_coe_sort (f := cosetGibbs r Λ a b c P),← finsum_eq_sum_of_support_subset _ hz]
    exact cosetGibbs_sum_le_one ..
  linarith [hbnd (a := 0.70) (b := 0.75) (c := 0.80) (by norm_num) (by norm_num),
    hbnd (a := 0.55) (b := 0.60) (c := 0.65) (by norm_num) (by norm_num)]

theorem intermediateField_fisher_of_score_bound {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (P : X →₀ ℝ) (hP : IsProb P) (x y : X)
    {D₀ : ℝ} (hscore : ∀ z, |centreWindow r x z-centreWindow r y z| ≤ D₀)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    (T : Finset (X ⊕ (X × Option X))) :
    let F := (CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆).field
    (∑ i : T, (Dd (jump x y) (fun Q => F Q i.1) P)^2/F P i.1) ≤
      (16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ))+(17/4)*Λ^2)*(D₀)^2 := by
  dsimp only
  let F := (CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆).field
  let f := fun i => (Dd (jump x y) (fun Q => F Q i) P)^2/F P i
  obtain ⟨S,hS₁,hS₂,hF⟩ := exists_fittedField_fisher_jump_bound_of_score_bound hr hΛ h₂ h₄ h₆ P hP x y hscore hN hB hcutU hcutD
  have hs : support (F P) ⊆ Finset.univ.map (fitLabelEmbedding S h₆) :=
    intermediateField_support (G := G) hr hΛ h₂ h₄ h₆ S P
      (by simpa only [zero_smul,add_zero] using hS₁ 0)
      (by simpa only [zero_smul,add_zero] using hS₂ 0)
  have hf : support f ⊆ Finset.univ.map (fitLabelEmbedding S h₆) :=
    fun i hi => hs (fun h => hi (by change _ / F P i = 0; rw [h,div_zero]))
  have hn (i) : 0 ≤ f i :=
    div_nonneg (sq_nonneg _) ((CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆).nonneg P hP i)
  change (∑ i : T, f i.1) ≤ _
  rw [Finset.sum_coe_sort (f := f)]
  refine (sum_le_finsum_of_support_subset T hn (Finset.finite_toSet _ |>.subset hf)).trans ?_
  rw [finsum_eq_sum_of_support_subset _ hf,Finset.sum_map]
  change (∑ i : S ⊕ FitIndex S h₆, (Dd (jump x y) (fun Q => F Q (fitLabelEmbedding S h₆ i)) P)^2 /
    F P (fitLabelEmbedding S h₆ i)) ≤ _
  simpa only [F,intermediateField_apply_chart (G := G) hr hΛ h₂ h₄ h₆] using hF

theorem intermediateField_fisher {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (P : X →₀ ℝ) (hP : IsProb P) (x y : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (hcutU : ∀ t, |deriv (scoreCutoff 0.70 0.75) t| ≤ B)
    (hcutD : ∀ t, |deriv (scoreCutoff 0.55 0.60) t| ≤ B)
    (T : Finset (X ⊕ (X × Option X))) :
    let F := (CosetSpatialField.intermediateField (G := G) hr hΛ h₂ h₄ h₆).field
    (∑ i : T, (Dd (jump x y) (fun Q => F Q i.1) P)^2/F P i.1) ≤
      (16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ))+(17/4)*Λ^2)*(dist x y/r)^2 :=
  intermediateField_fisher_of_score_bound hr hΛ h₂ h₄ h₆ P hP x y (centreWindow_diff_le hr x y) hN hB hcutU hcutD T

end Bost.LocallyCompact
