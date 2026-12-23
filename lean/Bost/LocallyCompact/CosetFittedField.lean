module

public import Bost.LocallyCompact.CosetFitEquivariance
public import Bost.LocallyCompact.CosetEntropySmooth
public import Bost.LocallyCompact.CosetGibbsField
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Sum

@[expose] public section

noncomputable section
open Set Metric
open scoped ContDiff Classical

namespace Bost.LocallyCompact

open Bost.An

variable {X : Type*} [PseudoMetricSpace X]

def finiteScoreBall {r : ℝ} (h : ∀ z : X, (ball z r).Finite) (z : X) : Finset X := (h z).toFinset

@[simp] theorem mem_finiteScoreBall {r : ℝ} (h : ∀ z : X, (ball z r).Finite) (z x : X) :
    x ∈ finiteScoreBall h z ↔ dist x z < r := by simp [finiteScoreBall]

instance nonempty_finiteScoreBall {r : ℝ} [Fact (0 < r)]
    (h : ∀ z : X, (ball z r).Finite) (z : X) : Nonempty (finiteScoreBall h z) :=
  ⟨⟨z, (mem_finiteScoreBall h z z).mpr (by rw [dist_self]; exact Fact.out)⟩⟩

def cosetLocalFit {r : ℝ} (hr : 0 < r) (Λ : ℝ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (z : X) : Option (finiteScoreBall h₆ z) → ℝ := by
  letI : Fact (0 < 4*r) := ⟨by positivity⟩
  exact entropyMinimizer Λ (scoreTable r (finiteScoreBall h₄ z) (finiteScoreBall h₆ z))
    (fun y => centreScore r P y.1)

theorem cosetLocalFit_mem {r : ℝ} (hr : 0 < r) (Λ : ℝ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (z : X) : cosetLocalFit hr Λ h₄ h₆ P z ∈ probabilityWeights (Option (finiteScoreBall h₆ z)) := by
  let : Fact (0 < 4*r) := ⟨by positivity⟩
  exact entropyMinimizer_mem Λ (scoreTable r (finiteScoreBall h₄ z) (finiteScoreBall h₆ z))
    (fun y => centreScore r P y.1)

theorem cosetLocalFit_error {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (hP : IsProb P) (z : X) (y : finiteScoreBall h₄ z) :
    |scoreTable r (finiteScoreBall h₄ z) (finiteScoreBall h₆ z) (cosetLocalFit hr Λ h₄ h₆ P z) y -
        centreScore r P y.1| ≤
      (Real.log (2*Fintype.card (finiteScoreBall h₄ z)) + Real.log (Fintype.card (Option (finiteScoreBall h₆ z))))/Λ := by
  let : Fact (0 < 4*r) := ⟨by positivity⟩
  exact entropyMinimizer_scoreTable_error hr hΛ P hP.1 hP.2 z _ _
    (fun x => (mem_finiteScoreBall h₄ z x).mp) (fun x => (mem_finiteScoreBall h₆ z x).mpr) y

theorem cosetLocalFit_smooth {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (S : Finset X) (z : X) :
    ContDiff ℝ ∞ fun u : S → ℝ => cosetLocalFit hr Λ h₄ h₆ (emb S u) z := by
  let : Fact (0 < 4*r) := ⟨by positivity⟩
  exact (contDiff_entropyMinimizer hΛ (scoreTable r (finiteScoreBall h₄ z) (finiteScoreBall h₆ z))).comp
    (contDiff_pi.mpr fun y => centreScore_smooth_coords r S y.1)

def cosetFitCoordinate {r : ℝ} (hr : 0 < r) (Λ : ℝ) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (P : X →₀ ℝ) (z : X) : Option X → ℝ
  | none => cosetLocalFit hr Λ h₄ h₆ P z none
  | some x => if h : x ∈ finiteScoreBall h₆ z then cosetLocalFit hr Λ h₄ h₆ P z (some ⟨x,h⟩) else 0

theorem cosetFitCoordinate_nonneg {r : ℝ} (hr : 0 < r) (Λ : ℝ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (z : X) (x : Option X) : 0 ≤ cosetFitCoordinate hr Λ h₄ h₆ P z x := by
  cases x with
  | none => exact (cosetLocalFit_mem hr Λ h₄ h₆ P z).1 none
  | some x =>
    simp only [cosetFitCoordinate]
    split_ifs with h
    · exact (cosetLocalFit_mem hr Λ h₄ h₆ P z).1 (some ⟨x,h⟩)
    · exact le_rfl

theorem cosetFitCoordinate_sum {r : ℝ} (hr : 0 < r) (Λ : ℝ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (z : X) : (∑ᶠ h, cosetFitCoordinate hr Λ h₄ h₆ P z h) = 1 := by
  let C := finiteScoreBall h₆ z
  let f : Option C ↪ Option X := ⟨Option.map Subtype.val,fun x y h => by
    cases x <;> cases y <;> simp_all⟩
  have hs : Function.support (cosetFitCoordinate hr Λ h₄ h₆ P z) ⊆ Finset.univ.map f := by
    intro x hx
    apply Finset.mem_map.mpr
    cases x with
    | none => exact ⟨none,Finset.mem_univ _,rfl⟩
    | some x =>
      by_cases h : x ∈ C
      · exact ⟨some ⟨x,h⟩,Finset.mem_univ _,rfl⟩
      · change x ∉ finiteScoreBall h₆ z at h
        exact False.elim (hx (by simp only [cosetFitCoordinate,dite_eq_right h]))
  have he (x : Option C) : cosetFitCoordinate hr Λ h₄ h₆ P z (f x) = cosetLocalFit hr Λ h₄ h₆ P z x := by
    cases x with
    | none => rfl
    | some x =>
      change cosetFitCoordinate hr Λ h₄ h₆ P z (some x.1) = cosetLocalFit hr Λ h₄ h₆ P z (some x)
      have h : x.1 ∈ finiteScoreBall h₆ z := x.property
      simp only [cosetFitCoordinate,dite_eq_left h]
      rfl
  rw [finsum_eq_sum_of_support_subset _ hs,Finset.sum_map]
  simp only [he]
  exact (cosetLocalFit_mem hr Λ h₄ h₆ P z).2

theorem cosetFitCoordinate_smooth {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (S : Finset X) (z : X) (x : Option X) :
    ContDiff ℝ ∞ fun u : S → ℝ => cosetFitCoordinate hr Λ h₄ h₆ (emb S u) z x := by
  have hn := cosetLocalFit_smooth hr hΛ h₄ h₆ S z
  cases x with
  | none => exact (contDiff_pi.mp hn) none
  | some x =>
    by_cases h : x ∈ finiteScoreBall h₆ z
    · simpa only [cosetFitCoordinate,dite_eq_left h] using (contDiff_pi.mp hn) (some ⟨x,h⟩)
    · simp only [cosetFitCoordinate,dite_eq_right h]
      exact contDiff_const

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

def finiteScoreBall_smul {r : ℝ} (h : ∀ z : X, (ball z r).Finite) (g : G) (z : X) :
    finiteScoreBall h z ≃ finiteScoreBall h (g • z) :=
  Equiv.subtypeEquiv (MulAction.toPerm g) fun x => by
    simp only [mem_finiteScoreBall,MulAction.toPerm_apply,(isometry_smul X g).dist_eq]

@[simp] theorem finiteScoreBall_smul_apply {r : ℝ} (h : ∀ z : X, (ball z r).Finite) (g : G) (z : X)
    (x : finiteScoreBall h z) : (finiteScoreBall_smul h g z x).1 = g • x.1 := rfl

theorem cosetLocalFit_smul {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (g : G) (P : X →₀ ℝ) (z : X) (x : Option (finiteScoreBall h₆ z)) :
    cosetLocalFit hr Λ h₄ h₆ (P.mapDomain (g • ·)) (g • z) (Equiv.optionCongr (finiteScoreBall_smul h₆ g z) x) =
      cosetLocalFit hr Λ h₄ h₆ P z x := by
  let : Fact (0 < 4*r) := ⟨by positivity⟩
  let e := finiteScoreBall_smul h₄ g z
  let f := finiteScoreBall_smul h₆ g z
  let T := scoreTable r (finiteScoreBall h₄ z) (finiteScoreBall h₆ z)
  let T' := scoreTable r (finiteScoreBall h₄ (g • z)) (finiteScoreBall h₆ (g • z))
  let p := fun y : finiteScoreBall h₄ z => centreScore r P y.1
  have hT : ∀ q : Option (finiteScoreBall h₆ z) → ℝ, T' (q ∘ (Equiv.optionCongr f).symm) = T q ∘ e.symm := by
    intro q
    ext y
    obtain ⟨y,rfl⟩ := e.surjective y
    change (∑ t : finiteScoreBall h₆ (g • z), (q ∘ (Equiv.optionCongr f).symm) (some t) *
      centreWindow r t.1 (e y).1) = ∑ t : finiteScoreBall h₆ z, q (some t) * centreWindow r t.1 (e.symm (e y)).1
    rw [← f.sum_comp (fun t => (q ∘ (Equiv.optionCongr f).symm) (some t) * centreWindow r t.1 (e y).1)]
    have hsome (t : finiteScoreBall h₆ z) : (Equiv.optionCongr f).symm (some (f t)) = some t :=
      (Equiv.optionCongr f).symm_apply_apply (some t)
    simp only [Function.comp_apply,hsome,Equiv.symm_apply_apply]
    simp only [f,e,finiteScoreBall_smul_apply,centreWindow,(isometry_smul X g).dist_eq]
  have hp : (fun y : finiteScoreBall h₄ (g • z) => centreScore r (P.mapDomain (g • ·)) y.1) = p ∘ e.symm := by
    ext y
    obtain ⟨y,rfl⟩ := e.surjective y
    simp only [p,Function.comp_apply,Equiv.symm_apply_apply,e,finiteScoreBall_smul_apply,centreScore_smul]
  unfold cosetLocalFit
  rw [hp,entropyMinimizer_comp_equiv hΛ e (Equiv.optionCongr f) T T' hT p]
  change entropyMinimizer Λ T p ((Equiv.optionCongr f).symm ((Equiv.optionCongr f) x)) = entropyMinimizer Λ T p x
  rw [Equiv.symm_apply_apply]

theorem cosetFitCoordinate_smul {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (g : G) (P : X →₀ ℝ) (z : X) (x : Option X) :
    cosetFitCoordinate hr Λ h₄ h₆ (P.mapDomain (g • ·)) (g • z) (g • x) =
      cosetFitCoordinate hr Λ h₄ h₆ P z x := by
  cases x with
  | none => exact cosetLocalFit_smul hr hΛ h₄ h₆ g P z none
  | some x =>
    have he : g • x ∈ finiteScoreBall h₆ (g • z) ↔ x ∈ finiteScoreBall h₆ z := by
      simp only [mem_finiteScoreBall,(isometry_smul X g).dist_eq]
    by_cases h : x ∈ finiteScoreBall h₆ z
    · simp only [Option.smul_some,cosetFitCoordinate,dite_eq_left h,dite_eq_left (he.mpr h)]
      exact cosetLocalFit_smul hr hΛ h₄ h₆ g P z (some ⟨x,h⟩)
    · simp [cosetFitCoordinate,h,he]

def CosetSpatialField.intermediateField {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) : CosetSpatialField G X (X ⊕ (X × Option X)) where
  field P := Sum.elim (cosetGibbs r Λ 0.70 0.75 0.80 P) fun zx =>
    cosetGibbs r Λ 0.55 0.60 0.65 P zx.1 * cosetFitCoordinate hr Λ h₄ h₆ P zx.1 zx.2
  equivariant g P i := by
    cases i with
    | inl y => exact cosetGibbs_smul r Λ 0.70 0.75 0.80 g P y
    | inr zx =>
      rcases zx with ⟨z,x⟩
      change cosetGibbs r Λ 0.55 0.60 0.65 (P.mapDomain (g • ·)) (g • z) *
        cosetFitCoordinate hr Λ h₄ h₆ (P.mapDomain (g • ·)) (g • z) (g • x) =
        cosetGibbs r Λ 0.55 0.60 0.65 P z * cosetFitCoordinate hr Λ h₄ h₆ P z x
      rw [cosetGibbs_smul,cosetFitCoordinate_smul hr hΛ]
  finite S := by
    classical
    obtain ⟨T,hT⟩ := centreScore_finite_support hr S h₂
    let U : Finset (X × Option X) := T.biUnion fun z =>
      (insert none ((finiteScoreBall h₆ z).image some)).image ((z, ·))
    refine ⟨T.disjSum U,fun P hP i hi => ?_⟩
    cases i with
    | inl y =>
      have hy : y ∉ T := fun hy => hi (Finset.inl_mem_disjSum.mpr hy)
      change cosetGibbs r Λ 0.70 0.75 0.80 P y = 0
      simp [cosetGibbs,cosetWeight_zero (by norm_num : (0.70:ℝ)<0.75) ((hT P hP y hy).trans_le (by norm_num))]
    | inr zx =>
      obtain ⟨z,x⟩ := zx
      change cosetGibbs r Λ 0.55 0.60 0.65 P z * cosetFitCoordinate hr Λ h₄ h₆ P z x = 0
      by_cases hz : z ∈ T
      · have hx : x ∉ insert none ((finiteScoreBall h₆ z).image some) := fun hx =>
          hi (Finset.inr_mem_disjSum.mpr (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩))
        cases x with
        | none => simp at hx
        | some x =>
          have hx' : x ∉ finiteScoreBall h₆ z := fun hx' =>
            hx (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,hx',rfl⟩))
          simp [cosetFitCoordinate,hx']
      · simp [cosetGibbs,cosetWeight_zero (by norm_num : (0.55:ℝ)<0.60) ((hT P hP z hz).trans_le (by norm_num))]
  smooth i S := by
    cases i with
    | inl y => exact cosetGibbs_smooth hr (by norm_num : 0 ≤ (0.70:ℝ)) (by norm_num) h₂ S y
    | inr zx =>
      exact (cosetGibbs_smooth (Λ := Λ) (c := 0.65) hr (by norm_num : 0 ≤ (0.55:ℝ))
        (by norm_num : (0.55:ℝ) < 0.60) h₂ S zx.1).mul
          (cosetFitCoordinate_smooth hr hΛ h₄ h₆ S zx.1 zx.2)
  nonneg P _ i := by
    cases i with
    | inl y => exact cosetGibbs_nonneg r Λ 0.70 0.75 0.80 P y
    | inr zx =>
      exact mul_nonneg (cosetGibbs_nonneg r Λ 0.55 0.60 0.65 P zx.1)
        (cosetFitCoordinate_nonneg hr Λ h₄ h₆ P zx.1 zx.2)

def spatialCrossTerm (r : ℝ) (y z : X) : Option X → ℝ
  | none => 0
  | some h => if dist y z < 4*r then centreWindow r h y/2 else 0

def cosetSpatialPair (r : ℝ) : (X ⊕ (X × Option X)) → (X ⊕ (X × Option X)) → ℝ
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 0
  | .inl y, .inr zx => spatialCrossTerm r y zx.1 zx.2
  | .inr zx, .inl y => spatialCrossTerm r y zx.1 zx.2

theorem cosetSpatialPair_symm (r : ℝ) (x y : X ⊕ (X × Option X)) :
    cosetSpatialPair r x y = cosetSpatialPair r y x := by cases x <;> cases y <;> rfl

theorem cosetSpatialPair_abs_le (r : ℝ) (x y : X ⊕ (X × Option X)) :
    |cosetSpatialPair r x y| ≤ 1 := by
  have hh (y z : X) (x : Option X) : |spatialCrossTerm r y z x| ≤ 1 := by
    cases x with
    | none => simp [spatialCrossTerm]
    | some x =>
      unfold spatialCrossTerm
      split_ifs
      · rw [abs_of_nonneg (by have := centreWindow_nonneg r x y; positivity)]
        linarith [centreWindow_le_one r x y]
      · norm_num
  cases x <;> cases y <;> simp [cosetSpatialPair,hh]

theorem cosetSpatialPair_smul (r : ℝ) (g : G) (x y : X ⊕ (X × Option X)) :
    cosetSpatialPair r (g • x) (g • y) = cosetSpatialPair r x y := by
  have hh (y z : X) (x : Option X) : spatialCrossTerm r (g • y) (g • z) (g • x) = spatialCrossTerm r y z x := by
    cases x <;> simp [spatialCrossTerm,centreWindow,(isometry_smul X g).dist_eq]
  cases x <;> cases y <;> simp [cosetSpatialPair,hh]

end Bost.LocallyCompact
