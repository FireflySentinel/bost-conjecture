module

public import Bost.LocallyCompact.CosetFittedGain

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical

namespace Bost.LocallyCompact

open Bost.An

variable {I J : Type*} [Fintype I] [Fintype J]

def mixedPair (b : I → J → ℝ) : I ⊕ J → I ⊕ J → ℝ
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 0
  | .inl i, .inr j => b i j
  | .inr j, .inl i => b i j

theorem mixedPair_diagonal (b : I → J → ℝ) (u : I → ℝ) (d : J → ℝ) :
    (∑ i, ∑ j, mixedPair b i j * (Sum.elim u d i) * (Sum.elim u d j)) =
      ∑ i, u i*(∑ j, (2*b i j)*d j) := by
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mixedPair,zero_mul,Finset.sum_const_zero,
    zero_add,add_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => b i j*d j*u i),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mixedPair_average {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (b : I → J → ℝ) (u : S → I → ℝ) (d : S → J → ℝ)
    (hd : ∀ j, Integrable (fun s => d s j) ν) :
    (∑ i, ∑ j, mixedPair b i j * (∫ s, Sum.elim (u s) (d s) i ∂ν) *
      (∫ s, Sum.elim (u s) (d s) j ∂ν)) =
      ∑ i, (∫ s, u s i ∂ν)*(∫ s, ∑ j, (2*b i j)*d s j ∂ν) := by
  have he (i : I ⊕ J) : (∫ s, Sum.elim (u s) (d s) i ∂ν) =
      Sum.elim (fun j => ∫ s, u s j ∂ν) (fun j => ∫ s, d s j ∂ν) i := by cases i <;> rfl
  simp_rw [he]
  rw [mixedPair_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hd j).const_mul (2*b i j))]
  simp only [integral_const_mul]

variable {X : Type*} [PseudoMetricSpace X] {r : ℝ}

abbrev FitIndex (T : Finset X) (h₆ : ∀ z : X, (ball z (6*r)).Finite) :=
  Σ z : T, Option (finiteScoreBall h₆ z.1)

def fittedCrossPair (T : Finset X) (h₆ : ∀ z : X, (ball z (6*r)).Finite) (y : T)
    (j : FitIndex T h₆) : ℝ :=
  spatialCrossTerm r y.1 j.1.1 (j.2.map Subtype.val)

theorem fittedCentreScore_eq_sum (hr : 0 < r) (Λ : ℝ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (y z : X) : fittedCentreScore hr Λ h₄ h₆ P y z =
      ∑ j : Option (finiteScoreBall h₆ z),
        (2*spatialCrossTerm r y z (j.map Subtype.val))*cosetLocalFit hr Λ h₄ h₆ P z j := by
  by_cases hy : y ∈ finiteScoreBall h₄ z
  · have hd : dist y z < 4*r := (mem_finiteScoreBall h₄ z y).mp hy
    rw [fittedCentreScore,dite_eq_left hy,Fintype.sum_option]
    simp only [scoreTable,Option.map_none,Option.map_some,spatialCrossTerm,ite_eq_left hd,
      mul_zero,zero_mul,zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have hd : ¬ dist y z < 4*r := fun h => hy ((mem_finiteScoreBall h₄ z y).mpr h)
    rw [fittedCentreScore,dite_eq_right hy,Fintype.sum_option]
    simp [spatialCrossTerm,hd]

theorem reconstructedCosetScore_eq_pair (hr : 0 < r) (Λ : ℝ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (T : Finset X)
    (hT : Function.support (cosetGibbs r Λ 0.55 0.60 0.65 P) ⊆ T) (y : T) :
    reconstructedCosetScore hr Λ h₄ h₆ P y.1 = ∑ j : FitIndex T h₆,
      (2*fittedCrossPair T h₆ y j)*
        (cosetGibbs r Λ 0.55 0.60 0.65 P j.1.1 * cosetLocalFit hr Λ h₄ h₆ P j.1.1 j.2) := by
  have hS : Function.support (fun z => cosetGibbs r Λ 0.55 0.60 0.65 P z *
      fittedCentreScore hr Λ h₄ h₆ P y.1 z) ⊆ T := by
    intro z hz
    apply hT
    by_contra h
    exact hz (by simp only [Function.notMem_support.mp h,zero_mul])
  rw [reconstructedCosetScore, finsum_eq_sum_of_support_subset _ hS,← Finset.sum_coe_sort,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [fittedCentreScore_eq_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [fittedCrossPair]; ring

theorem fittedField_integral_variance {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] {Λ ε : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 0.70) (hstar : Real.exp (-(0.05*Λ)) ≤ ε)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (hentropy : ∀ z : X, Real.log (1+(ball z (4*r)).ncard)/Λ ≤ ε)
    (hfit : ∀ z : X, (Real.log (2*Fintype.card (finiteScoreBall h₄ z)) +
      Real.log (Fintype.card (Option (finiteScoreBall h₆ z))))/Λ ≤ ε)
    (P : S → X →₀ ℝ) (hP : ∀ s, IsProb (P s)) (T : Finset X)
    (hTu : ∀ s, Function.support (cosetGibbs r Λ 0.70 0.75 0.80 (P s)) ⊆ T)
    (hTd : ∀ s, Function.support (cosetGibbs r Λ 0.55 0.60 0.65 (P s)) ⊆ T)
    (q : S → ℝ) (hq : ∀ s, ∃ x, centreScore r (P s) x = q s ∧ ∀ y, centreScore r (P s) y ≤ q s)
    (qbar : ℝ) (hqbar : ∀ y : T, (∫ s, centreScore r (P s) y.1 ∂ν) ≤ qbar)
    (hφ : Integrable (fun s => max 0 (q s-0.80)) ν)
    (hE : ∀ y : T, Integrable (fun s => centreScore r (P s) y.1) ν)
    (hU : ∀ y : T, Integrable (fun s => cosetGibbs r Λ 0.70 0.75 0.80 (P s) y.1) ν)
    (hD : ∀ j : FitIndex T h₆, Integrable (fun s => cosetGibbs r Λ 0.55 0.60 0.65 (P s) j.1.1 *
      cosetLocalFit hr Λ h₄ h₆ (P s) j.1.1 j.2) ν) :
    let U := fun s (y : T) => cosetGibbs r Λ 0.70 0.75 0.80 (P s) y.1
    let D := fun s (j : FitIndex T h₆) =>
      cosetGibbs r Λ 0.55 0.60 0.65 (P s) j.1.1 * cosetLocalFit hr Λ h₄ h₆ (P s) j.1.1 j.2
    let B := mixedPair (fittedCrossPair T h₆)
    let Y := fun s => Sum.elim (U s) (D s)
    (∫ s, max 0 (q s-0.80) ∂ν)-max 0 (qbar-0.80)-4*ε ≤
      (∫ s, ∑ i, ∑ j, B i j * Y s i * Y s j ∂ν) -
        ∑ i, ∑ j, B i j * (∫ s, Y s i ∂ν) * (∫ s, Y s j ∂ν) := by
  dsimp only
  let U := fun s (y : T) => cosetGibbs r Λ 0.70 0.75 0.80 (P s) y.1
  let D := fun s (j : FitIndex T h₆) =>
    cosetGibbs r Λ 0.55 0.60 0.65 (P s) j.1.1 * cosetLocalFit hr Λ h₄ h₆ (P s) j.1.1 j.2
  let b := fittedCrossPair T h₆
  let E := fun s (y : T) => centreScore r (P s) y.1
  let C := fun s (y : T) => reconstructedCosetScore hr Λ h₄ h₆ (P s) y.1
  have he (s : S) (y : T) : C s y = ∑ j, (2*b y j)*D s j :=
    reconstructedCosetScore_eq_pair hr Λ h₄ h₆ (P s) T (hTd s) y
  have hCi (y : T) : Integrable (fun s => C s y) ν := by
    simp_rw [he]
    exact integrable_finsetSum _ fun j _ => (hD j).const_mul _
  have hn (s : S) (y : T) : 0 ≤ U s y := cosetGibbs_nonneg ..
  have hm (s : S) : (∑ y, U s y) ≤ 1 := by
    change (∑ y : T, cosetGibbs r Λ 0.70 0.75 0.80 (P s) y.1) ≤ 1
    rw [Finset.sum_coe_sort,← finsum_eq_sum_of_support_subset _ (hTu s)]
    exact cosetGibbs_sum_le_one ..
  have hUC (y : T) : Integrable (fun s => U s y*C s y) ν := by
    refine (hCi y).bdd_mul (c := 1) (hU y).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (hn s y)]
    exact (Finset.single_le_sum (fun j _ => hn s j) (Finset.mem_univ y)).trans (hm s)
  have hbounds (s : S) (y : T) := reconstructedCosetScore_bounds hr hΛ hε hsmall hstar
    h₂ h₄ h₆ hfit (P s) (hP s) y.1
  have hmoment (s : S) : max 0 (q s-0.80)-ε ≤ ∑ y, U s y*(E s y-0.80) := by
    obtain ⟨x,hx,hmax⟩ := hq s
    have hh := cosetGibbs_upper_moment_uniform hr hΛ hε h₄ hentropy (P s) (hP s) x
      (fun y => (hmax y).trans_eq hx.symm)
    have hsp : Function.support (fun y => cosetGibbs r Λ 0.70 0.75 0.80 (P s) y*
        (centreScore r (P s) y-0.80)) ⊆ T := by
      intro y hy
      apply hTu s
      by_contra h
      exact hy (by simp only [Function.notMem_support.mp h,zero_mul])
    rw [hx,finsum_eq_sum_of_support_subset _ hsp,← Finset.sum_coe_sort] at hh
    exact hh
  have hineq := spatialPair_integral_variance_ge ν U E C (fun s => max 0 (q s-0.80)) qbar hε
    hU hE hCi hUC hφ hn hm (fun s y => (hbounds s y).1)
    (fun s y hy => (hbounds s y).2 hy.ne') hmoment hqbar
  change _ ≤ (∫ s, ∑ i, ∑ j, mixedPair b i j * Sum.elim (U s) (D s) i * Sum.elim (U s) (D s) j ∂ν) -
    ∑ i, ∑ j, mixedPair b i j * (∫ s, Sum.elim (U s) (D s) i ∂ν) * (∫ s, Sum.elim (U s) (D s) j ∂ν)
  simp_rw [mixedPair_diagonal]
  rw [mixedPair_average ν b U D hD]
  simpa only [he] using hineq

end Bost.LocallyCompact
