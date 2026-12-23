module

public import Bost.LocallyCompact.CosetPath
public import Bost.Connection.Score
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Bost.An.Channel.Score

@[expose] public section

noncomputable section
open Set Metric
open scoped BigOperators ContDiff

namespace Bost.LocallyCompact

variable {X : Type*} [PseudoMetricSpace X]

def centreNumerator (r : ℝ) (P : X →₀ ℝ) (y : X) : ℝ :=
  Real.smoothTransition ((centreScore r P y - 0.58)/0.11)^2

theorem centreNumerator_zero {r : ℝ} {P : X →₀ ℝ} {y : X} (h : centreScore r P y ≤ 0.58) :
    centreNumerator r P y = 0 := by
  unfold centreNumerator
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num)), zero_pow (by decide)]

theorem centreNumerator_one {r : ℝ} {P : X →₀ ℝ} {y : X} (h : 0.69 ≤ centreScore r P y) :
    centreNumerator r P y = 1 := by
  unfold centreNumerator
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith), one_pow]

def centreSelect (r : ℝ) (P : X →₀ ℝ) (y : X) : ℝ :=
  let s := ∑ᶠ z, centreNumerator r P z
  centreNumerator r P y / (s + Real.smoothTransition (2-2*s))

theorem centreSelect_nonneg (r : ℝ) (P : X →₀ ℝ) (y : X) : 0 ≤ centreSelect r P y := by
  have h (z : X) : 0 ≤ centreNumerator r P z := sq_nonneg _
  have hS := finsum_nonneg h
  exact div_nonneg (h y) (add_nonneg hS (Real.smoothTransition.nonneg _))

theorem centreSelect_zero {r : ℝ} {P : X →₀ ℝ} {y : X} (h : centreScore r P y ≤ 0.58) :
    centreSelect r P y = 0 := by simp [centreSelect, centreNumerator_zero h]

theorem centreSelect_sum_le (r : ℝ) (P : X →₀ ℝ) : ∑ᶠ y, centreSelect r P y ≤ 1 := by
  let s := ∑ᶠ z, centreNumerator r P z
  have hs : 0 ≤ s := finsum_nonneg (fun _ => sq_nonneg _)
  have hden : 0 < s + Real.smoothTransition (2-2*s) := by
    by_cases h : s ≤ 1/2
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]
      linarith
    · linarith [Real.smoothTransition.nonneg (2-2*s)]
  simp only [centreSelect, div_eq_mul_inv, ← finsum_mul]
  rw [← div_eq_mul_inv]
  exact (div_le_one hden).mpr (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))

theorem centreSelect_sum_eq_one {r : ℝ} (hr : 0 < r) (P : X →₀ ℝ)
    (hfinite : ∀ x : X, (ball x (2*r)).Finite) {y : X} (hy : 0.69 ≤ centreScore r P y) :
    ∑ᶠ z, centreSelect r P z = 1 := by
  classical
  let s := ∑ᶠ z, centreNumerator r P z
  obtain ⟨S,hS⟩ := centreScore_finite_support hr P.support hfinite
  have hT (z : X) (hz : z ∉ S) : centreNumerator r P z = 0 :=
    centreNumerator_zero (by rw [hS P Subset.rfl z hz]; norm_num)
  have hyS : y ∈ S := by
    by_contra h
    have he := (centreNumerator_one hy).symm.trans (hT y h)
    exact one_ne_zero he
  have hs : 1 ≤ s := by
    change 1 ≤ ∑ᶠ z, centreNumerator r P z
    rw [finsum_eq_sum_of_support_subset (s := S) _ (fun z hz => by
      by_contra hh; exact hz (hT z hh)), ← centreNumerator_one hy]
    exact Finset.single_le_sum (f := centreNumerator r P) (fun z _ => sq_nonneg _) hyS
  have hρ : Real.smoothTransition (2-2*s) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h : (fun z => centreSelect r P z) = fun z => centreNumerator r P z * s⁻¹ := by
    funext z
    change _ / (s+Real.smoothTransition (2-2*s)) = _
    rw [hρ, add_zero, div_eq_mul_inv]
  rw [h, ← finsum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le hs))

theorem centreScore_centres_close {r : ℝ} (hr : 0 < r) (P : X →₀ ℝ)
    (hn : ∀ x, 0 ≤ P x) (hP : P.sum (fun _ p => p) = 1) {x y : X}
    (hx : 1/2 < centreScore r P x) (hy : 1/2 < centreScore r P y) : dist x y < 4*r := by
  by_contra! hfar
  have hw (z : X) : centreWindow r z x + centreWindow r z y ≤ 1 := by
    by_cases hz : 2*r ≤ dist z x
    · rw [centreWindow_zero hr hz, zero_add]
      exact centreWindow_le_one _ _ _
    · have h' : 2*r ≤ dist z y := by
        have htr := dist_triangle x z y
        rw [dist_comm x z] at htr
        linarith
      rw [centreWindow_zero hr h', add_zero]
      exact centreWindow_le_one _ _ _
  have ht : centreScore r P x + centreScore r P y ≤ 1 := by
    rw [centreScore, centreScore, ← hP]
    simp only [Finsupp.sum, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (hn z) (hw z)
  linarith

theorem centreSelect_support_in_ball {r : ℝ} (hr : 0 < r) (P : X →₀ ℝ)
    (hn : ∀ x, 0 ≤ P x) (hP : P.sum (fun _ p => p) = 1) {x : X} (hx : 1/2 < centreScore r P x) :
    Function.support (centreSelect r P) ⊆ ball x (4*r) := by
  intro y hy
  have hh : 0.58 < centreScore r P y := by
    by_contra! h
    exact hy (centreSelect_zero h)
  exact Metric.mem_ball.mpr (centreScore_centres_close hr P hn hP (by linarith) hx)

theorem centreSelect_smooth {r : ℝ} (hr : 0 < r) (U : Finset X) (y : X)
    (hfinite : ∀ x : X, (ball x (2*r)).Finite) :
    ContDiff ℝ ∞ fun u : U → ℝ => centreSelect r (∑ i : U, Finsupp.single i.val (u i)) y := by
  classical
  let P : (U → ℝ) → (X →₀ ℝ) := fun u => ∑ i : U, Finsupp.single i.val (u i)
  have hP (u : U → ℝ) : (P u).support ⊆ U := by
    intro z hz
    by_contra h
    apply Finsupp.mem_support_iff.mp hz
    simp only [P, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (fun e => h (e ▸ i.property))
  have hscore (z : X) : ContDiff ℝ ∞ fun u : U → ℝ => centreScore r (P u) z := by
    have he (u : U → ℝ) : centreScore r (P u) z = ∑ i : U, u i * centreWindow r i.val z := by
      let L := Finsupp.linearCombination ℝ (fun x : X => centreWindow r x z)
      change L (∑ i : U, Finsupp.single i.val (u i)) = _
      rw [map_sum]
      simp only [L, Finsupp.linearCombination_single, smul_eq_mul]
    simp_rw [he]
    exact ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : U => ℝ) i).mul contDiff_const
  have hnum (z : X) : ContDiff ℝ ∞ fun u : U → ℝ => centreNumerator r (P u) z :=
    (Real.smoothTransition.contDiff.comp (((hscore z).sub contDiff_const).div_const _)).pow 2
  obtain ⟨S,hS⟩ := centreScore_finite_support hr U hfinite
  let total : (U → ℝ) → ℝ := fun u => ∑ᶠ z, centreNumerator r (P u) z
  have ht (u : U → ℝ) : total u = ∑ z ∈ S, centreNumerator r (P u) z := by
    apply finsum_eq_sum_of_support_subset
    intro z hz
    by_contra h
    exact hz (centreNumerator_zero (by rw [hS (P u) (hP u) z h]; norm_num))
  have htotal : ContDiff ℝ ∞ total := by
    have he : total = fun u => ∑ z ∈ S, centreNumerator r (P u) z := funext ht
    rw [he]
    exact ContDiff.sum fun z _ => hnum z
  have hden : ContDiff ℝ ∞ (fun u => total u + Real.smoothTransition (2-2*total u)) :=
    htotal.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul htotal)))
  change ContDiff ℝ ∞ fun u => centreNumerator r (P u) y / (total u + Real.smoothTransition (2-2*total u))
  refine (hnum y).div hden fun u => ne_of_gt ?_
  have hn : 0 ≤ total u := finsum_nonneg (fun _ => sq_nonneg _)
  by_cases h : total u ≤ 1/2
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    linarith
  · linarith [Real.smoothTransition.nonneg (2-2*total u)]

theorem centreScore_jump_deriv {r : ℝ} (hr : 0 < r) (P : X →₀ ℝ) (x x' y : X) :
    let J := Finsupp.single x (1 : ℝ) - Finsupp.single x' 1
    let d := centreWindow r x y - centreWindow r x' y
    HasDerivAt (fun t : ℝ => centreScore r (P+t • J) y) d 0 ∧ |d| ≤ dist x x'/r := by
  let L := Finsupp.linearCombination ℝ (fun z : X => centreWindow r z y)
  let J := Finsupp.single x (1 : ℝ) - Finsupp.single x' 1
  let d := centreWindow r x y - centreWindow r x' y
  have hd : L J = d := by
    change L (Finsupp.single x (1 : ℝ) - Finsupp.single x' 1) = _
    rw [map_sub]
    simp [L, d, Finsupp.linearCombination_single]
  have he : (fun t : ℝ => centreScore r (P+t • J) y) = fun t => L P + t*d := by
    funext t
    change L (P+t • J) = _
    rw [map_add, map_smul, hd, smul_eq_mul]
  change HasDerivAt (fun t : ℝ => centreScore r (P+t • J) y) d 0 ∧ |d| ≤ dist x x'/r
  rw [he]
  refine ⟨by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add (L P), ?_⟩
  have hdist : |dist x y - dist x' y| ≤ dist x x' := by
    rw [abs_le]
    exact ⟨by linarith [dist_triangle x' x y, dist_comm x x'], by linarith [dist_triangle x x' y]⟩
  exact (Bost.An.tent_lip hr (dist x y) (dist x' y)).trans
    (div_le_div_of_nonneg_right hdist hr.le)

section Equivariance

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem centreScore_smul (r : ℝ) (g : G) (P : X →₀ ℝ) (y : X) :
    centreScore r (P.mapDomain (g • ·)) (g • y) = centreScore r P y := by
  unfold centreScore
  rw [Finsupp.sum_mapDomain_index (fun z => zero_mul _) (fun z a b => add_mul _ _ _)]
  simp only [centreWindow, (isometry_smul X g).dist_eq]

theorem centreSelect_smul (r : ℝ) (g : G) (P : X →₀ ℝ) (y : X) :
    centreSelect r (P.mapDomain (g • ·)) (g • y) = centreSelect r P y := by
  have hf (z : X) : centreNumerator r (P.mapDomain (g • ·)) (g • z) = centreNumerator r P z := by
    simp only [centreNumerator, centreScore_smul]
  have hs : (∑ᶠ z, centreNumerator r (P.mapDomain (g • ·)) z) = ∑ᶠ z, centreNumerator r P z :=
    (finsum_eq_of_bijective (g • ·) (MulAction.toPerm (β := X) g).bijective (fun z => (hf z).symm)).symm
  simp only [centreSelect, hf, hs]

end Equivariance

end Bost.LocallyCompact
