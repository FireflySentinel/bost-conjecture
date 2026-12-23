module

public import Bost.Analytic.HilbertModuleGram
public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open OAI.LittleFinitistic

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
    (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem exists_sum_tmul (p : c.balancedTensor hunit M) :
    ∃ n : ℕ, ∃ x : Fin n → M.V, ∃ y : Fin n → c.E.hilbert.V,
      p = ∑ i, c.internalTmul hunit M (x i) (y i) := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  induction p using BalancedTensor.induction_on with
  | hz => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | ht x y => exact ⟨1, fun _ => x, fun _ => y, by rw [Fin.sum_univ_one]; rfl⟩
  | ha a b ha hb =>
    obtain ⟨n, x, y, rfl⟩ := ha
    obtain ⟨m, u, v, rfl⟩ := hb
    refine ⟨n + m, Fin.addCases x u, Fin.addCases y v, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]

private def pairingAddLeft (q : c.balancedTensor hunit M) : c.balancedTensor hunit M →+ C where
  toFun p := c.internalPairing hunit M p q
  map_add' p p' := c.internalPairing_add_left hunit M p p' q
  map_zero' := by simp [internalPairing]

private def pairingAddRight (p : c.balancedTensor hunit M) : c.balancedTensor hunit M →+ C where
  toFun q := c.internalPairing hunit M p q
  map_add' := c.internalPairing_add_right hunit M p
  map_zero' := by
    rw [← c.internalPairing_star hunit M 0 p]
    simp [internalPairing]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem pairing_sum_tmul {ι : Type*} [Fintype ι] (x : ι → M.V) (y : ι → c.E.hilbert.V) :
    c.internalPairing hunit M (∑ i, c.internalTmul hunit M (x i) (y i))
      (∑ j, c.internalTmul hunit M (x j) (y j)) =
      ∑ i, ∑ j, c.E.hilbert.inner (y i) (c.representation (M.inner (x i) (x j)) (y j)) := by
  rw [show c.internalPairing hunit M (∑ i, c.internalTmul hunit M (x i) (y i)) _ = _ from
    map_sum (c.pairingAddLeft hunit M _) _ _]
  apply Finset.sum_congr rfl
  intro i _
  change c.internalPairing hunit M (c.internalTmul hunit M (x i) (y i)) (∑ j,
    c.internalTmul hunit M (x j) (y j)) = _
  rw [show c.internalPairing hunit M (c.internalTmul hunit M (x i) (y i)) _ = _ from
    map_sum (c.pairingAddRight hunit M _) _ _]
  apply Finset.sum_congr rfl
  intro j _
  exact (c.internalPairing_tmul_left hunit M _ _ _).trans (c.internalPairingOn_tmul hunit M _ _ _ _)

private def moduleInnerAddLeft (y : c.E.hilbert.V) : c.E.hilbert.V →+ C where
  toFun x := c.E.hilbert.inner x y
  map_add' x z := c.E.hilbert.inner_add_left x z y
  map_zero' := c.E.hilbert.inner_zero_left y

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem sum_inner_square {ι : Type*} [Fintype ι] (w : ι → c.E.hilbert.V) :
    (∑ i, ∑ j, c.E.hilbert.inner (w i) (w j)) =
      c.E.hilbert.inner (∑ i, w i) (∑ j, w j) := by
  rw [show c.E.hilbert.inner (∑ i, w i) (∑ j, w j) = _ from
    map_sum (c.moduleInnerAddLeft _) _ _]
  apply Finset.sum_congr rfl
  intro i _
  exact (map_sum (c.E.hilbert.innerLinear (w i)) _ _).symm

theorem internalPairing_nonneg (p : c.balancedTensor hunit M) :
    0 ≤ c.internalPairing hunit M p p := by
  obtain ⟨n, x, y, rfl⟩ := c.exists_sum_tmul hunit M p
  obtain ⟨S, hS⟩ := M.gramMatrix_factor x
  have hentry (i j : Fin n) : M.inner (x i) (x j) = ∑ k, star (S k i) * S k j := by
    have h := congrArg (fun T : CStarMatrix (Fin n) (Fin n) B => T i j) hS
    simpa only [M.gramMatrix_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply] using h
  let w (k i : Fin n) := c.representation (S k i) (y i)
  have hstep (i j : Fin n) : c.E.hilbert.inner (y i) (c.representation (M.inner (x i) (x j)) (y j)) =
      ∑ k, c.E.hilbert.inner (w k i) (w k j) := calc
    _ = c.E.hilbert.inner (y i) (∑ k, c.representation (star (S k i) * S k j) (y j)) := by
      simp only [hentry, map_sum, sum_apply]
    _ = ∑ k, c.E.hilbert.inner (y i) (c.representation (star (S k i) * S k j) (y j)) :=
      map_sum (c.E.hilbert.innerLinear (y i)) _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      change _ = c.E.hilbert.inner (c.representation (S k i) (y i)) (c.representation (S k j) (y j))
      rw [c.representation_star, map_mul]
      rfl
  rw [c.pairing_sum_tmul hunit M]
  simp only [hstep]
  calc
    0 ≤ ∑ k, c.E.hilbert.inner (∑ i, w k i) (∑ j, w k j) := Finset.sum_nonneg fun k _ => by
      obtain ⟨a, ha⟩ := c.E.hilbert.inner_positive (∑ i, w k i)
      rw [ha]
      exact star_mul_self_nonneg _
    _ = ∑ k, ∑ i, ∑ j, c.E.hilbert.inner (w k i) (w k j) := by simp only [c.sum_inner_square]
    _ = ∑ i, ∑ k, ∑ j, c.E.hilbert.inner (w k i) (w k j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem internalPairing_sub_left (p p' q : c.balancedTensor hunit M) :
    c.internalPairing hunit M (p - p') q =
      c.internalPairing hunit M p q - c.internalPairing hunit M p' q :=
  map_sub (c.pairingAddLeft hunit M q) p p'

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem internalPairing_sub_right (p q q' : c.balancedTensor hunit M) :
    c.internalPairing hunit M p (q - q') =
      c.internalPairing hunit M p q - c.internalPairing hunit M p q' :=
  map_sub (c.pairingAddRight hunit M p) q q'

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem internalPairing_right_left (p q : c.balancedTensor hunit M) (b : C) :
    c.internalPairing hunit M (c.internalRight hunit M b p) q =
      star b * c.internalPairing hunit M p q := by
  rw [← c.internalPairing_star hunit M q _, c.internalPairing_right, star_mul, c.internalPairing_star]

theorem internalPairing_zero_left_of_self_zero (p q : c.balancedTensor hunit M)
    (hzero : c.internalPairing hunit M p p = 0) : c.internalPairing hunit M p q = 0 := by
  let a := c.internalPairing hunit M p q
  let b := star a * a
  let d := c.internalPairing hunit M q q
  have hb : 0 ≤ b := star_mul_self_nonneg a
  have hstar : c.internalPairing hunit M q p = star a := (c.internalPairing_star hunit M p q).symm
  have hbound (t : ℝ) (ht : 0 < t) : b ≤ t • d := by
    let u := c.internalRight hunit M a p
    have h := c.internalPairing_nonneg hunit M (u - (t : ℂ) • q)
    simp only [c.internalPairing_sub_left, c.internalPairing_sub_right, c.internalPairing_smul_left,
      c.internalPairing_smul_right, Complex.star_def, Complex.conj_ofReal, u,
      c.internalPairing_right, c.internalPairing_right_left, hzero, hstar, zero_mul, mul_zero] at h
    have hsmul (z : C) : (t : ℂ) • z = t • z :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) t z).symm
    have he : 0 ≤ 0 - t • b - (t • b - t • (t • d)) := by
      simpa only [hsmul, a, b, d] using h
    have hs : t • b + t • b ≤ t • (t • d) := by
      rw [← sub_nonneg]
      convert he using 1
      abel
    exact (smul_le_smul_iff_of_pos_left ht).mp
      ((le_add_of_nonneg_right (smul_nonneg ht.le hb)).trans hs)
  by_contra ha
  have hbpos : 0 < ‖b‖ := by
    change 0 < ‖star a * a‖
    rw [CStarRing.norm_star_mul_self]
    exact mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr ha)
  let t := ‖b‖ / (‖d‖ + 1)
  have ht : 0 < t := div_pos hbpos (by positivity)
  have hle := CStarAlgebra.norm_le_norm_of_le_of_nonneg (hbound t ht) hb
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hle
  have hlt : t * ‖d‖ < ‖b‖ := calc
    _ < t * (‖d‖ + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) ht
    _ = _ := div_mul_cancel₀ _ (by positivity)
  exact (not_lt_of_ge hle) hlt

def tensorRadical : Submodule ℂ (c.balancedTensor hunit M) where
  carrier := {p | ∀ q, c.internalPairing hunit M p q = 0}
  zero_mem' q := by simp [internalPairing]
  add_mem' {p p'} hp hp' q := by rw [c.internalPairing_add_left, hp q, hp' q, add_zero]
  smul_mem' r p hp q := by rw [c.internalPairing_smul_left, hp q, smul_zero]

theorem mem_tensorRadical (p : c.balancedTensor hunit M) :
    p ∈ c.tensorRadical hunit M ↔ c.internalPairing hunit M p p = 0 :=
  ⟨fun h => h p, fun h q => c.internalPairing_zero_left_of_self_zero hunit M p q h⟩

end Bost.Analytic.KasparovCycle
