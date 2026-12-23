module

public import Bost.TopK.Sized

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy
open Matrix ContinuousMap

namespace Bost.TopK
open Spec Telescope
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Idempotent (A : Type*) [Ring A] (ι : Type) [Fintype ι] :=
  {p : Matrix ι ι A // p * p = p}

def pairDifference (p q : Idempotent A ι) : Proj A ι :=
  ⟨difference p.val q.val, difference_idem p.property q.property⟩

def pairProduct (v : Euclid (B 𝕜)) (p : Idempotent A ι) : Idempotent A (ι × BI 𝕜) :=
  ⟨skron p.val (bottE 𝕜 (coord 𝕜 v)) + skron (1-p.val) (bottE0 𝕜), by
    have hp₁ : p.val * (1-p.val) = 0 := by rw [mul_sub, mul_one, p.property, sub_self]
    have hp₂ : (1-p.val) * p.val = 0 := by rw [sub_mul, one_mul, p.property, sub_self]
    simp only [mul_add, add_mul, skron_mul, p.property, comp_idem p.property, hp₁, hp₂,
      bottE_idem, bottE0_idem, skron_zero, add_zero, zero_add]⟩

theorem pairProduct_eq (v : Euclid (B 𝕜)) (p : Proj A ι) :
    (pairProduct v p).val = product v p := rfl

def rotateAgainst (t : I) (p q : Idempotent A ι) : Proj A ι := by
  let x := ((t : ℝ) : 𝕜) • (1 - q.val)
  let m := fromBlocks p.val 0 0 (1-q.val)
  have hm : m * m = m := by simp [m, fromBlocks_multiply, p.property, comp_idem q.property]
  have hc : turn (-x) * turn x = 1 := by simpa only [neg_neg] using turn_cancel (-x)
  refine ⟨turn x * m * turn (-x), ?_⟩
  calc
    (turn x * m * turn (-x)) * (turn x * m * turn (-x)) =
      turn x * (m * (turn (-x) * turn x) * m) * turn (-x) := by noncomm_ring
    _ = turn x * m * turn (-x) := by rw [hc, mul_one, hm]

omit [BottData 𝕜] in
theorem rotateAgainst_zero (p q : Idempotent A ι) :
    (rotateAgainst (𝕜 := 𝕜) 0 p q).val = fromBlocks p.val 0 0 (1-q.val) := by
  simp [rotateAgainst, turn_zero]

omit [BottData 𝕜] in
theorem rotateAgainst_one (p q : Idempotent A ι) :
    rotateAgainst (𝕜 := 𝕜) 1 p q = pairDifference p q := by
  apply Subtype.ext
  simp [rotateAgainst, pairDifference, difference]

omit [BottData 𝕜] in
theorem continuous_rotateAgainst {Z : Type*} [TopologicalSpace Z]
    {t : Z → I} {p q : Z → Idempotent A ι} (ht : Continuous t) (hp : Continuous p)
    (hq : Continuous q) : Continuous fun z => rotateAgainst (𝕜 := 𝕜) (t z) (p z) (q z) := by
  let w := fun z => 1 - (q z).val
  have hw : Continuous w := continuous_const.sub hq.subtype_val
  have htr : Continuous fun z => ((t z : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp (continuous_subtype_val.comp ht)
  have hx : Continuous fun z => ((t z : ℝ) : 𝕜) • w z := htr.smul hw
  exact (((continuous_turn hx).mul
    (hp.subtype_val.matrix_fromBlocks continuous_const continuous_const hw)).mul
    (continuous_turn hx.neg)).subtype_mk _

def pairBottPath (t : I) (v : Euclid (B 𝕜)) (p q : Idempotent A ι) :
    Proj A (Next 𝕜 ι) :=
  pairDifference (pairProduct v (rotateAgainst (𝕜 := 𝕜) t p q)) (pairProduct v (rotateAgainst (𝕜 := 𝕜) t q q))

theorem continuous_pairBottPath {Z : Type*} [TopologicalSpace Z]
    {t : Z → I} {v : Z → Euclid (B 𝕜)} {p q : Z → Idempotent A ι}
    (ht : Continuous t) (hv : Continuous v) (hp : Continuous p) (hq : Continuous q) :
    Continuous fun z => pairBottPath (t z) (v z) (p z) (q z) :=
  (continuous_difference (continuous_product (continuous_rotateAgainst (𝕜 := 𝕜) ht hp hq) hv)
    (continuous_product (continuous_rotateAgainst (𝕜 := 𝕜) ht hq hq) hv)).subtype_mk _

theorem pairBottPath_one (v : Euclid (B 𝕜)) (p q : Idempotent A ι) :
    pairBottPath 1 v p q = bott v (pairDifference p q) := by
  unfold pairBottPath
  rw [rotateAgainst_one (𝕜 := 𝕜) p q, rotateAgainst_one (𝕜 := 𝕜) q q, show pairDifference q q = reference A ι
    from Subtype.ext (difference_self q.property)]
  rfl

theorem pairBottPath_zero (v : Euclid (B 𝕜)) (p q : Idempotent A ι) :
    pairBottPath 0 v p q =
      relabel (Equiv.sumProdDistrib ι ι (BI 𝕜)).symm
        (blockSum (pairDifference (pairProduct v p) (pairProduct v q)) (reference A (ι × BI 𝕜))) := by
  apply Subtype.ext
  change difference (productMat v (rotateAgainst (𝕜 := 𝕜) 0 p q).val)
    (productMat v (rotateAgainst (𝕜 := 𝕜) 0 q q).val) = _
  rw [rotateAgainst_zero (𝕜 := 𝕜) p q, rotateAgainst_zero (𝕜 := 𝕜) q q, productMat_blocks, productMat_blocks,
    difference_reindex, difference_blocks]
  have hc : productMat v (1-q.val) * productMat v (1-q.val) = productMat v (1-q.val) :=
    (pairProduct v ⟨1-q.val, comp_idem q.property⟩).property
  rw [difference_self hc]
  rfl

theorem pairBottPath_same (t : I) (v : Euclid (B 𝕜)) (q : Idempotent A ι) :
    pairBottPath t v q q = reference A (Next 𝕜 ι) :=
  Subtype.ext (difference_self (pairProduct v (rotateAgainst (𝕜 := 𝕜) t q q)).property)

theorem pairBottPath_outer (t : I) {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖)
    (p q : Idempotent A ι) :
    pairBottPath t v p q = reference A (Next 𝕜 ι) := by
  have he : pairProduct v (rotateAgainst (𝕜 := 𝕜) t p q) = pairProduct v (rotateAgainst (𝕜 := 𝕜) t q q) :=
    Subtype.ext ((product_outer hv _).trans (product_outer hv _).symm)
  unfold pairBottPath
  rw [he]
  exact Subtype.ext (difference_self (pairProduct v (rotateAgainst (𝕜 := 𝕜) t q q)).property)

theorem continuous_pairProduct {Z : Type*} [TopologicalSpace Z]
    {v : Z → Euclid (B 𝕜)} {p : Z → Idempotent A ι} (hv : Continuous v) (hp : Continuous p) :
    Continuous fun z => pairProduct (v z) (p z) := by
  apply Continuous.subtype_mk
  refine continuous_matrix fun x y => ?_
  have h₁ := hp.subtype_val.matrix_elem x.1 y.1
  have h₂ := ((continuous_bottE 𝕜).comp ((coord 𝕜).continuous.comp hv)).matrix_elem x.2 y.2
  have h₃ : Continuous fun z => (1 - (p z).val) x.1 y.1 :=
    (continuous_const.sub hp.subtype_val).matrix_elem x.1 y.1
  exact (h₂.smul h₁).add (h₃.const_smul (bottE0 𝕜 x.2 y.2))

theorem pairProduct_outer {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖) (p q : Idempotent A ι) :
    pairProduct v p = pairProduct v q := by
  apply Subtype.ext
  change productMat v p.val = productMat v q.val
  have hlarge : 1 ≤ ‖coord 𝕜 v‖ := large_coord (by linarith [hv])
  simp only [productMat, bottE_eq_of_large 𝕜 _ hlarge, ← skron_add, add_sub_cancel]

variable {N : Type} [Fintype N]

def pairDifferenceCube (p q : C(N → I, Idempotent A ι))
    (h : ∀ u ∈ Cube.boundary N, p u = q u) : Cubes A ι N :=
  ⟨⟨fun u => pairDifference (p u) (q u),
    (continuous_difference p.continuous.subtype_val q.continuous.subtype_val).subtype_mk _⟩,
    fun u hu => by
      change pairDifference (p u) (q u) = _
      rw [h u hu]
      exact Subtype.ext (difference_self (q u).property)⟩

def pairLeft (x : (N ⊕ B 𝕜) → I) : N → I := fun i => x (.inl i)

omit [Fintype N] in
theorem continuous_pairLeft : Continuous (pairLeft (𝕜 := 𝕜) (N := N)) :=
  continuous_pi fun i => continuous_apply (Sum.inl i : N ⊕ B 𝕜)

def pairRight (R : ℝ) (x : (N ⊕ B 𝕜) → I) : Euclid (B 𝕜) :=
  expand R (fun i => x (.inr i))

omit [Fintype N] in
theorem continuous_pairRight (R : ℝ) : Continuous (pairRight (𝕜 := 𝕜) (N := N) R) :=
  cont_expand continuous_const (continuous_pi fun i => continuous_apply (Sum.inr i : N ⊕ B 𝕜))

def pairProductCube (R : ℝ) (hR : 1 ≤ R) (p q : C(N → I, Idempotent A ι))
    (h : ∀ u ∈ Cube.boundary N, p u = q u) : Cubes A (ι × BI 𝕜) (N ⊕ B 𝕜) :=
  pairDifferenceCube
    ⟨fun u => pairProduct (pairRight R u) (p (pairLeft u)),
      continuous_pairProduct (continuous_pairRight R) (p.continuous.comp continuous_pairLeft)⟩
    ⟨fun u => pairProduct (pairRight R u) (q (pairLeft u)),
      continuous_pairProduct (continuous_pairRight R) (q.continuous.comp continuous_pairLeft)⟩
    (by
      rintro u ⟨i, hi⟩
      change pairProduct (pairRight R u) (p (pairLeft u)) =
        pairProduct (pairRight R u) (q (pairLeft u))
      cases i with
      | inl i => rw [h _ ⟨i, hi⟩]
      | inr i => exact pairProduct_outer (hR.trans (expand_boundary (by linarith) ⟨i, hi⟩)) _ _)

def scaledSusp (R : ℝ) (hR : 1 ≤ R) (p : Cubes A ι N) : Cubes A (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  ⟨⟨fun u => bott (pairRight R u) (p (pairLeft u)),
      continuous_bott (p.val.continuous.comp continuous_pairLeft) (continuous_pairRight R)⟩,
    by
      rintro u ⟨i, hi⟩
      change bott (pairRight R u) (p (pairLeft u)) = _
      cases i with
      | inl i =>
        rw [show p (pairLeft u) = reference A ι from p.property _ ⟨i, hi⟩, bott_ref]
      | inr i => exact bott_outer (hR.trans (expand_boundary (by linarith) ⟨i, hi⟩)) _⟩

omit [Fintype N] in
theorem scaledSusp_hom (R : ℝ) (hR : 1 ≤ R) (p : Cubes A ι N) :
    GenLoop.Homotopic (scaledSusp (𝕜 := 𝕜) R hR p) (Cubes.susp p) := by
  let radius (t : I) := R + (t : ℝ) * (1 - R)
  have hr : ∀ t, 1 ≤ radius t := fun t => by
    dsimp [radius]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hR)]
  have hcr : Continuous radius := continuous_const.add (continuous_subtype_val.mul_const _)
  let w (z : I × ((N ⊕ B 𝕜) → I)) := pairRight (radius z.1) z.2
  have hw : Continuous w := cont_expand (hcr.comp continuous_fst)
    (continuous_pi fun i => (continuous_apply (Sum.inr i : N ⊕ B 𝕜)).comp continuous_snd)
  refine post_hom (fun z => bott (w z) (p (pairLeft z.2)))
    (continuous_bott ((p.val.continuous.comp continuous_pairLeft).comp continuous_snd) hw)
    (fun u => ?_) (fun u => ?_) ?_
  · change bott (pairRight (radius 0) u) (p (pairLeft u)) = _
    have h₀ : radius 0 = R := by simp [radius]
    rw [h₀]
    rfl
  · change bott (pairRight (radius 1) u) (p (pairLeft u)) = _
    have h₁ : radius 1 = 1 := by simp [radius]
    rw [h₁]
    rfl
  · rintro t u ⟨i, hi⟩
    change bott (pairRight (radius t) u) (p (pairLeft u)) = _
    cases i with
    | inl i => rw [show p (pairLeft u) = reference A ι from p.property _ ⟨i, hi⟩, bott_ref]
    | inr i => exact bott_outer ((hr t).trans (expand_boundary (by linarith [hr t]) ⟨i, hi⟩)) _

omit [Fintype N] in
theorem pairProductCube_hom (R : ℝ) (hR : 1 ≤ R) (p q : C(N → I, Idempotent A ι))
    (h : ∀ u ∈ Cube.boundary N, p u = q u) :
    GenLoop.Homotopic
      (Cubes.place (Equiv.sumProdDistrib ι ι (BI 𝕜)).symm (pairProductCube R hR p q h))
      (scaledSusp R hR (pairDifferenceCube p q h)) := by
  let v (z : I × ((N ⊕ B 𝕜) → I)) := pairRight R z.2
  let p' (z : I × ((N ⊕ B 𝕜) → I)) := p (pairLeft z.2)
  let q' (z : I × ((N ⊕ B 𝕜) → I)) := q (pairLeft z.2)
  refine post_hom (fun z => pairBottPath z.1 (v z) (p' z) (q' z))
    (continuous_pairBottPath continuous_fst (continuous_pairRight R |>.comp continuous_snd)
      ((p.continuous.comp continuous_pairLeft).comp continuous_snd)
      ((q.continuous.comp continuous_pairLeft).comp continuous_snd))
    (fun u => pairBottPath_zero _ _ _) (fun u => pairBottPath_one _ _ _) ?_
  rintro t u ⟨i, hi⟩
  change pairBottPath t (pairRight R u) (p (pairLeft u)) (q (pairLeft u)) = _
  cases i with
  | inl i => rw [h _ ⟨i, hi⟩, pairBottPath_same]
  | inr i => exact pairBottPath_outer _ (hR.trans (expand_boundary (by linarith) ⟨i, hi⟩)) _ _

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] {j : ℤ}

theorem classAt_pairProduct (a : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (p q : C((axis 𝕜 j (a+1) → I), Idempotent A ι))
    (h : ∀ u ∈ Cube.boundary (axis 𝕜 j (a+1)), p u = q u) :
    classAt (a+1) (pairProductCube R hR p q h) = classAt a (pairDifferenceCube p q h) := by
  let e := (Equiv.sumProdDistrib ι ι (BI 𝕜)).symm
  calc
    classAt (a+1) (pairProductCube R hR p q h) =
        classAt (a+1) (Cubes.place e (pairProductCube R hR p q h)) :=
      (classAt_place _ _ _).symm
    _ = classAt (a+1) (scaledSusp R hR (pairDifferenceCube p q h)) :=
      classAt_hom _ (pairProductCube_hom R hR p q h)
    _ = classAt (a+1) (Cubes.susp (pairDifferenceCube p q h)) :=
      classAt_hom _ (scaledSusp_hom R hR _)
    _ = classAt a (pairDifferenceCube p q h) := classAt_susp _ _

end Bost.TopK
