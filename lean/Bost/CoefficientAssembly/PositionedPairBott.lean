module

public import Bost.CoefficientAssembly.CrossedSized
public import Bost.CoefficientAssembly.PositionedTransferStart

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Matrix Bost.Spec Bost.Telescope Bost.TopK GenLoop

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G A ι N : Type} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] [Fintype ι] [DecidableEq ι]
  {α : IsometricAction 𝕜 G A}

private theorem onPairProduct (v : Euclid (B 𝕜)) (p : Idempotent (CrossedProduct α) ι) :
    onMatrix (continuousDiagonal α) (pairProduct v p).val =
      (pairProduct v ⟨onMatrix (continuousDiagonal α) p.val, by rw [← map_mul, p.property]⟩).val := by
  change onMatrix (continuousDiagonal α) (productMat v p.val) =
    productMat v (onMatrix (continuousDiagonal α) p.val)
  simp only [productMat, map_add, onSkron, map_sub, map_one]

private theorem pairProduct_controlled (v : Euclid (B 𝕜)) (l : ι → Proper.Simplex G)
    (p : Idempotent (CrossedProduct α) ι) (hp : p.val ∈ crossedEndomorphisms α l) :
    (pairProduct v p).val ∈ crossedEndomorphisms α (fun i : ι × BI 𝕜 => l i.1) := by
  change Ctrl (fun i : ι × BI 𝕜 => l i.1) (onMatrix (continuousDiagonal α) (pairProduct v p).val)
  rw [onPairProduct]
  exact (hp.skron _).add (((Ctrl.one _).sub hp).skron _)

private theorem rotateAgainst_controlled (t : I) (l : ι → Proper.Simplex G)
    (p q : Idempotent (CrossedProduct α) ι)
    (hp : p.val ∈ crossedEndomorphisms α l) (hq : q.val ∈ crossedEndomorphisms α l) :
    (rotateAgainst (𝕜 := 𝕜) t p q).val ∈ crossedEndomorphisms α (Sum.elim l l) := by
  let f := continuousDiagonal α
  let c := ((t : ℝ) : 𝕜)
  let x : Matrix ι ι (CrossedProduct α) := c • (1 - q.val)
  have hxmap : onMatrix f x = c • (1 - onMatrix f q.val) := by
    have he : onMatrix f (1 - q.val) = 1 - onMatrix f q.val := by rw [map_sub, map_one]
    rw [← he]
    exact Matrix.ext fun i j => f.map_smul _ _
  have hd : Ctrl l (1 - onMatrix f q.val) := (Ctrl.one l).sub hq
  have hx : Ctrl l (onMatrix f x) := by rw [hxmap]; exact hd.smul c
  change Ctrl (Sum.elim l l) (onMatrix f (turn x * fromBlocks p.val 0 0 (1 - q.val) * turn (-x)))
  simp only [map_mul, onTurn, onBlocks, map_zero, map_sub, map_one, map_neg]
  exact ((turn_controlled hx).mul (hp.fromBlocks hd)).mul (turn_controlled hx.neg)

private def positionedPairPath (t : I) (v : Euclid (B 𝕜)) (l : ι → Proper.Simplex G)
    (p q : Idempotent (CrossedProduct α) ι)
    (hp : p.val ∈ crossedEndomorphisms α l) (hq : q.val ∈ crossedEndomorphisms α l) :
    CrossedPositioned α (Proper.Simplex G) (Next 𝕜 ι ⊕ Next 𝕜 ι) :=
  positionedPairDifference (fun i => Sum.elim l l i.1)
    (pairProduct v (rotateAgainst (𝕜 := 𝕜) t p q)) (pairProduct v (rotateAgainst (𝕜 := 𝕜) t q q))
    (pairProduct_controlled v _ _ (rotateAgainst_controlled t l p q hp hq))
    (pairProduct_controlled v _ _ (rotateAgainst_controlled t l q q hq hq))

private theorem continuous_positionedPairPath {Z : Type*} [TopologicalSpace Z]
    {t : Z → I} {v : Z → Euclid (B 𝕜)} {l : Z → ι → Proper.Simplex G}
    {p q : Z → Idempotent (CrossedProduct α) ι}
    (ht : Continuous t) (hv : Continuous v) (hl : Continuous l) (hp : Continuous p) (hq : Continuous q)
    (hpc : ∀ x, (p x).val ∈ crossedEndomorphisms α (l x))
    (hqc : ∀ x, (q x).val ∈ crossedEndomorphisms α (l x)) :
    Continuous fun x => positionedPairPath (t x) (v x) (l x) (p x) (q x) (hpc x) (hqc x) := by
  have hc : Continuous fun (x : Z) (i : Next 𝕜 ι) => Sum.elim (l x) (l x) i.1 := by
    apply continuous_pi
    rintro ⟨(i | i), k⟩ <;> exact (continuous_apply i).comp hl
  exact continuous_positionedPairDifference hc
    (continuous_pairProduct hv (continuous_rotateAgainst (𝕜 := 𝕜) ht hp hq))
    (continuous_pairProduct hv (continuous_rotateAgainst (𝕜 := 𝕜) ht hq hq)) _ _

variable (b : Proper.Simplex G) (R : ℝ) (hR : 1 ≤ R)
  (l : C((N → I), ι → Proper.Simplex G))
  (p q : C((N → I), Idempotent (CrossedProduct α) ι))
  (hp : ∀ u, (p u).val ∈ crossedEndomorphisms α (l u))
  (hq : ∀ u, (q u).val ∈ crossedEndomorphisms α (l u))
  (hb : ∀ u ∈ Cube.boundary N, p u = q u)

def positionedProductLabels : C(((N ⊕ B 𝕜) → I), ι × BI 𝕜 → Proper.Simplex G) :=
  ⟨fun u i => l (pairLeft u) i.1,
    continuous_pi fun i => (continuous_apply i.1).comp (l.continuous.comp continuous_pairLeft)⟩

def positionedProductFamily (p : C((N → I), Idempotent (CrossedProduct α) ι)) :
    C(((N ⊕ B 𝕜) → I), Idempotent (CrossedProduct α) (ι × BI 𝕜)) :=
  ⟨fun u => pairProduct (pairRight R u) (p (pairLeft u)),
    continuous_pairProduct (continuous_pairRight R) (p.continuous.comp continuous_pairLeft)⟩

include hp in
theorem positionedProductFamily_controlled (u : (N ⊕ B 𝕜) → I) :
    (positionedProductFamily R p u).val ∈ crossedEndomorphisms α (positionedProductLabels l u) :=
  pairProduct_controlled _ _ _ (hp (pairLeft u))

include hR hb in
theorem positionedProductFamily_boundary (u : (N ⊕ B 𝕜) → I) (hu : u ∈ Cube.boundary (N ⊕ B 𝕜)) :
    positionedProductFamily R p u = positionedProductFamily R q u := by
  change pairProduct (pairRight R u) (p (pairLeft u)) = pairProduct (pairRight R u) (q (pairLeft u))
  obtain ⟨i, hi⟩ := hu
  cases i with
  | inl i => rw [hb _ ⟨i, hi⟩]
  | inr i => exact pairProduct_outer (hR.trans (expand_boundary (by linarith) ⟨i, hi⟩)) _ _

def positionedPairProductCube : CrossedCubes α b (ι × BI 𝕜) (N ⊕ B 𝕜) :=
  positionedPairCube b (positionedProductLabels l) (positionedProductFamily R p)
    (positionedProductFamily R q) (positionedProductFamily_controlled R l p hp)
    (positionedProductFamily_controlled R l q hq) (positionedProductFamily_boundary R hR p q hb)

variable (𝕜) in
def crossedScaledSusp (R : ℝ) (hR : 1 ≤ R) {x : Proper.Simplex G} (c : CrossedCubes α x ι N) :
    CrossedCubes α x (Next 𝕜 ι) (N ⊕ B 𝕜) := by
  let read : ((N ⊕ B 𝕜) → I) → Euclid (B 𝕜) × CrossedProjections α (Proper.Simplex G) ι :=
    fun u => (pairRight R u, c (pairLeft u))
  have hc : Continuous read := (continuous_pairRight R).prodMk (c.val.continuous.comp continuous_pairLeft)
  exact ⟨⟨(fun w : Euclid (B 𝕜) × CrossedProjections α (Proper.Simplex G) ι =>
      crossedUnpaddedBott w.1 w.2) ∘ read, continuous_crossedUnpaddedBott.comp hc⟩, by
      rintro u ⟨i, hi⟩
      change crossedUnpaddedBott (pairRight R u) (c (pairLeft u)) = _
      cases i with
      | inl i =>
        rw [show c (pairLeft u) = crossedBasepoint x from c.property _ ⟨i, hi⟩, crossedUnpaddedBott_base]
      | inr i => exact crossedUnpaddedBott_outer x (hR.trans (expand_boundary (by linarith) ⟨i, hi⟩)) _⟩

theorem crossedScaledSusp_hom {x : Proper.Simplex G} (c : CrossedCubes α x ι N) :
    GenLoop.Homotopic (crossedScaledSusp 𝕜 R hR c) (crossedCubeSusp c) := by
  let radius (t : I) := R + (t : ℝ) * (1 - R)
  have hr : ∀ t, 1 ≤ radius t := fun t => by
    dsimp [radius]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hR)]
  have hcr : Continuous radius := continuous_const.add (continuous_subtype_val.mul_const _)
  let v (z : I × ((N ⊕ B 𝕜) → I)) := pairRight (radius z.1) z.2
  have hv : Continuous v := cont_expand (hcr.comp continuous_fst)
    (continuous_pi fun i => (continuous_apply (Sum.inr i : N ⊕ B 𝕜)).comp continuous_snd)
  let read : I × ((N ⊕ B 𝕜) → I) → Euclid (B 𝕜) × CrossedProjections α (Proper.Simplex G) ι :=
    fun z => (v z, c (pairLeft z.2))
  have hc : Continuous read := hv.prodMk ((c.val.continuous.comp continuous_pairLeft).comp continuous_snd)
  refine post_hom ((fun w : Euclid (B 𝕜) × CrossedProjections α (Proper.Simplex G) ι =>
      crossedUnpaddedBott w.1 w.2) ∘ read)
    (continuous_crossedUnpaddedBott.comp hc) ?_ ?_ ?_
  · intro u
    change crossedUnpaddedBott (pairRight (radius 0) u) (c (pairLeft u)) = _
    rw [show radius 0 = R by simp [radius]]
    rfl
  · intro u
    change crossedUnpaddedBott (pairRight (radius 1) u) (c (pairLeft u)) = _
    rw [show radius 1 = 1 by simp [radius]]
    rfl
  · rintro t u ⟨i, hi⟩
    change crossedUnpaddedBott (pairRight (radius t) u) (c (pairLeft u)) = _
    cases i with
    | inl i =>
      rw [show c (pairLeft u) = crossedBasepoint x from c.property _ ⟨i, hi⟩, crossedUnpaddedBott_base]
    | inr i => exact crossedUnpaddedBott_outer x ((hr t).trans
        (expand_boundary (by linarith [hr t]) ⟨i, hi⟩)) _

private def comparisonFamily (t : I) :
    C(((N ⊕ B 𝕜) → I), CrossedPositioned α (Proper.Simplex G) (Next 𝕜 ι ⊕ Next 𝕜 ι)) :=
  ⟨fun u => positionedPairPath t (pairRight R u) (l (pairLeft u)) (p (pairLeft u)) (q (pairLeft u))
      (hp (pairLeft u)) (hq (pairLeft u)),
    continuous_positionedPairPath continuous_const (continuous_pairRight R)
      (l.continuous.comp continuous_pairLeft) (p.continuous.comp continuous_pairLeft)
      (q.continuous.comp continuous_pairLeft) _ _⟩

include hR hb in
private theorem comparisonFamily_boundary (t : I) (u : (N ⊕ B 𝕜) → I)
    (hu : u ∈ Cube.boundary (N ⊕ B 𝕜)) :
    (comparisonFamily R l p q hp hq t u).val.2 = reference (CrossedProduct α) (Next 𝕜 ι) := by
  change pairBottPath t (pairRight R u) (p (pairLeft u)) (q (pairLeft u)) = _
  obtain ⟨i, hi⟩ := hu
  cases i with
  | inl i => rw [hb _ ⟨i, hi⟩, pairBottPath_same]
  | inr i => exact pairBottPath_outer t (hR.trans (expand_boundary (by linarith) ⟨i, hi⟩)) _ _

private def comparisonCube (t : I) : CrossedCubes α b (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  positionedCube b (comparisonFamily R l p q hp hq t) (comparisonFamily_boundary R hR l p q hp hq hb t)

private theorem comparisonCube_hom :
    GenLoop.Homotopic (comparisonCube b R hR l p q hp hq hb 0) (comparisonCube b R hR l p q hp hq hb 1) := by
  let F (w : I × ((N ⊕ B 𝕜) → I)) := comparisonFamily R l p q hp hq w.1 w.2
  have hF : Continuous F := continuous_positionedPairPath continuous_fst
    ((continuous_pairRight R).comp continuous_snd)
    ((l.continuous.comp continuous_pairLeft).comp continuous_snd)
    ((p.continuous.comp continuous_pairLeft).comp continuous_snd)
    ((q.continuous.comp continuous_pairLeft).comp continuous_snd)
    (fun w => hp (pairLeft w.2)) (fun w => hq (pairLeft w.2))
  exact post_hom (fun w => Quotient.mk _ (F w)) (continuous_quotient_mk'.comp hF)
    (fun _ => rfl) (fun _ => rfl) fun t u hu =>
      crossedMk_eq_basepoint b _ (comparisonFamily_boundary R hR l p q hp hq hb t u hu)

private theorem comparisonCube_zero :
    GenLoop.Homotopic (comparisonCube b R hR l p q hp hq hb 0)
      (crossedCubePlace (Equiv.sumProdDistrib ι ι (BI 𝕜)).symm
        (positionedPairProductCube b R hR l p q hp hq hb)) := by
  let e := (Equiv.sumProdDistrib ι ι (BI 𝕜)).symm
  let E := positionedPairFamily (positionedProductLabels l) (positionedProductFamily R p)
    (positionedProductFamily R q) (positionedProductFamily_controlled R l p hp)
    (positionedProductFamily_controlled R l q hq)
  let F : C(((N ⊕ B 𝕜) → I), CrossedPositioned α (Proper.Simplex G) (Next 𝕜 ι ⊕ Next 𝕜 ι)) :=
    ⟨fun u => crossedPlacePositioned b e (E u), (continuous_crossedPlacePositioned b e).comp E.continuous⟩
  have hF (u) (hu : u ∈ Cube.boundary (N ⊕ B 𝕜)) : (F u).val.2 = reference (CrossedProduct α) (Next 𝕜 ι) := by
    change TopK.relabel e (TopK.blockSum (E u).val.2 (reference _ _)) = _
    rw [show (E u).val.2 = reference (CrossedProduct α) (ι × BI 𝕜) from
      positionedPairFamily_boundary _ _ _ _ _ (positionedProductFamily_boundary R hR p q hb) u hu,
      blockSum_ref, relabel_ref]
  change GenLoop.Homotopic (comparisonCube b R hR l p q hp hq hb 0) (positionedCube b F hF)
  exact positionedCube_homotopic_of_matrix_eq b _ F _ hF fun u =>
    pairBottPath_zero (pairRight R u) (p (pairLeft u)) (q (pairLeft u))

private theorem comparisonCube_one :
    GenLoop.Homotopic (comparisonCube b R hR l p q hp hq hb 1)
      (crossedScaledSusp 𝕜 R hR (positionedPairCube b l p q hp hq hb)) := by
  let E := positionedPairFamily l p q hp hq
  let F : C(((N ⊕ B 𝕜) → I), CrossedPositioned α (Proper.Simplex G) (Next 𝕜 ι ⊕ Next 𝕜 ι)) :=
    ⟨fun u => crossedUnpaddedPositioned (pairRight R u) (E (pairLeft u)),
      continuous_crossedUnpaddedPositioned.comp
        ((continuous_pairRight R).prodMk (E.continuous.comp continuous_pairLeft))⟩
  have hF (u) (hu : u ∈ Cube.boundary (N ⊕ B 𝕜)) : (F u).val.2 = reference (CrossedProduct α) (Next 𝕜 ι) := by
    change TopK.bott (pairRight R u) (E (pairLeft u)).val.2 = _
    rcases hu with ⟨i, hi⟩
    cases i with
    | inl i => rw [positionedPairFamily_boundary l p q hp hq hb _ ⟨i, hi⟩, TopK.bott_ref]
    | inr i => exact TopK.bott_outer (hR.trans (expand_boundary (by linarith) ⟨i, hi⟩)) _
  change GenLoop.Homotopic (comparisonCube b R hR l p q hp hq hb 1) (positionedCube b F hF)
  exact positionedCube_homotopic_of_matrix_eq b _ F _ hF fun u =>
    pairBottPath_one (pairRight R u) (p (pairLeft u)) (q (pairLeft u))

theorem positionedPairProductCube_hom : GenLoop.Homotopic
    (crossedCubePlace (Equiv.sumProdDistrib ι ι (BI 𝕜)).symm
      (positionedPairProductCube b R hR l p q hp hq hb))
    (crossedCubeSusp (positionedPairCube b l p q hp hq hb)) :=
  (comparisonCube_zero b R hR l p q hp hq hb).symm.trans <|
    (comparisonCube_hom b R hR l p q hp hq hb).trans <|
      (comparisonCube_one b R hR l p q hp hq hb).trans (crossedScaledSusp_hom R hR _)

end Bost.CoefficientAssembly

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G A ι : Type} [Group G] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  [Fintype ι] [DecidableEq ι] {α : IsometricAction 𝕜 G A} {j : ℤ}

theorem crossedClassAt_positionedPairProduct (a : ℕ) (b : Proper.Simplex G) (R : ℝ) (hR : 1 ≤ R)
    (l : C((axis 𝕜 j (a+1) → I), ι → Proper.Simplex G))
    (p q : C((axis 𝕜 j (a+1) → I), Idempotent (CrossedProduct α) ι))
    (hp : ∀ u, (p u).val ∈ crossedEndomorphisms α (l u))
    (hq : ∀ u, (q u).val ∈ crossedEndomorphisms α (l u))
    (hb : ∀ u ∈ Cube.boundary (axis 𝕜 j (a+1)), p u = q u) :
    crossedClassAt (j := j) (a+1) (positionedPairProductCube b R hR l p q hp hq hb) =
      crossedClassAt (j := j) a (positionedPairCube b l p q hp hq hb) := by
  let e := (Equiv.sumProdDistrib ι ι (BI 𝕜)).symm
  exact (crossedClassAt_place (j := j) (a+1) e (positionedPairProductCube b R hR l p q hp hq hb)).symm.trans <|
    (crossedClassAt_hom (j := j) (a+1) (positionedPairProductCube_hom b R hR l p q hp hq hb)).trans <|
      crossedClassAt_susp (j := j) a (positionedPairCube b l p q hp hq hb)

end Bost.CoefficientAssembly
