module

public import Bost.CoefficientAssembly.CrossedLocalizedCube
public import Bost.CoefficientAssembly.PositionedCube
public import Bost.Graded.Localization.TransferCube

@[expose] public section

noncomputable section

open scoped Classical unitInterval Topology Topology.Homotopy
open Bost.Spec GenLoop

namespace Bost.CoefficientAssembly

open TopK CrossedProduct CrossedFamilyTransfer

variable {𝕜 : Type} [RCLike 𝕜] {G A ι J : Type} [Group G] [NormedRing A]
  [CompleteSpace A] [NormedAlgebra 𝕜 A] [Fintype ι] [DecidableEq ι]
  {α : IsometricAction 𝕜 G A}
  (b : Proper.Simplex G) (l : C((J → I), ι → Proper.Simplex G))
  (P Q : C((J → I), Idempotent (CrossedProduct α) ι))
  (hP : ∀ x, (P x).val ∈ crossedEndomorphisms α (l x))
  (hQ : ∀ x, (Q x).val ∈ crossedEndomorphisms α (l x))
  (hPQ : ∀ x ∈ Cube.boundary J, P x = Q x)

def positionedPairFamily : C((J → I), CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)) :=
  ⟨fun x => positionedPairDifference (l x) (P x) (Q x) (hP x) (hQ x),
    continuous_positionedPairDifference l.continuous P.continuous Q.continuous hP hQ⟩

include hPQ in
theorem positionedPairFamily_boundary (x : J → I) (hx : x ∈ Cube.boundary J) :
    (positionedPairFamily l P Q hP hQ x).val.2 = reference (CrossedProduct α) ι := by
  change pairDifference (P x) (Q x) = _
  rw [hPQ x hx]
  exact Subtype.ext (difference_self (Q x).property)

def positionedPairCube : CrossedCubes α b ι J :=
  positionedCube b (positionedPairFamily l P Q hP hQ)
    (positionedPairFamily_boundary l P Q hP hQ hPQ)

theorem crossedImage_positionedPairCube :
    crossedImage (positionedPairCube b l P Q hP hQ hPQ) = TopK.pairDifferenceCube P Q hPQ :=
  GenLoop.ext _ _ fun _ => rfl

section Transfer

variable [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] {Z : Type*} [TopologicalSpace Z]
  {L : WordLen G} {w B ε : ℝ} {m K : ℕ} {T : TransferData L w B m K ε}
  {p : Z → Matrix ι ι (CrossedProduct α)}
  (h : CrossedFamilyTransfer α.restrictScalarsReal T (fun x => (p x).map (realRingEquiv α)))
  (f g : C((J → I), Z))
  (hb : ∀ x ∈ Cube.boundary J, p (f x) = p (g x))
  (hf : ∀ x, p (f x) ∈ crossedEndomorphisms α (l x))
  (hg : ∀ x, p (g x) ∈ crossedEndomorphisms α (l x))

def transferPositions : C((J → I), T.S × ι → Proper.Simplex G) :=
  ⟨fun x i => l x i.2, continuous_pi fun i => (continuous_apply i.2).comp l.continuous⟩

def fixedSlice (t : I) (u : C((J → I), Z)) : C((J → I), Idempotent (CrossedProduct α) (T.S × ι)) := by
  let read : (J → I) → I × Z := fun x => (t, u x)
  have hc : Continuous read := continuous_const.prodMk u.continuous
  exact ⟨fun x => (fun v : I × Z => fixed α h v.1 v.2) (read x), (continuous_fixed α h).comp hc⟩

@[simp] theorem fixedSlice_apply (t : I) (u : C((J → I), Z)) (x : J → I) :
    fixedSlice h t u x = fixed α h t (u x) := rfl

theorem fixedSlice_controlled (t : I) (u : C((J → I), Z))
    (hu : ∀ x, p (u x) ∈ crossedEndomorphisms α (l x)) :
    ∀ x, (fixedSlice h t u x).val ∈ crossedEndomorphisms α (transferPositions (T := T) l x) :=
  fun x => (mem_crossedEndomorphisms _ _).2
    (fixed_relative α h t (u x) (l x) ((mem_crossedEndomorphisms _ _).1 (hu x)))

def positionedFixedPairCube (t : I) : CrossedCubes α b (T.S × ι) J :=
  positionedPairCube b (transferPositions l) (fixedSlice h t f) (fixedSlice h t g)
    (fixedSlice_controlled l h t f hf) (fixedSlice_controlled l h t g hg)
    (fun x hx => fixed_congr α h t (hb x hx))

theorem crossedImage_positionedFixedPairCube (t : I) :
    crossedImage (positionedFixedPairCube b l h f g hb hf hg t) = fixedPairCube α h f g hb t :=
  GenLoop.ext _ _ fun _ => rfl

private def fixedAlong (u : C((J → I), Z)) :
    C(I × (J → I), Idempotent (CrossedProduct α) (T.S × ι)) := by
  let read : I × (J → I) → I × Z := fun x => (x.1, u x.2)
  have hc : Continuous read := continuous_fst.prodMk (u.continuous.comp continuous_snd)
  exact ⟨fun x => (fun v : I × Z => fixed α h v.1 v.2) (read x), (continuous_fixed α h).comp hc⟩

theorem positionedFixedPairCube_hom :
    GenLoop.Homotopic (positionedFixedPairCube b l h f g hb hf hg 0)
      (positionedFixedPairCube b l h f g hb hf hg 1) := by
  let u := fixedAlong h f
  let v := fixedAlong h g
  let z := fun x : I × (J → I) => transferPositions (T := T) l x.2
  have hz : Continuous z := (transferPositions l).continuous.comp continuous_snd
  have hu : ∀ x, (u x).val ∈ crossedEndomorphisms α (z x) :=
    fun x => fixedSlice_controlled l h x.1 f hf x.2
  have hv : ∀ x, (v x).val ∈ crossedEndomorphisms α (z x) :=
    fun x => fixedSlice_controlled l h x.1 g hg x.2
  let F := fun x => positionedPairDifference (z x) (u x) (v x) (hu x) (hv x)
  have hF : Continuous F := continuous_positionedPairDifference hz u.continuous v.continuous hu hv
  refine post_hom (fun x => Quotient.mk _ (F x)) (continuous_quotient_mk'.comp hF)
    (fun _ => rfl) (fun _ => rfl) ?_
  intro t x hx
  apply crossedMk_eq_basepoint
  change pairDifference (fixed α h t (f x)) (fixed α h t (g x)) = _
  rw [fixed_congr α h t (hb x hx)]
  exact Subtype.ext (difference_self (fixed α h t (g x)).property)

theorem positionedFixedPairCube_start
    (ef : ∀ x, p (f x) = (P x).val) (eg : ∀ x, p (g x) = (Q x).val) :
    GenLoop.Homotopic (positionedFixedPairCube b l h f g hb hf hg 0)
      (crossedCubePlace (Loc.splitSlot (ι := ι) T.pt) (positionedPairCube b l P Q hP hQ hPQ)) := by
  let e := Loc.splitSlot (ι := ι) T.pt
  let F := positionedPairFamily (transferPositions l) (fixedSlice h 0 f) (fixedSlice h 0 g)
    (fixedSlice_controlled l h 0 f hf) (fixedSlice_controlled l h 0 g hg)
  have hF : ∀ x ∈ Cube.boundary J, (F x).val.2 = reference (CrossedProduct α) (T.S × ι) :=
    positionedPairFamily_boundary _ _ _ _ _ (fun x hx => fixed_congr α h 0 (hb x hx))
  let E := positionedPairFamily l P Q hP hQ
  let C : C((J → I), CrossedPositioned α (Proper.Simplex G) ((T.S × ι) ⊕ (T.S × ι))) :=
    ⟨fun x => crossedPlacePositioned b e (E x), (continuous_crossedPlacePositioned b e).comp E.continuous⟩
  have hC : ∀ x ∈ Cube.boundary J, (C x).val.2 = reference (CrossedProduct α) (T.S × ι) := by
    intro x hx
    change relabel e (blockSum (E x).val.2 (reference _ _)) = _
    rw [show (E x).val.2 = reference (CrossedProduct α) ι from
      positionedPairFamily_boundary l P Q hP hQ hPQ x hx, blockSum_ref, relabel_ref]
  have hmat : ∀ x, (F x).val.2 = (C x).val.2 := by
    intro x
    exact congrArg (fun S : Cubes (CrossedProduct α) (T.S × ι) J => S x)
      (fixedPairCube_start α h f g hb P Q ef eg hPQ)
  change GenLoop.Homotopic (positionedCube b F hF) (positionedCube b C hC)
  exact positionedCube_homotopic_of_matrix_eq b F C hF hC hmat

end Transfer

section Reference

open Matrix Bost.Telescope

private def rotationLabels (y : ι ⊕ ι → Proper.Simplex G) :
    (ι ⊕ ι) ⊕ (ι ⊕ ι) → Proper.Simplex G :=
  Sum.elim y (Sum.elim (fun i => y (.inr i)) (fun i => y (.inr i)))

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_rotationLabels :
    Continuous (rotationLabels (G := G) (ι := ι)) := by
  apply continuous_pi
  rintro (i | (i | i))
  · exact continuous_apply i
  · exact continuous_apply (Sum.inr (α := ι) i)
  · exact continuous_apply (Sum.inr (α := ι) i)

theorem positionedReference_controlled (y : ι ⊕ ι → Proper.Simplex G) :
    (reference (CrossedProduct α) ι).val ∈ crossedEndomorphisms α y := by
  change Ctrl y (onMatrix (continuousDiagonal α) (base ι (CrossedProduct α)))
  rw [onBase]
  exact reference_controlled y

private theorem referenceDifference_rotation_controlled
    (P : CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)) :
    Ctrl (rotationLabels P.val.1)
      (onMatrix (continuousDiagonal α) (difference P.val.2.val (base ι (CrossedProduct α)))) := by
  let e := Analytic.differenceCoords ι
  let y := Sum.elim (fun i => P.val.1 (.inr i)) (fun i => P.val.1 (.inr i))
  let E := crossedPlaceWith y (Equiv.refl (ι ⊕ ι)) P
  have hm : (difference P.val.2.val (base ι (CrossedProduct α))).submatrix e e =
      E.val.2.val := by
    change (difference P.val.2.val (base ι (CrossedProduct α))).submatrix e e =
      (TopK.relabel (Equiv.refl (ι ⊕ ι)) (blockSum P.val.2 (reference _ ι))).val
    rw [TopK.relabel_refl]
    exact congrArg Subtype.val (Analytic.orderedDifference_ref P.val.2)
  have he (i : (ι ⊕ ι) ⊕ (ι ⊕ ι)) : e (e i) = i := by
    rcases i with (i | i) | (i | i) <;> rfl
  have hM : E.val.2.val.submatrix e e =
      difference P.val.2.val (base ι (CrossedProduct α)) := by
    rw [← hm]
    apply Matrix.ext
    intro i j
    change difference P.val.2.val (base ι (CrossedProduct α)) (e (e i)) (e (e j)) = _
    rw [he i, he j]
  have hL : E.val.1 ∘ e = rotationLabels P.val.1 := by
    funext i
    rcases i with (i | i) | (i | i) <;> rfl
  have hE : Ctrl E.val.1 (onMatrix (continuousDiagonal α) E.val.2.val) := E.property
  have h := hE.reindex e.symm
  change Ctrl (E.val.1 ∘ e) ((onMatrix (continuousDiagonal α) E.val.2.val).submatrix e e) at h
  rw [hL, show (onMatrix (continuousDiagonal α) E.val.2.val).submatrix e e =
    onMatrix (continuousDiagonal α) (E.val.2.val.submatrix e e) from rfl, hM] at h
  exact h

private theorem referenceDifferencePath_controlled
    (t : I) (P : CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)) :
    (referenceDifferencePath (𝕜 := 𝕜) t P.val.2).val ∈
      crossedEndomorphisms α (rotationLabels P.val.1) := by
  let E := Ell1 G (CrossedProduct α)
  let f := continuousDiagonal α
  let s := scalarAt 𝕜 E ι t
  let y := fun i => P.val.1 (.inr i)
  have hs : Ctrl y s := (Ctrl.one y).smul _
  have hsmap : onMatrix f (scalarAt 𝕜 (CrossedProduct α) ι t) = s := by
    change onMatrix f (((t : ℝ) : 𝕜) • (1 : Matrix ι ι (CrossedProduct α))) =
      ((t : ℝ) : 𝕜) • (1 : Matrix ι ι E)
    have hOne := map_one (onMatrix (ι := ι) f)
    apply Matrix.ext
    intro i j
    change f (((t : ℝ) : 𝕜) • (1 : Matrix ι ι (CrossedProduct α)) i j) =
      ((t : ℝ) : 𝕜) • (1 : Matrix ι ι E) i j
    rw [f.map_smul]
    exact congrArg (fun a : E => ((t : ℝ) : 𝕜) • a) (congrFun (congrFun hOne i) j)
  have htp : Ctrl (rotationLabels P.val.1) (fromBlocks (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) E) 0 0 (turn s)) :=
    (Ctrl.one P.val.1).fromBlocks (turn_controlled hs)
  have htn : Ctrl (rotationLabels P.val.1) (fromBlocks (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) E) 0 0 (turn (-s))) :=
    (Ctrl.one P.val.1).fromBlocks (turn_controlled hs.neg)
  change Ctrl (rotationLabels P.val.1) (onMatrix f (referenceDifferencePath (𝕜 := 𝕜) t P.val.2).val)
  simp only [referenceDifferencePath_val, map_mul, onBlocks, map_zero, map_one, onTurn, map_neg, hsmap]
  exact (htn.mul (referenceDifference_rotation_controlled P)).mul htp

private def positionedReferenceRotation (t : I) (P : CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)) :
    CrossedPositioned α (Proper.Simplex G) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) :=
  ⟨(rotationLabels P.val.1, referenceDifferencePath (𝕜 := 𝕜) t P.val.2),
    referenceDifferencePath_controlled t P⟩

private theorem continuous_positionedReferenceRotation :
    Continuous fun v : I × CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι) =>
      positionedReferenceRotation v.1 v.2 := by
  apply Continuous.subtype_mk
  exact (continuous_rotationLabels.comp ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)).prodMk
    (continuous_referenceDifferencePath continuous_fst
      ((continuous_snd.comp continuous_subtype_val).comp continuous_snd))

variable (U : C((J → I), CrossedPositioned α (Proper.Simplex G) (ι ⊕ ι)))
  (hu : ∀ x ∈ Cube.boundary J, (U x).val.2 = reference (CrossedProduct α) ι)

def inputPositions : C((J → I), (ι ⊕ ι) → Proper.Simplex G) :=
  ⟨fun x => (U x).val.1, (continuous_fst.comp continuous_subtype_val).comp U.continuous⟩

def inputMatrices : C((J → I), Idempotent (CrossedProduct α) (ι ⊕ ι)) :=
  ⟨fun x => (U x).val.2, (continuous_snd.comp continuous_subtype_val).comp U.continuous⟩

def positionedReferenceDifferenceCube : CrossedCubes α b (ι ⊕ ι) J :=
  positionedPairCube b (inputPositions U) (inputMatrices U)
    (ContinuousMap.const _ (reference (CrossedProduct α) ι))
    (fun x => (U x).property) (fun x => positionedReference_controlled ((U x).val.1)) hu

theorem positionedReferenceDifferenceCube_hom :
    GenLoop.Homotopic (positionedReferenceDifferenceCube b U hu)
      (crossedCubePlace (Equiv.refl (ι ⊕ ι)) (positionedCube b U hu)) := by
  let E := positionedPairFamily (inputPositions U) (inputMatrices U)
    (ContinuousMap.const _ (reference (CrossedProduct α) ι))
    (fun x => (U x).property) (fun x => positionedReference_controlled ((U x).val.1))
  have hE : ∀ x ∈ Cube.boundary J, (E x).val.2 = reference (CrossedProduct α) (ι ⊕ ι) := by
    intro x hx
    change pairDifference (U x).val.2 (reference (CrossedProduct α) ι) = _
    rw [hu x hx]
    exact Subtype.ext (difference_self (reference (CrossedProduct α) ι).property)
  let e := Equiv.refl (ι ⊕ ι)
  let D : C((J → I), CrossedPositioned α (Proper.Simplex G) ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :=
    ⟨fun x => crossedPlacePositioned b e (U x), (continuous_crossedPlacePositioned b e).comp U.continuous⟩
  have hD : ∀ x ∈ Cube.boundary J, (D x).val.2 = reference (CrossedProduct α) (ι ⊕ ι) := by
    intro x hx
    change TopK.relabel e (blockSum (U x).val.2 (reference _ ι)) = _
    rw [hu x hx, blockSum_ref, relabel_ref]
  let F (t : I) : C((J → I), CrossedPositioned α (Proper.Simplex G) ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :=
    ⟨fun x => positionedReferenceRotation t (U x),
      continuous_positionedReferenceRotation.comp (continuous_const.prodMk U.continuous)⟩
  have hF (t : I) : ∀ x ∈ Cube.boundary J, (F t x).val.2 = reference (CrossedProduct α) (ι ⊕ ι) := by
    intro x hx
    change referenceDifferencePath (𝕜 := 𝕜) t (U x).val.2 = _
    rw [hu x hx]
    exact referenceDifferencePath_ref t
  have h₀ : GenLoop.Homotopic (positionedCube b E hE) (positionedCube b (F 0) (hF 0)) :=
    positionedCube_homotopic_of_matrix_eq b E (F 0) hE (hF 0)
      (fun x => (referenceDifferencePath_zero (𝕜 := 𝕜) (U x).val.2).symm)
  have h₁ : GenLoop.Homotopic (positionedCube b (F 1) (hF 1)) (positionedCube b D hD) := by
    apply positionedCube_homotopic_of_matrix_eq
    intro x
    change referenceDifferencePath (𝕜 := 𝕜) 1 (U x).val.2 =
      TopK.relabel e (blockSum (U x).val.2 (reference _ ι))
    rw [referenceDifferencePath_one, TopK.relabel_refl]
  have h : GenLoop.Homotopic (positionedCube b (F 0) (hF 0)) (positionedCube b (F 1) (hF 1)) :=
    post_hom (fun v => Quotient.mk _ (positionedReferenceRotation v.1 (U v.2)))
      (continuous_quotient_mk'.comp (continuous_positionedReferenceRotation.comp
        (continuous_fst.prodMk (U.continuous.comp continuous_snd))))
      (fun _ => rfl) (fun _ => rfl)
      (fun t x hx => crossedMk_eq_basepoint b _ (hF t x hx))
  change GenLoop.Homotopic (positionedCube b E hE) (positionedCube b D hD)
  exact h₀.trans (h.trans h₁)

end Reference

end Bost.CoefficientAssembly
