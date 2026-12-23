module

public import Bost.Graded.Localization.Transfer
public import Bost.CoefficientAssembly.ReferenceDifference
public import Bost.Loc.Slot

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator

namespace Bost.TopK

open Matrix Spec Telescope
variable {R : Type*} [NormedRing R] {ι J : Type} [Fintype ι] [DecidableEq ι]
  {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 R]

private theorem pairDifference_hom {u v : I × (J → I) → Idempotent R ι}
    (hu : Continuous u) (hv : Continuous v) {P Q : Cubes R ι J}
    (h₀ : ∀ x, pairDifference (u (0, x)) (v (0, x)) = P x)
    (h₁ : ∀ x, pairDifference (u (1, x)) (v (1, x)) = Q x)
    (hb : ∀ t x, x ∈ Cube.boundary J → u (t, x) = v (t, x)) :
    GenLoop.Homotopic P Q :=
  post_hom (fun z => pairDifference (u z) (v z))
    ((continuous_difference hu.subtype_val hv.subtype_val).subtype_mk _) h₀ h₁
    (fun t x hx => by
      rw [hb t x hx]
      exact Subtype.ext (difference_self (v (t, x)).property))

variable {Z : Type*} [TopologicalSpace Z]

def parameterPairCube (F : C(I × Z, Idempotent R ι)) (f g : C((J → I), Z))
    (hb : ∀ t x, x ∈ Cube.boundary J → F (t, f x) = F (t, g x)) (t : I) : Cubes R ι J :=
  pairDifferenceCube (F.comp ⟨fun x => (t, f x), continuous_const.prodMk f.continuous⟩)
    (F.comp ⟨fun x => (t, g x), continuous_const.prodMk g.continuous⟩) (hb t)

theorem parameterPairCube_hom (F : C(I × Z, Idempotent R ι)) (f g : C((J → I), Z))
    (hb : ∀ t x, x ∈ Cube.boundary J → F (t, f x) = F (t, g x)) :
    GenLoop.Homotopic (parameterPairCube F f g hb 0) (parameterPairCube F f g hb 1) := by
  let u := fun v : I × (J → I) => F (v.1, f v.2)
  let v := fun v : I × (J → I) => F (v.1, g v.2)
  have hu : Continuous u := F.continuous.comp
    (continuous_fst.prodMk (f.continuous.comp continuous_snd))
  have hv : Continuous v := F.continuous.comp
    (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  exact pairDifference_hom hu hv (fun _ => rfl) (fun _ => rfl) hb

end Bost.TopK

namespace Bost.CrossedFamilyTransfer

open CrossedProduct TopK Spec Telescope Matrix
variable {𝕜 : Type} [RCLike 𝕜] {G A : Type} {ι J : Type} [Group G] [NormedRing A]
  [CompleteSpace A] [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A]
  [Fintype ι] [DecidableEq ι] {Z : Type*} [TopologicalSpace Z]
  {L : WordLen G} {w B ε : ℝ} {m K : ℕ} {T : TransferData L w B m K ε}
  (α : IsometricAction 𝕜 G A) {p : Z → Matrix ι ι (CrossedProduct α)}
  (h : CrossedFamilyTransfer α.restrictScalarsReal T (fun x => (p x).map (realRingEquiv α)))

def fixed (t : I) (x : Z) : Idempotent (CrossedProduct α) (T.S × ι) := by
  let e := (realRingEquiv α).symm
  let q := T.crossedFix α.restrictScalarsReal t ((p x).map (realRingEquiv α))
  refine ⟨q.map e, ?_⟩
  change e.toRingHom.mapMatrix q * e.toRingHom.mapMatrix q = e.toRingHom.mapMatrix q
  rw [← map_mul, h.idempotent t x]

theorem continuous_fixed : Continuous fun v : I × Z => fixed α h v.1 v.2 :=
  (h.continuous_homotopy.matrix_map (continuous_realRingEquiv_symm α)).subtype_mk _

theorem fixed_congr (t : I) {x y : Z} (he : p x = p y) :
    fixed α h t x = fixed α h t y := by
  apply Subtype.ext
  change (T.crossedFix α.restrictScalarsReal t ((p x).map (realRingEquiv α))).map
    (realRingEquiv α).symm = (T.crossedFix α.restrictScalarsReal t ((p y).map (realRingEquiv α))).map
    (realRingEquiv α).symm
  rw [he]

theorem fixed_relative {X : Type} [MulAction G X] (t : I) (x : Z) (y : ι → X)
    (hy : ∀ i j g, p x i j g ≠ 0 → y i = g • y j)
    (i j : T.S × ι) (g : G) (hg : (fixed α h t x).val i j g ≠ 0) :
    y i.2 = g • y j.2 :=
  h.relative x y hy t i j g hg

theorem continuous_fixed_relative {W : Type*} {X : Type} [TopologicalSpace W] [TopologicalSpace X]
    [MulAction G X] (f : W → Z) (y : W → ι → X) (hy : ∀ i, Continuous fun z => y z i)
    (hctrl : ∀ z i j g, p (f z) i j g ≠ 0 → y z i = g • y z j) :
    (∀ i : T.S × ι, Continuous fun z => y z i.2) ∧
      ∀ (t : I) z (i j : T.S × ι) g, (fixed α h t (f z)).val i j g ≠ 0 →
        y z i.2 = g • y z j.2 :=
  ⟨fun i => hy i.2, fun t z i j g => fixed_relative α h t (f z) (y z) (hctrl z) i j g⟩

def fixedMap : C(I × Z, Idempotent (CrossedProduct α) (T.S × ι)) :=
  ⟨fun v => fixed α h v.1 v.2, continuous_fixed α h⟩

def fixedPairCube (f g : C((J → I), Z))
    (hb : ∀ x ∈ Cube.boundary J, p (f x) = p (g x)) (t : I) :
    Cubes (CrossedProduct α) (T.S × ι) J :=
  parameterPairCube (fixedMap α h) f g (fun t x hx => fixed_congr α h t (hb x hx)) t

@[simp] theorem fixedPairCube_apply (f g : C((J → I), Z))
    (hb : ∀ x ∈ Cube.boundary J, p (f x) = p (g x)) (t : I) (x : J → I) :
    fixedPairCube α h f g hb t x = pairDifference (fixed α h t (f x)) (fixed α h t (g x)) := rfl

theorem fixedPairCube_hom (f g : C((J → I), Z))
    (hb : ∀ x ∈ Cube.boundary J, p (f x) = p (g x)) :
    GenLoop.Homotopic (fixedPairCube α h f g hb 0) (fixedPairCube α h f g hb 1) :=
  parameterPairCube_hom (fixedMap α h) f g (fun t x hx => fixed_congr α h t (hb x hx))

def fixedCube (f : C((J → I), Z)) (z₀ : Z)
    (hb : ∀ x ∈ Cube.boundary J, p (f x) = p z₀) (t : I) :
    Cubes (CrossedProduct α) (T.S × ι) J :=
  fixedPairCube α h f (ContinuousMap.const _ z₀) hb t

@[simp] theorem fixedCube_apply (f : C((J → I), Z)) (z₀ : Z)
    (hb : ∀ x ∈ Cube.boundary J, p (f x) = p z₀) (t : I) (x : J → I) :
    fixedCube α h f z₀ hb t x = pairDifference (fixed α h t (f x)) (fixed α h t z₀) := rfl

theorem fixedCube_hom (f : C((J → I), Z)) (z₀ : Z)
    (hb : ∀ x ∈ Cube.boundary J, p (f x) = p z₀) :
    GenLoop.Homotopic (fixedCube α h f z₀ hb 0) (fixedCube α h f z₀ hb 1) :=
  fixedPairCube_hom α h f (ContinuousMap.const _ z₀) hb

def rest : Matrix ({s : T.S // s ≠ T.pt} × ι) ({s : T.S // s ≠ T.pt} × ι)
    (CrossedProduct α) :=
  Matrix.diagonal fun i => if T.ref i.1.1 then 1 else 0

omit [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] in
theorem rest_idem : rest (ι := ι) (T := T) α * rest α = rest α := by
  rw [rest, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

theorem fixed_start_blocks (x : Z) :
    (fixed α h 0 x).val.submatrix (Loc.splitSlot T.pt) (Loc.splitSlot T.pt) =
      Matrix.fromBlocks (p x) 0 0 (rest (T := T) α) := by
  have he (i j : T.S × ι) : (fixed α h 0 x).val i j =
      if i.1 = j.1 then if i.1 = T.pt then p x i.2 j.2
        else if T.ref i.1 then (1 : Matrix ι ι (CrossedProduct α)) i.2 j.2 else 0 else 0 := by
    change (realRingEquiv α).symm
      (T.crossedFix α.restrictScalarsReal 0 ((p x).map (realRingEquiv α)) i j) = _
    rw [h.start x i j]
    split_ifs <;> simp [Matrix.one_apply, apply_ite]
    split <;> simp_all
  apply Matrix.ext
  rintro (i | ⟨⟨s, hs⟩, i⟩) (j | ⟨⟨t, ht⟩, j⟩)
  · simp [Matrix.submatrix, Loc.splitSlot, he]
  · simp [Matrix.submatrix, Loc.splitSlot, he, Ne.symm ht]
  · simp [Matrix.submatrix, Loc.splitSlot, he, hs]
  · by_cases he' : s = t <;> by_cases hd : i = j <;>
      simp [Matrix.submatrix, Loc.splitSlot, he, rest, Matrix.one_apply, he', hd, ht]

theorem fixedPairCube_start (f g : C((J → I), Z))
    (hb : ∀ x ∈ Cube.boundary J, p (f x) = p (g x))
    (P Q : C((J → I), Idempotent (CrossedProduct α) ι))
    (hp : ∀ x, p (f x) = (P x).val) (hq : ∀ x, p (g x) = (Q x).val)
    (hPQ : ∀ x ∈ Cube.boundary J, P x = Q x) :
    fixedPairCube α h f g hb 0 = Cubes.place (Loc.splitSlot T.pt) (pairDifferenceCube P Q hPQ) := by
  let e := Loc.splitSlot (ι := ι) T.pt
  apply GenLoop.ext
  intro x
  apply Subtype.ext
  change difference (fixed α h 0 (f x)).val (fixed α h 0 (g x)).val = _
  have he := difference_reindex e (fixed α h 0 (f x)).val (fixed α h 0 (g x)).val
  change difference ((fixed α h 0 (f x)).val.submatrix (Loc.splitSlot T.pt) (Loc.splitSlot T.pt))
    ((fixed α h 0 (g x)).val.submatrix (Loc.splitSlot T.pt) (Loc.splitSlot T.pt)) = _ at he
  rw [fixed_start_blocks α h, fixed_start_blocks α h, difference_blocks, hp, hq,
    difference_self (rest_idem (ι := ι) (T := T) α)] at he
  let D := (fromBlocks (difference (P x).val (Q x).val) 0 0
    (reference (CrossedProduct α) ({s : T.S // s ≠ T.pt} × ι)).val).submatrix
      (interleave _ _) (interleave _ _)
  change _ = D.submatrix (pair e.symm) (pair e.symm)
  apply Matrix.ext
  intro i k
  have hv := congrFun (congrFun he (pair e.symm i)) (pair e.symm k)
  simpa [Matrix.submatrix, pair, D, reference] using hv.symm

variable [BottData 𝕜] [NeZero (BottData.c 𝕜)] [NeZero (BottData.d 𝕜)] {j : ℤ}

theorem classAt_fixedPairCube_one (a : ℕ) (f g : C((axis 𝕜 j (a + 1) → I), Z))
    (hb : ∀ x ∈ Cube.boundary (axis 𝕜 j (a + 1)), p (f x) = p (g x))
    (P Q : C((axis 𝕜 j (a + 1) → I), Idempotent (CrossedProduct α) ι))
    (hp : ∀ x, p (f x) = (P x).val) (hq : ∀ x, p (g x) = (Q x).val)
    (hPQ : ∀ x ∈ Cube.boundary (axis 𝕜 j (a + 1)), P x = Q x) :
    classAt a (fixedPairCube α h f g hb 1) = classAt a (pairDifferenceCube P Q hPQ) := by
  rw [← classAt_hom a (fixedPairCube_hom α h f g hb),
    fixedPairCube_start α h f g hb P Q hp hq hPQ, classAt_place]

end Bost.CrossedFamilyTransfer

namespace Bost.CrossedFamilyTransfer

open CrossedProduct TopK Spec Telescope Matrix
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.c 𝕜)] [NeZero (BottData.d 𝕜)]
  {G A ι : Type} [Group G] [NormedRing A] [CompleteSpace A]
  [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A]
  [Fintype ι] [DecidableEq ι] {Z : Type*} [TopologicalSpace Z]
  {L : WordLen G} {w B ε : ℝ} {m K : ℕ} {T : TransferData L w B m K ε}
  (α : IsometricAction 𝕜 G A) {p : Z → Matrix (ι ⊕ ι) (ι ⊕ ι) (CrossedProduct α)}
  (h : CrossedFamilyTransfer α.restrictScalarsReal T (fun x => (p x).map (realRingEquiv α))) {j : ℤ}

theorem classAt_fixedCube_one (a : ℕ) (f : C((axis 𝕜 j (a + 1) → I), Z))
    (z₀ : Z) (hb : ∀ x ∈ Cube.boundary (axis 𝕜 j (a + 1)), p (f x) = p z₀)
    (P : Cubes (CrossedProduct α) ι (axis 𝕜 j (a + 1))) (hp : ∀ x, p (f x) = (P x).val)
    (hbase : p z₀ = (reference (CrossedProduct α) ι).val) :
    classAt a (fixedCube α h f z₀ hb 1) = classAt a P := by
  have hPQ : ∀ x ∈ Cube.boundary (axis 𝕜 j (a + 1)),
      P.val x = (ContinuousMap.const _ (reference (CrossedProduct α) ι)) x :=
    P.property
  calc
    classAt a (fixedCube α h f z₀ hb 1) = classAt a (referenceDifferenceCube P) :=
      classAt_fixedPairCube_one α h a f (ContinuousMap.const _ z₀) hb P.val
        (ContinuousMap.const _ (reference (CrossedProduct α) ι)) hp (fun _ => hbase) hPQ
    _ = classAt a (Cubes.right ι P) := classAt_hom a (referenceDifferenceCube_hom 𝕜 P)
    _ = classAt a P := by
      simpa only [Cubes.place, Cubes.inCoords_refl] using
        classAt_place a (Equiv.refl (ι ⊕ ι)) P

end Bost.CrossedFamilyTransfer
