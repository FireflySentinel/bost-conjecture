module

public import Bost.CoefficientAssembly.ReferenceDifference
public import Bost.Analytic.RelativeRepresentatives

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open ContinuousMap Matrix Bost.TopK Bost.Spec Bost.Telescope

namespace Bost.Lafforgue

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {A D : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NormedRing D] [NormedAlgebra 𝕜 D]
  {j : ℤ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : Type*} [TopologicalSpace X]

def blockIdempotent (p : Idempotent A ι) (q : Idempotent A κ) : Idempotent A (ι ⊕ κ) :=
  ⟨fromBlocks p.val 0 0 q.val, by simp [fromBlocks_multiply, p.property, q.property]⟩

def blockFamily (p : C(X, Idempotent A ι)) (q : C(X, Idempotent A κ)) :
    C(X, Idempotent A (ι ⊕ κ)) :=
  ⟨fun x => blockIdempotent (p x) (q x),
    (p.continuous.subtype_val.matrix_fromBlocks continuous_const continuous_const
      q.continuous.subtype_val).subtype_mk _⟩

def reindexIdempotent (e : ι ≃ κ) (p : Idempotent A ι) : Idempotent A κ :=
  ⟨p.val.submatrix e.symm e.symm, by rw [submatrix_mul_equiv, p.property]⟩

def reindexFamily (e : ι ≃ κ) (p : C(X, Idempotent A ι)) : C(X, Idempotent A κ) :=
  ⟨fun x => reindexIdempotent e (p x),
    (p.continuous.subtype_val.matrix_submatrix e.symm e.symm).subtype_mk _⟩

def mapIdempotent (f : A →A[𝕜] D) (p : Idempotent A ι) : Idempotent D ι :=
  ⟨onMatrix f p.val, by rw [← map_mul, p.property]⟩

def mapFamily (f : A →A[𝕜] D) (p : C(X, Idempotent A ι)) : C(X, Idempotent D ι) :=
  ⟨fun x => mapIdempotent f (p x),
    (continuous_matrix fun i k =>
      f.continuous.comp (p.continuous.subtype_val.matrix_elem i k)).subtype_mk _⟩

theorem classAt_pairDifferenceCube_homotopy (a : ℕ)
    {p q p' q' : C(axis 𝕜 j (a+1) → I, Idempotent A ι)}
    (h : ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)), p x = q x)
    (h' : ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)), p' x = q' x)
    (u v : C(I × (axis 𝕜 j (a+1) → I), Idempotent A ι))
    (hu₀ : ∀ x, u (0, x) = p x) (hv₀ : ∀ x, v (0, x) = q x)
    (hu₁ : ∀ x, u (1, x) = p' x) (hv₁ : ∀ x, v (1, x) = q' x)
    (hb : ∀ t, ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)), u (t, x) = v (t, x)) :
    classAt a (pairDifferenceCube p q h) = classAt a (pairDifferenceCube p' q' h') :=
  classAt_hom a (post_hom (fun z => pairDifference (u z) (v z))
    ((continuous_difference u.continuous.subtype_val v.continuous.subtype_val).subtype_mk _)
    (fun x => congrArg₂ pairDifference (hu₀ x) (hv₀ x))
    (fun x => congrArg₂ pairDifference (hu₁ x) (hv₁ x))
    (fun t x hx => by
      rw [hb t x hx]
      exact Subtype.ext (difference_self (v (t, x)).property)))

theorem classAt_pairDifferenceCube_block (a : ℕ)
    {p q : C(axis 𝕜 j (a+1) → I, Idempotent A ι)} (w : C(axis 𝕜 j (a+1) → I, Idempotent A κ))
    (h : ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)), p x = q x)
    (h' : ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)), blockFamily p w x = blockFamily q w x) :
    classAt a (pairDifferenceCube (blockFamily p w) (blockFamily q w) h') =
      classAt a (pairDifferenceCube p q h) := by
  have he : pairDifferenceCube (blockFamily p w) (blockFamily q w) h' =
      Cubes.right κ (pairDifferenceCube p q h) :=
    GenLoop.ext _ _ fun x => Subtype.ext <| by
      change difference (fromBlocks (p x).val 0 0 (w x).val)
          (fromBlocks (q x).val 0 0 (w x).val) =
        (fromBlocks (difference (p x).val (q x).val) 0 0 (base κ A)).submatrix
          (interleave ι κ) (interleave ι κ)
      rw [difference_blocks, difference_self (w x).property]
  rw [he]
  exact (classAt_expand a (Cubes.Expands.right_block _)).symm

theorem classAt_pairDifferenceCube_reindex (a : ℕ) (e : ι ≃ κ)
    {p q : C(axis 𝕜 j (a+1) → I, Idempotent A ι)}
    (h : ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)), p x = q x)
    (h' : ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)), reindexFamily e p x = reindexFamily e q x) :
    classAt a (pairDifferenceCube (reindexFamily e p) (reindexFamily e q) h') =
      classAt a (pairDifferenceCube p q h) := by
  let P := pairDifferenceCube p q h
  have he : pairDifferenceCube (reindexFamily e p) (reindexFamily e q) h' = Cubes.inCoords e P :=
    GenLoop.ext _ _ fun x => Subtype.ext (difference_reindex e.symm (p x).val (q x).val)
  have hx : Cubes.Expands P (Cubes.inCoords e P) :=
    ⟨(Equiv.sumEmpty ι Empty).trans e,
      (Cubes.inCoords_trans (Equiv.sumEmpty ι Empty) e (Cubes.right Empty P)).symm.trans
        (congrArg (Cubes.inCoords e) (Cubes.place_empty P))⟩
  rw [he]
  exact (classAt_expand a hx).symm

theorem classAt_pairDifferenceCube_reference (a : ℕ) (P : Cubes A ι (axis 𝕜 j (a+1)))
    (h : ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)),
      P.val x = ContinuousMap.const (axis 𝕜 j (a+1) → I) (reference A ι) x) :
    classAt a (pairDifferenceCube P.val (ContinuousMap.const _ (reference A ι)) h) =
      classAt a P :=
  (classAt_hom a (referenceDifferenceCube_hom 𝕜 P)).trans
    (classAt_expand a (Cubes.Expands.right_block P)).symm

theorem classAt_pairDifferenceCube_self (a : ℕ) (p : C(axis 𝕜 j (a+1) → I, Idempotent A ι))
    (h : ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)), p x = p x) :
    classAt a (pairDifferenceCube p p h) = 0 := by
  rw [show pairDifferenceCube p p h = GenLoop.const from
    GenLoop.ext _ _ fun x => Subtype.ext (difference_self (p x).property)]
  exact Analytic.classAt_const a

theorem map_classAt_pairDifferenceCube (f : A →A[𝕜] D) (a : ℕ)
    {p q : C(axis 𝕜 j (a+1) → I, Idempotent A ι)}
    (h : ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)), p x = q x)
    (h' : ∀ x ∈ Cube.boundary (axis 𝕜 j (a+1)), mapFamily f p x = mapFamily f q x) :
    map f j (classAt a (pairDifferenceCube p q h)) =
      classAt a (pairDifferenceCube (mapFamily f p) (mapFamily f q) h') := by
  rw [map_classAt]
  exact congrArg (classAt a)
    (GenLoop.ext _ _ fun x => Subtype.ext (onDifference f (p x).val (q x).val))

end Bost.Lafforgue
