module

public import Bost.CoefficientAssembly.PairBott
public import Bost.Analytic.ProjectionDifference

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy

namespace Bost.TopK

open Matrix Spec Telescope
variable {R : Type*} [NormedRing R] {ι J : Type} [Fintype ι] [DecidableEq ι]
  {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 R]

def referenceDifferenceCube (P : Cubes R ι J) : Cubes R (ι ⊕ ι) J :=
  pairDifferenceCube P.val ⟨fun _ => reference R ι, continuous_const⟩ P.property

def referenceTurn (t : I) : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) R :=
  fromBlocks 1 0 0 (turn (-(scalarAt 𝕜 R ι t)))

def referenceTurnInv (t : I) : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) R :=
  fromBlocks 1 0 0 (turn (scalarAt 𝕜 R ι t))

theorem referenceTurn_cancel (t : I) :
    referenceTurnInv (R := R) (ι := ι) (𝕜 := 𝕜) t *
      referenceTurn (R := R) (ι := ι) (𝕜 := 𝕜) t = 1 := by
  simp [referenceTurn, referenceTurnInv, fromBlocks_multiply, fromBlocks_one]

def referenceDifferencePath (t : I) (p : Proj R ι) : Proj R (ι ⊕ ι) := by
  let q := pairDifference p (reference R ι)
  let u := referenceTurn (R := R) (ι := ι) (𝕜 := 𝕜) t
  let v := referenceTurnInv (R := R) (ι := ι) (𝕜 := 𝕜) t
  refine ⟨u * q.val * v, ?_⟩
  calc
    (u * q.val * v) * (u * q.val * v) = u * (q.val * (v * u) * q.val) * v := by noncomm_ring
    _ = u * q.val * v := by rw [referenceTurn_cancel, mul_one, q.property]

theorem referenceDifferencePath_val (t : I) (p : Proj R ι) :
    (referenceDifferencePath (𝕜 := 𝕜) t p).val =
      fromBlocks 1 0 0 (turn (-(scalarAt 𝕜 R ι t))) *
        difference p.val (base ι R) * fromBlocks 1 0 0 (turn (scalarAt 𝕜 R ι t)) := rfl

theorem referenceDifferencePath_zero (p : Proj R ι) :
    referenceDifferencePath (𝕜 := 𝕜) 0 p = pairDifference p (reference R ι) := by
  apply Subtype.ext
  simp [referenceDifferencePath, referenceTurn, referenceTurnInv, scalarAt_zero, fromBlocks_one]

theorem referenceDifferencePath_one (p : Proj R ι) :
    referenceDifferencePath (𝕜 := 𝕜) 1 p = blockSum p (reference R ι) := by
  apply Subtype.ext
  change referenceTurn (𝕜 := 𝕜) 1 * difference p.val (base ι R) * referenceTurnInv (𝕜 := 𝕜) 1 =
    (blockSum p (reference R ι)).val
  have hneg : turn (-(1 : Matrix ι ι R)) = fromBlocks 0 1 (-1) 0 := by
    simp [turn, upper, lower, fromBlocks_multiply]
  have hpos : turn (1 : Matrix ι ι R) = fromBlocks 0 (-1) 1 0 := by
    simp [turn, upper, lower, fromBlocks_multiply]
  rw [referenceTurn, referenceTurnInv, scalarAt_one, hneg, hpos,
    Analytic.difference_reference_blocks]
  simp only [fromBlocks_multiply, mul_zero, zero_mul, one_mul, mul_one,
    mul_neg, neg_zero, zero_add, add_zero]
  apply Matrix.ext
  rintro ((i | i) | (i | i)) ((k | k) | (k | k)) <;>
    simp [blockSum, interleave, reference, base] <;> rfl

theorem referenceDifferencePath_ref (t : I) :
    referenceDifferencePath (𝕜 := 𝕜) t (reference R ι) = reference R (ι ⊕ ι) := by
  apply Subtype.ext
  change referenceTurn (𝕜 := 𝕜) t * difference (base ι R) (base ι R) *
    referenceTurnInv (𝕜 := 𝕜) t = base (ι ⊕ ι) R
  rw [difference_self (q := base ι R) (reference R ι).property]
  simp [referenceTurn, referenceTurnInv, base, fromBlocks_multiply]

theorem continuous_referenceDifferencePath {W : Type*} [TopologicalSpace W]
    {t : W → I} {p : W → Proj R ι} (ht : Continuous t) (hp : Continuous p) :
    Continuous fun x => referenceDifferencePath (𝕜 := 𝕜) (t x) (p x) := by
  have hs := (continuous_scalarAt (ι := ι) (A := R) 𝕜).comp ht
  have hu : Continuous fun x => referenceTurn (𝕜 := 𝕜) (R := R) (ι := ι) (t x) :=
    continuous_const.matrix_fromBlocks continuous_const continuous_const (continuous_turn hs.neg)
  have hv : Continuous fun x => referenceTurnInv (𝕜 := 𝕜) (R := R) (ι := ι) (t x) :=
    continuous_const.matrix_fromBlocks continuous_const continuous_const (continuous_turn hs)
  exact ((hu.mul (continuous_difference hp.subtype_val continuous_const)).mul hv).subtype_mk _

theorem referenceDifferenceCube_hom (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 R]
    (P : Cubes R ι J) :
    GenLoop.Homotopic (referenceDifferenceCube P) (Cubes.right ι P) := by
  refine post_hom (fun v => referenceDifferencePath (𝕜 := 𝕜) v.1 (P v.2))
    (continuous_referenceDifferencePath continuous_fst (P.val.continuous.comp continuous_snd))
    (fun x => referenceDifferencePath_zero (𝕜 := 𝕜) (P x))
    (fun x => referenceDifferencePath_one (𝕜 := 𝕜) (P x)) ?_
  intro t x hx
  change referenceDifferencePath (𝕜 := 𝕜) t (P x) = reference R (ι ⊕ ι)
  rw [show P x = reference R ι from P.property x hx]
  exact referenceDifferencePath_ref (𝕜 := 𝕜) t

end Bost.TopK
