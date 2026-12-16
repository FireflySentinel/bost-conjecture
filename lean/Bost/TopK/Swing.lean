import Bost.TopK.Blocks

/-! # The rotation interchanging two blocks -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {A : Type*} [Ring A]

/-- Conjugation of diag(p,q) by the elementary matrices with entry x. -/
def swung (x p q : Matrix ι ι A) : Matrix (ι ⊕ ι) (ι ⊕ ι) A :=
  turn x * fromBlocks p 0 0 q * turn (-x)

theorem swung_zero (p q : Matrix ι ι A) : swung 0 p q = fromBlocks p 0 0 q := by simp [swung]

theorem swung_one (p q : Matrix ι ι A) : swung 1 p q = fromBlocks q 0 0 p := by
  simp [swung,turn,upper,lower,fromBlocks_multiply]

theorem swung_self {x p : Matrix ι ι A} (e : x*p = p*x) : swung x p p = fromBlocks p 0 0 p := by
  let d := fromBlocks p (0 : Matrix ι ι A) 0 p
  have hu : upper (-x) * d = d * upper (-x) := by simp [upper,d,fromBlocks_multiply,e]
  have hl : lower x * d = d * lower x := by simp [lower,d,fromBlocks_multiply,e]
  have ht : turn x * d = d * turn x := by
    unfold turn
    rw [mul_assoc,hu,← mul_assoc,mul_assoc _ (lower x) d,hl,← mul_assoc,hu]
    simp only [mul_assoc]
  change turn x * d * turn (-x) = d
  rw [ht,mul_assoc,turn_cancel,mul_one]

theorem swung_idem (x : Matrix ι ι A) {p q : Matrix ι ι A} (hp : p*p=p) (hq : q*q=q) :
    swung x p q * swung x p q = swung x p q := by
  let m := fromBlocks p (0 : Matrix ι ι A) 0 q
  have hm : m * m = m := by simp [m,fromBlocks_multiply,hp,hq]
  have ht := turn_cancel (-x)
  rw [neg_neg] at ht
  change turn x * m * turn (-x) * (turn x * m * turn (-x)) = _
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (turn (-x)),ht,mul_one,mul_assoc (turn x) m m,hm]
  rfl

end

variable (𝕜 : Type) [RCLike 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

/-- The scalar matrix of a real parameter. -/
def scalarAt (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A] (ι : Type) [DecidableEq ι] (t : I) :
    Matrix ι ι A := (((t : ℝ) : 𝕜) • (1 : Matrix ι ι A))

theorem scalarAt_zero : scalarAt 𝕜 A ι 0 = 0 := by simp [scalarAt]
theorem scalarAt_one : scalarAt 𝕜 A ι 1 = 1 := by simp [scalarAt]

theorem scalarAt_comm (t : I) (p : Matrix ι ι A) :
    scalarAt 𝕜 A ι t * p = p * scalarAt 𝕜 A ι t := by
  simp [scalarAt]

omit [Fintype ι] in
theorem continuous_scalarAt : Continuous (scalarAt 𝕜 A ι) := by
  have h : Continuous fun t : I => ((t : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp continuous_subtype_val
  refine continuous_matrix fun i j => ?_
  change Continuous fun t : I => ((t : ℝ) : 𝕜) • (1 : Matrix ι ι A) i j
  exact h.smul continuous_const

/-- The path of idempotents from p ⊕ q to q ⊕ p. -/
def swing (t : I) (p q : Proj A ι) : Proj A (ι ⊕ ι) :=
  ⟨(swung (scalarAt 𝕜 A (ι ⊕ ι) t) p.val q.val).submatrix (interleave ι ι) (interleave ι ι),by
    rw [submatrix_mul_equiv,swung_idem _ p.property q.property]⟩

theorem swing_zero (p q : Proj A ι) : swing 𝕜 0 p q = blockSum p q := by
  apply Subtype.ext
  change (swung _ _ _).submatrix _ _ = _
  rw [scalarAt_zero,swung_zero]
  rfl

theorem swing_one (p q : Proj A ι) : swing 𝕜 1 p q = blockSum q p := by
  apply Subtype.ext
  change (swung _ _ _).submatrix _ _ = _
  rw [scalarAt_one,swung_one]
  rfl

theorem swing_self (t : I) (p : Proj A ι) : swing 𝕜 t p p = blockSum p p := by
  apply Subtype.ext
  change (swung _ _ _).submatrix _ _ = _
  rw [swung_self (scalarAt_comm 𝕜 t p.val)]
  rfl

theorem continuous_swing {Z : Type*} [TopologicalSpace Z] {t : Z → I} {p q : Z → Proj A ι}
    (ht : Continuous t) (hp : Continuous p) (hq : Continuous q) :
    Continuous fun z => swing 𝕜 (t z) (p z) (q z) := by
  have hx : Continuous fun z => scalarAt 𝕜 A (ι ⊕ ι) (t z) := (continuous_scalarAt 𝕜).comp ht
  exact ((((continuous_turn hx).mul (hp.subtype_val.matrix_fromBlocks continuous_const
    continuous_const hq.subtype_val)).mul (continuous_turn hx.neg)).matrix_submatrix
      (interleave ι ι) (interleave ι ι)).subtype_mk _

end Bost.TopK
