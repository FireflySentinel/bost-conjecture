import Challenge.KTheory

/-! # Classes of loops of idempotents of any size -/

/-! ### `Bost/Period/Reindex.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
namespace Bost.Period
open Spec OrHom Telescope GenLoop
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {j k : ℤ} {r s a b : ℕ}

section

variable {N M : Type} {D : Type*} [TopologicalSpace D] {d : D} (e : N ≃ M)

/-- The cube with the same values, in different coordinates. -/
abbrev changeAxes (p : Ω^ N D d) : Ω^ M D d := GenLoop.congr d e p

end

end Bost.Period

end

/-! ### `Bost/TopK/Blocks.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope
variable {ι κ α τ : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype τ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq τ]

section

variable {A : Type*} [Ring A]

/-- The same idempotent in other coordinates. -/
def relabel (e : ι ≃ κ) (p : Proj A ι) : Proj A κ :=
  ⟨p.val.submatrix (pair e.symm) (pair e.symm),by rw [submatrix_mul_equiv,p.property]⟩

theorem relabel_ref (e : ι ≃ κ) : relabel e (reference A ι) = reference A κ := by
  apply Subtype.ext
  apply Matrix.ext
  rintro (i|i) (k|k) <;>
    simp [relabel,reference,base,pair,Matrix.one_apply]

/-- The diagonal sum, with the two halves of the index set interleaved. -/
def blockSum (p : Proj A ι) (q : Proj A κ) : Proj A (ι ⊕ κ) :=
  ⟨(fromBlocks p.val 0 0 q.val).submatrix (interleave ι κ) (interleave ι κ),by
    rw [submatrix_mul_equiv]
    simp [fromBlocks_multiply,p.property,q.property]⟩

theorem blockSum_ref : blockSum (reference A ι) (reference A κ) = reference A (ι ⊕ κ) := by
  apply Subtype.ext
  apply Matrix.ext
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
    simp [blockSum,reference,base,interleave,Matrix.one_apply]

end

variable {A : Type*} [NormedRing A] {Z : Type*} [TopologicalSpace Z]

theorem continuous_relabel (e : ι ≃ κ) : Continuous (relabel (A:=A) e) :=
  (continuous_subtype_val.matrix_submatrix (pair e.symm) (pair e.symm)).subtype_mk _

theorem continuous_blockSum {p : Z → Proj A ι} {q : Z → Proj A κ}
    (hp : Continuous p) (hq : Continuous q) : Continuous fun z => blockSum (p z) (q z) :=
  ((hp.subtype_val.matrix_fromBlocks continuous_const continuous_const hq.subtype_val).matrix_submatrix
    (interleave ι κ) (interleave ι κ)).subtype_mk _

end Bost.TopK

end

/-! ### `Bost/TopK/Cubes.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope GenLoop
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α τ ρ : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
    {N : Type} {A : Type*} [NormedRing A]

/-- Based cubes in the space of idempotents with index set ι ⊕ ι. -/
abbrev Cubes (A : Type*) [NormedRing A] (ι : Type) [Fintype ι] [DecidableEq ι] (N : Type) :=
  Ω^ N (Proj A ι) (reference A ι)

namespace Cubes

def inCoords (e : ι ≃ κ) (p : Cubes A ι N) : Cubes A κ N :=
  post (relabel e) (continuous_relabel e) (relabel_ref e) p

def right (κ : Type) [Fintype κ] [DecidableEq κ] (p : Cubes A ι N) : Cubes A (ι ⊕ κ) N :=
  post (fun x => blockSum x (reference A κ)) (continuous_blockSum continuous_id continuous_const)
    blockSum_ref p

/-- Adjoin a reference block and choose coordinates on the sum. -/
def place (e : ι ⊕ α ≃ κ) (p : Cubes A ι N) : Cubes A κ N := inCoords e (right α p)

variable [NormedAlgebra 𝕜 A]

def susp (p : Cubes A ι N) : Cubes A (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  Strict.smash (𝕜:=𝕜) bott (continuous_bott continuous_snd continuous_fst) bott_ref bott_outer p

end Cubes

end Bost.TopK

end

/-! ### `Bost/TopK/Sized.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope GenLoop Cubes
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    {j : ℤ} {a : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NeZero (BottData.d 𝕜)]

def smallClass (a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) : K 𝕜 A j :=
  classOf (place (fit h) p)

/-- Evaluation after k multiplications by the Bott class. -/
def delayedClass : ∀ (k a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
    Cubes A ι (axis 𝕜 j (a+1)) →
    Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a) → K 𝕜 A j
  | 0, a, _, _, _, p, h => smallClass a p (by simpa using h)
  | k+1, a, _, _, _, p, h => delayedClass k (a+1) (susp p) (bound_step h)

variable [NeZero (BottData.c 𝕜)]

/-- The class of a loop of idempotents indexed by any finite type. -/
def classAt (a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1))) : K 𝕜 A j :=
  delayedClass (Fintype.card ι) a p
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a)))

end Bost.TopK

end

/-! ### `Bost/TopK/Periodicity.lean` -/

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope GenLoop Cubes
open Period (changeAxes)
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    {j k l : ℤ} {r s r' s' a b : ℕ}

/-- The number of coordinates of a cube in degree j at stage a. -/
def axisSize (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) : ℕ → ℕ
  | 0 => (j + (bdim 𝕜 : ℤ) * |j|).toNat
  | a+1 => axisSize 𝕜 j a + bdim 𝕜

/-- The coordinates of one Bott factor, in order. -/
def bottEnum (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] : B 𝕜 ≃ Fin (bdim 𝕜) :=
  (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv

/-- The coordinates in degree j at stage a, in order. -/
def axisEnum (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    ∀ a : ℕ, axis 𝕜 j a ≃ Fin (axisSize 𝕜 j a)
  | 0 => Equiv.refl _
  | a+1 => (Equiv.sumCongr (axisEnum 𝕜 j a) (bottEnum 𝕜)).trans finSumFinEquiv

/-- The bijection of coordinates which preserves their order. -/
def ordered (h : axisSize 𝕜 j a = axisSize 𝕜 k b) : axis 𝕜 j a ≃ axis 𝕜 k b :=
  (axisEnum 𝕜 j a).trans ((finCongr h).trans (axisEnum 𝕜 k b).symm)

end Bost.TopK

end
