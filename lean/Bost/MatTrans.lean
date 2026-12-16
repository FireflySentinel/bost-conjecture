import Bost.KRadial
import Bost.Loc.Simplex
import Bost.WordKer

/-!
# Transfer on compact families of matrices

The control set in `MatTrans` is independent of the deformation parameter.
It is closed under complementary diagonal blocks. All entries are indexed
by the original group, even when the word kernels live on a subgroup.
-/

noncomputable section
open scoped unitInterval Matrix.Norms.Operator
namespace Bost

abbrev Mat (𝕜 : Type) [RCLike 𝕜] (G : Type*) (ι : Type*) := Matrix ι ι (Ell1 G 𝕜)

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A common truncation for all entries of a matrix. -/
def cutMat (D : Finset G) (p : Mat 𝕜 G ι) : Mat 𝕜 G ι := p.map (Ell1.trunc D)

/-- Return to the space of idempotents after truncation. -/
def approxMat (D : Finset G) (p : Mat 𝕜 G ι) : Mat 𝕜 G ι := idemFix (cutMat D p)

structure Ready (D : Finset G) (p : Mat 𝕜 G ι) : Prop where
  small : 4 * ‖cutMat D p - cutMat D p * cutMat D p‖ < 1
  near : 4 * (‖approxMat D p - p‖ * (1 + 2 * ‖p‖ + ‖approxMat D p - p‖)) < 1

open Classical in
/-- Place the input in the distinguished slot and put units in the reference slots. -/
def slotMat {S : Type} [DecidableEq S] (pt : S) (ref : S → Prop) (p : Mat 𝕜 G ι) :
    Mat 𝕜 G (S × ι) :=
  fun x y => if x.1 = y.1 then
    if x.1 = pt then p x.2 y.2 else if ref x.1 then (1 : Mat 𝕜 G ι) x.2 y.2 else 0
    else 0

structure MatTrans (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (N K : ℕ) (ε : ℝ) where
  S : Type
  [fin : Fintype S]
  [dec : DecidableEq S]
  pt : S
  ref : S → Prop
  pt_not_ref : ¬ref pt
  z : S → EFin G
  card_supp : ∀ i, (z i).1.support.ncard ≤ N
  Λ : ℝ
  two_le : 2 ≤ Λ
  good : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Mat 𝕜 G ι → Prop
  lift : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], I → Mat 𝕜 G ι → Mat 𝕜 G (S × ι)
  cont : ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
    ContinuousOn (fun x : I × Mat 𝕜 G ι => lift x.1 x.2) {x | good x.2}
  norm_le : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : I) {p : Mat 𝕜 G ι},
    good p → ‖lift s p‖ ≤ Λ
  almost_idem : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : I) {p : Mat 𝕜 G ι},
    good p → ‖lift s p * lift s p - lift s p‖ ≤ (Λ ^ K)⁻¹
  start : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p : Mat 𝕜 G ι},
    good p → lift 0 p = slotMat pt ref p
  prop : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p : Mat 𝕜 G ι}, good p →
    ∀ i j g, lift 1 p i j g ≠ 0 → dist1 (z i.1) (g • z j.1) ≤ ε
  ctrl : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : I) {p : Mat 𝕜 G ι}
    {l : ι → EFin G}, good p → Ctrl l p → Ctrl (fun i => l i.2) (lift s p)
  good_blocks : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {p : Mat 𝕜 G ι} {q : Mat 𝕜 G κ}, good (Matrix.fromBlocks p 0 0 q) → good p ∧ good q
  blocks : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (s : I) {p : Mat 𝕜 G ι} {q : Mat 𝕜 G κ}, good p → good q →
    lift s (Matrix.fromBlocks p 0 0 q) =
      (Matrix.fromBlocks (lift s p) 0 0 (lift s q)).submatrix
        (Equiv.prodSumDistrib S ι κ) (Equiv.prodSumDistrib S ι κ)

attribute [instance] MatTrans.fin MatTrans.dec

namespace MatTrans
variable {N K : ℕ} {ε : ℝ} (T : MatTrans 𝕜 G N K ε)

theorem continuous_lift {V : Type*} [TopologicalSpace V] {s : V → I} {p : V → Mat 𝕜 G ι}
    (hs : Continuous s) (hp : Continuous p) (h : ∀ v, T.good (p v)) :
    Continuous fun v => T.lift (s v) (p v) :=
  T.cont.comp_continuous (hs.prodMk hp) fun v => h v

end MatTrans

theorem Ready.idem {p : Mat 𝕜 G ι} {D : Finset G} (h : Ready D p) :
    approxMat D p * approxMat D p = approxMat D p := idemFix_mul_self h.small

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_cutMat (D : Finset G) : Continuous (cutMat D : Mat 𝕜 G ι → Mat 𝕜 G ι) :=
  continuous_id.matrix_map (Ell1.continuous_trunc D)

theorem continuous_approxMat {D : Finset G} {V : Type*} [TopologicalSpace V]
    {p : V → Mat 𝕜 G ι} (hp : Continuous p) (h : ∀ z, Ready D (p z)) :
    Continuous fun z => approxMat D (p z) :=
  continuous_idemFix_matrix ((continuous_cutMat D).comp hp) fun z => (h z).small

theorem approxMat_of_support {D : Finset G} {p : Mat 𝕜 G ι}
    (hp : p * p = p) (hs : ∀ i j g, g ∉ D → p i j g = 0) : approxMat D p = p := by
  have he : cutMat D p = p := by
    ext i j g
    by_cases h : g ∈ D
    · exact Ell1.trunc_apply_of_mem h _
    · exact (Ell1.trunc_apply_of_notMem h _).trans (hs i j g h).symm
  rw [approxMat, he, idemFix_of_idem hp]

/-- The matrix version of the transfer principle. -/
def MatrixTransfer (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : Set (Mat 𝕜 G ι)), IsCompact P →
    (∀ p ∈ P, p * p = p) → ∀ D₀ : Finset G,
    ∃ D : Finset G, D₀ ⊆ D ∧ (∀ p ∈ P, Ready D p) ∧ ∃ N : ℕ, ∀ (K : ℕ) (ε : ℝ), 0 < ε →
      ∃ T : MatTrans 𝕜 G N K ε, ∀ p ∈ P, T.good (approxMat D p)

end Bost

namespace Bost
section Blocks

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {D : Finset G}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Taking a diagonal block is contractive in the row sum norm. -/
theorem diag_norm_le {A : Type*} [NormedRing A] (p : Matrix ι ι A) (q : Matrix κ κ A) :
    ‖p‖ ≤ ‖Matrix.fromBlocks p 0 0 q‖ ∧ ‖q‖ ≤ ‖Matrix.fromBlocks p 0 0 q‖ := by
  constructor
  · refine Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_
    simpa [Fintype.sum_sum_type] using
      Ell1.matrix_row_sum_le (Matrix.fromBlocks p 0 0 q) (Sum.inl i)
  · refine Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_
    simpa [Fintype.sum_sum_type] using
      Ell1.matrix_row_sum_le (Matrix.fromBlocks p 0 0 q) (Sum.inr i)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem cutMat_blocks (D : Finset G) (p : Mat 𝕜 G ι) (q : Mat 𝕜 G κ) :
    cutMat D (Matrix.fromBlocks p 0 0 q) = Matrix.fromBlocks (cutMat D p) 0 0 (cutMat D q) := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [cutMat]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem diag_sub {A : Type*} [NormedRing A] (p p' : Matrix ι ι A) (q q' : Matrix κ κ A) :
    Matrix.fromBlocks p 0 0 q - Matrix.fromBlocks p' 0 0 q' =
    Matrix.fromBlocks (p - p') 0 0 (q - q') := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp

variable {p : Mat 𝕜 G ι} {q : Mat 𝕜 G κ}

theorem Ready.small_blocks (h : Ready D (Matrix.fromBlocks p 0 0 q)) :
    4 * ‖cutMat D p - cutMat D p * cutMat D p‖ < 1 ∧
    4 * ‖cutMat D q - cutMat D q * cutMat D q‖ < 1 := by
  have hs := h.small
  simp [cutMat_blocks,Matrix.fromBlocks_multiply,diag_sub] at hs
  have hb := diag_norm_le (cutMat D p - cutMat D p * cutMat D p) (cutMat D q - cutMat D q * cutMat D q)
  exact ⟨by linarith [hb.1],by linarith [hb.2]⟩

theorem approxMat_blocks (h : Ready D (Matrix.fromBlocks p 0 0 q)) :
    approxMat D (Matrix.fromBlocks p 0 0 q) = Matrix.fromBlocks (approxMat D p) 0 0 (approxMat D q) := by
  rw [approxMat,cutMat_blocks]
  exact idemFix_fromBlocks h.small_blocks.1 h.small_blocks.2

theorem Ready.blocks (h : Ready D (Matrix.fromBlocks p 0 0 q)) : Ready D p ∧ Ready D q := by
  have hn := h.near
  rw [approxMat_blocks h,diag_sub] at hn
  have hp := diag_norm_le p q
  have hd := diag_norm_le (approxMat D p - p) (approxMat D q - q)
  refine ⟨⟨h.small_blocks.1, lt_of_le_of_lt ?_ hn⟩,⟨h.small_blocks.2, lt_of_le_of_lt ?_ hn⟩⟩
  · gcongr <;> first | exact hd.1 | exact hp.1
  · gcongr <;> first | exact hd.2 | exact hp.2

end Blocks
end Bost
