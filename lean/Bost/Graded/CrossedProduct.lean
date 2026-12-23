module

public import Bost.Graded.Transfer
public import Bost.CrossedProduct.Diagonal

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Operator ENNReal unitInterval

namespace Bost.IsometricAction

def restrictScalarsReal {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    (α : IsometricAction 𝕜 G A) : IsometricAction ℝ G A where
  toMonoidHom := α.toMonoidHom
  norm_toMonoidHom := α.norm_toMonoidHom
  smul_toMonoidHom g r x := by
    have h (y : A) : (r • (1 : 𝕜)) • y = r • y := by rw [smul_assoc, one_smul]
    change α g (r • x) = r • α g x
    rw [← h x, α.map_smul, h]

end Bost.IsometricAction

namespace Bost.CrossedProduct

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (α : IsometricAction ℝ G A)

def closedGrading : ClosedGrading G (CrossedProduct α) where
  piece := grade
  isClosed_piece := isClosed_grade
  one_mem := one_mem_grade
  mul_mem := mul_mem_grade

def diagonalEquiv : CrossedProduct α ≃ₐ[ℝ] (closedGrading α).diagonal :=
  AlgEquiv.ofBijective
    (diagonal.codRestrict _ fun x => mem_range_diagonal_iff.mp ⟨x, rfl⟩)
    ⟨fun _ _ h => diagonal_injective (congrArg Subtype.val h), fun x => by
      obtain ⟨y, hy⟩ := mem_range_diagonal_iff.mpr x.property
      exact ⟨y, Subtype.ext hy⟩⟩

@[simp] theorem diagonalEquiv_val (x : CrossedProduct α) :
    (diagonalEquiv α x : Ell1 G (CrossedProduct α)) = diagonal x := rfl

@[simp] theorem norm_diagonalEquiv (x : CrossedProduct α) :
    ‖diagonalEquiv α x‖ = ‖x‖ := norm_diagonal x

theorem isometry_diagonalEquiv : Isometry (diagonalEquiv α) :=
  AddMonoidHomClass.isometry_of_norm (diagonalEquiv α) (norm_diagonalEquiv α)

@[simp] theorem norm_diagonalEquiv_symm (x : (closedGrading α).diagonal) :
    ‖(diagonalEquiv α).symm x‖ = ‖x‖ := by
  rw [← norm_diagonalEquiv α ((diagonalEquiv α).symm x), AlgEquiv.apply_symm_apply]

theorem isometry_diagonalEquiv_symm : Isometry (diagonalEquiv α).symm :=
  AddMonoidHomClass.isometry_of_norm (diagonalEquiv α).symm (norm_diagonalEquiv_symm α)

@[simp] theorem diagonalEquiv_symm_apply_coeff (x : (closedGrading α).diagonal) (g : G) :
    (diagonalEquiv α).symm x g = (x : Ell1 G (CrossedProduct α)) g g := by
  have h := congrArg (fun y : (closedGrading α).diagonal =>
    (y : Ell1 G (CrossedProduct α)) g g) ((diagonalEquiv α).apply_symm_apply x)
  simpa only [diagonalEquiv_val, diagonal_apply, single_apply_self] using h

private theorem norm_map_matrix {ι R S : Type*} [Fintype ι] [NormedRing R] [NormedRing S]
    (f : R → S) (hf : ∀ x, ‖f x‖ = ‖x‖) (p : Matrix ι ι R) : ‖p.map f‖ = ‖p‖ := by
  refine le_antisymm (Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_)
    (Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_)
  · simpa only [Matrix.map_apply, hf] using Ell1.matrix_row_sum_le p i
  · simpa only [Matrix.map_apply, hf] using Ell1.matrix_row_sum_le (p.map f) i

variable {α}

theorem grouped_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (CrossedProduct α)) (g : G) :
    (closedGrading α).grouped (p.map (diagonalEquiv α)) g =
      (p.map fun x => single g (x g)) := rfl

theorem norm_grouped_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (CrossedProduct α)) (g : G) :
    ‖(closedGrading α).grouped (p.map (diagonalEquiv α)) g‖ = ‖p.map (fun x => x g)‖ := by
  rw [grouped_diagonal_apply]
  exact norm_map_matrix (single (α := α) g) (norm_single g) (p.map (fun x => x g))

end Bost.CrossedProduct

namespace Bost.TransferData

open CrossedProduct

variable {G A ι : Type} [Group G] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Fintype ι] [DecidableEq ι] (α : IsometricAction ℝ G A) {L : WordLen G} {a M ε : ℝ}
  {N K : ℕ} (T : TransferData L a M N K ε)

def crossedEval (s : I) (p : Matrix ι ι (CrossedProduct α)) :
    Matrix (T.S × ι) (T.S × ι) (CrossedProduct α) :=
  (T.gradedEval (closedGrading α) s (p.map (diagonalEquiv α))).map (diagonalEquiv α).symm

@[simp] theorem crossedEval_apply (s : I) (p : Matrix ι ι (CrossedProduct α))
    (i j : T.S × ι) (g : G) :
    T.crossedEval α s p i j g =
      (T.κ s).eval (fun h => p.map fun x => single (α := α) h (x h)) i.1 j.1 g i.2 j.2 g := by
  have he : ((closedGrading α).grouped (p.map (diagonalEquiv α)) :
      G → Matrix ι ι (CrossedProduct α)) = fun h => p.map fun x => single h (x h) :=
    funext (grouped_diagonal_apply p)
  simp only [crossedEval, Matrix.map_apply, diagonalEquiv_symm_apply_coeff, gradedEval_apply, he]

theorem crossedEval_bounds (h1 : ‖(1 : A)‖ ≤ 1) (s : I) (p : Matrix ι ι (CrossedProduct α))
    (hp : p * p = p)
    (hm : ∑' g, ‖p.map (fun x => x g)‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M) :
    ‖T.crossedEval α s p‖ ≤ T.Λ ∧
      ‖T.crossedEval α s p * T.crossedEval α s p - T.crossedEval α s p‖ ≤ (T.Λ ^ K)⁻¹ := by
  let e := diagonalEquiv α
  let D := closedGrading α
  have hi : e.toRingEquiv.toRingHom.mapMatrix p * e.toRingEquiv.toRingHom.mapMatrix p =
      e.toRingEquiv.toRingHom.mapMatrix p := by rw [← map_mul, hp]
  have hm' : ∑' g, ‖D.grouped (p.map e) g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M := by
    simpa only [D, e, ← ofReal_norm, norm_grouped_diagonal] using hm
  have hb : ‖(1 : CrossedProduct α)‖ ≤ 1 := by
    simpa only [one_def, norm_single] using h1
  obtain ⟨h, h'⟩ := T.gradedEval_bounds D hb s (p.map e) hi hm'
  let Q := T.gradedEval D s (p.map e)
  have hnorm := norm_diagonalEquiv_symm α
  refine ⟨?_, ?_⟩
  · exact (norm_map_matrix e.symm hnorm Q).trans_le h
  · change ‖e.symm.toRingEquiv.toRingHom.mapMatrix Q * e.symm.toRingEquiv.toRingHom.mapMatrix Q -
      e.symm.toRingEquiv.toRingHom.mapMatrix Q‖ ≤ _
    rw [← map_mul, ← map_sub]
    exact (norm_map_matrix e.symm hnorm (Q * Q - Q)).trans_le h'

theorem continuous_crossedEval {Z : Type*} [TopologicalSpace Z] {s : Z → I}
    {p : Z → Matrix ι ι (CrossedProduct α)} (hs : Continuous s) (hp : Continuous p)
    (h1 : ‖(1 : A)‖ ≤ 1) {b : G → ℝ≥0∞}
    (hA : ∑' g, b g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hd : ∀ x g, ‖(p x).map (fun y => y g)‖ₑ ≤ b g) :
    Continuous fun x => T.crossedEval α (s x) (p x) := by
  have he := isometry_diagonalEquiv α
  have hh := isometry_diagonalEquiv_symm α
  have hb : ‖(1 : CrossedProduct α)‖ ≤ 1 := by
    simpa only [one_def, norm_single] using h1
  have hc := T.continuous_gradedEval (closedGrading α) hs (hp.matrix_map he.continuous) hb hA
    (fun x g => by simpa only [← ofReal_norm, norm_grouped_diagonal] using hd x g)
  exact hc.matrix_map hh.continuous

open Classical in
theorem crossedEval_start (p : Matrix ι ι (CrossedProduct α)) (i j : T.S × ι) :
    T.crossedEval α 0 p i j =
      if i.1 = j.1 then
        if i.1 = T.pt then p i.2 j.2 else
          if T.ref i.1 then (1 : Matrix ι ι (CrossedProduct α)) i.2 j.2 else 0
      else 0 := by
  rw [crossedEval, Matrix.map_apply, gradedEval_start]
  split_ifs
  · exact (diagonalEquiv α).symm_apply_apply _
  · by_cases h : i.2 = j.2 <;> simp [Matrix.one_apply, h]
  · exact map_zero _
  · exact map_zero _

theorem crossedEval_prop (p : Matrix ι ι (CrossedProduct α)) (i j : T.S × ι) (g : G)
    (hne : T.crossedEval α 1 p i j g ≠ 0) :
    dist1 (T.z i.1) (g • T.z j.1) ≤ ε := by
  refine T.gradedEval_prop (closedGrading α) (p.map (diagonalEquiv α)) i j g fun hz => hne ?_
  simp only [crossedEval, Matrix.map_apply, diagonalEquiv_symm_apply_coeff, hz, CrossedProduct.zero_apply]

theorem crossedEval_ctrl (s : I) (p : Matrix ι ι (CrossedProduct α)) {X : Type*} [MulAction G X]
    {y : ι → X} (hp : ∀ i j g, p i j g ≠ 0 → y i = g • y j) (i j : T.S × ι) (g : G)
    (hne : T.crossedEval α s p i j g ≠ 0) : y i.2 = g • y j.2 := by
  refine T.gradedEval_ctrl (closedGrading α) s (p.map (diagonalEquiv α)) (y := y) ?_ i j g ?_
  · intro u v h hn
    exact hp u v h fun hz => hn (by
      change (diagonalEquiv α (p u v) : Ell1 G (CrossedProduct α)) h = 0
      simp only [diagonalEquiv_val, diagonal_apply, hz, single_zero])
  · change (T.gradedEval (closedGrading α) s (p.map (diagonalEquiv α)) i j :
      Ell1 G (CrossedProduct α)) g ≠ 0
    intro hz
    apply hne
    have he := congrArg (fun x : CrossedProduct α => x g) hz
    simpa only [crossedEval, Matrix.map_apply, diagonalEquiv_symm_apply_coeff, CrossedProduct.zero_apply] using he

end Bost.TransferData
