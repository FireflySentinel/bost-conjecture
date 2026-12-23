module

public import Bost.Graded.Word

@[expose] public section

noncomputable section

open scoped ENNReal Matrix.Norms.Operator unitInterval

namespace Bost

namespace ClosedGrading

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  (D : ClosedGrading G R)

def grouped {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι D.diagonal →+* Ell1 G (Matrix ι ι R) :=
  (Ell1.matrixEquiv G R ι).toRingHom.comp D.diagonal.val.toRingHom.mapMatrix

@[simp] theorem grouped_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι D.diagonal) (g : G) (i j : ι) :
    D.grouped p g i j = (p i j : Ell1 G R) g := rfl

theorem norm_map_val {ι : Type*} [Fintype ι] (p : Matrix ι ι D.diagonal) :
    ‖p.map D.diagonal.val‖ = ‖p‖ := by
  apply le_antisymm
  · exact Ell1.matrix_norm_le (norm_nonneg _) fun i => Ell1.matrix_row_sum_le p i
  · exact Ell1.matrix_norm_le (norm_nonneg _) fun i => Ell1.matrix_row_sum_le (p.map D.diagonal.val) i

theorem continuous_grouped {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (D.grouped : Matrix ι ι D.diagonal →+* Ell1 G (Matrix ι ι R)) :=
  Ell1.continuous_matrixEquiv.comp (continuous_id.matrix_map continuous_subtype_val)

end ClosedGrading

namespace TransferData

variable {G R ι : Type} [Group G] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [Fintype ι] [DecidableEq ι] {L : WordLen G} {a M ε : ℝ} {N K : ℕ}
  (T : TransferData L a M N K ε) (D : ClosedGrading G R)

def gradedEval (s : I) (p : Matrix ι ι D.diagonal) : Matrix (T.S × ι) (T.S × ι) D.diagonal :=
  D.eval (T.κ s) p

@[simp] theorem gradedEval_apply (s : I) (p : Matrix ι ι D.diagonal)
    (i j : T.S × ι) (g : G) :
    (T.gradedEval D s p i j : Ell1 G R) g =
      (T.κ s).eval (D.grouped p) i.1 j.1 g i.2 j.2 := rfl

private def flattenGraded :
    Matrix T.S T.S (Ell1 G (Matrix ι ι R)) →+* Matrix (T.S × ι) (T.S × ι) (Ell1 G R) :=
  (Matrix.compRingEquiv T.S ι _).toRingHom.comp (Ell1.matrixEquiv G R ι).symm.toRingHom.mapMatrix

omit [NormedAlgebra ℝ R] in
private theorem norm_flatten (Q : Matrix T.S T.S (Ell1 G (Matrix ι ι R))) :
    ‖T.flattenGraded Q‖ ≤ ‖Q‖ := by
  refine Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_
  rw [Fintype.sum_prod_type]
  apply le_trans _ (Ell1.matrix_row_sum_le Q i.1)
  refine Finset.sum_le_sum fun j _ => ?_
  exact (Ell1.matrix_row_sum_le ((Ell1.matrixEquiv G R ι).symm (Q i.1 j)) i.2).trans
    (Ell1.norm_matrixEquiv_symm_le (Q i.1 j))

private theorem gradedEval_map_val (s : I) (p : Matrix ι ι D.diagonal) :
    (T.gradedEval D s p).map D.diagonal.val = T.flattenGraded ((T.κ s).eval (D.grouped p)) := rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private theorem norm_one_matrix_le (h1 : ‖(1 : R)‖ ≤ 1) :
    ‖(1 : Matrix ι ι R)‖ ≤ 1 := by
  refine Ell1.matrix_norm_le zero_le_one fun i => ?_
  rw [Finset.sum_eq_single i]
  · simpa using h1
  · intro j _ hj; simp [hj.symm]
  · simp

theorem gradedEval_bounds (h1 : ‖(1 : R)‖ ≤ 1) (s : I) (p : Matrix ι ι D.diagonal)
    (hp : p * p = p)
    (hm : ∑' g, ‖D.grouped p g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M) :
    ‖T.gradedEval D s p‖ ≤ T.Λ ∧
      ‖T.gradedEval D s p * T.gradedEval D s p - T.gradedEval D s p‖ ≤ (T.Λ ^ K)⁻¹ := by
  have hi : D.grouped p * D.grouped p = D.grouped p := by rw [← map_mul, hp]
  let Q := (T.κ s).eval (D.grouped p)
  constructor
  · rw [← D.norm_map_val, T.gradedEval_map_val]
    exact (T.norm_flatten Q).trans (T.norm_le s _ (norm_one_matrix_le h1) _ hi hm)
  · rw [← D.norm_map_val]
    change ‖D.diagonal.val.toRingHom.mapMatrix (_ * _ - _)‖ ≤ _
    rw [map_sub, map_mul]
    let P := (T.gradedEval D s p).map D.diagonal.val
    change ‖P * P - P‖ ≤ _
    dsimp only [P]
    rw [T.gradedEval_map_val, ← map_mul, ← map_sub]
    exact (T.norm_flatten (Q * Q - Q)).trans (T.almost_idem s _ (norm_one_matrix_le h1) _ hi hm)

theorem continuous_gradedEval {X : Type*} [TopologicalSpace X] {s : X → I}
    {p : X → Matrix ι ι D.diagonal} (hs : Continuous s) (hp : Continuous p)
    (h1 : ‖(1 : R)‖ ≤ 1) {A : G → ℝ≥0∞}
    (hA : ∑' g, A g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hd : ∀ x g, ‖D.grouped (p x) g‖ₑ ≤ A g) :
    Continuous fun x => T.gradedEval D (s x) (p x) := by
  have hgrouped : Continuous fun x => D.grouped (p x) := D.continuous_grouped.comp hp
  have hcoeff (g : G) : Continuous fun x => D.grouped (p x) g :=
    (Ell1.continuous_eval g).comp hgrouped
  have he : Continuous fun x => (T.κ (s x)).eval (D.grouped (p x)) :=
    T.continuous_eval (R := Matrix ι ι R) (norm_one_matrix_le h1) hs hcoeff hA hd
  refine continuous_matrix fun i j => Continuous.subtype_mk ?_ _
  exact ((Ell1.continuous_matrixEquiv_symm.comp (he.matrix_elem i.1 j.1)).matrix_elem i.2 j.2)

open Classical in
theorem gradedEval_start (p : Matrix ι ι D.diagonal) (i j : T.S × ι) :
    T.gradedEval D 0 p i j =
      if i.1 = j.1 then
        if i.1 = T.pt then p i.2 j.2 else
          if T.ref i.1 then (1 : Matrix ι ι D.diagonal) i.2 j.2 else 0
      else 0 := by
  apply Subtype.ext
  apply Ell1.ext
  intro g
  rw [gradedEval_apply, T.eval_start]
  split_ifs <;> try rfl
  rw [show (1 : Ell1 G (Matrix ι ι R)) = D.grouped (1 : Matrix ι ι D.diagonal) from
    (map_one D.grouped).symm]
  rfl

theorem gradedEval_start_idempotent (p : Matrix ι ι D.diagonal) (hp : p * p = p) :
    T.gradedEval D 0 p * T.gradedEval D 0 p = T.gradedEval D 0 p := by
  classical
  let Q := (T.κ 0).eval (D.grouped p)
  let blocks (i : T.S) : Ell1 G (Matrix ι ι R) :=
    if i = T.pt then D.grouped p else if T.ref i then 1 else 0
  have hQ : Q = Matrix.diagonal blocks := by
    ext1 i j
    rw [Matrix.diagonal_apply]
    exact T.eval_start (D.grouped p) i j
  have hi : D.grouped p * D.grouped p = D.grouped p := by rw [← map_mul, hp]
  have hQidem : Q * Q = Q := by
    rw [hQ, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [blocks]
    split_ifs <;> simp [hi]
  let e : Matrix (T.S × ι) (T.S × ι) D.diagonal →+* Matrix (T.S × ι) (T.S × ι) (Ell1 G R) :=
    D.diagonal.val.toRingHom.mapMatrix
  have he : e (T.gradedEval D 0 p) = T.flattenGraded Q := T.gradedEval_map_val D 0 p
  have he' : e (T.gradedEval D 0 p * T.gradedEval D 0 p) = e (T.gradedEval D 0 p) := by
    rw [map_mul, he, ← map_mul, hQidem]
  ext1 i j
  exact Subtype.ext (congrFun (congrFun he' i) j)

theorem gradedEval_prop (p : Matrix ι ι D.diagonal) (i j : T.S × ι) (g : G)
    (hne : (T.gradedEval D 1 p i j : Ell1 G R) g ≠ 0) :
    dist1 (T.z i.1) (g • T.z j.1) ≤ ε := by
  have h : (T.κ 1).eval (D.grouped p) i.1 j.1 g ≠ 0 := by
    intro hz
    apply hne
    rw [gradedEval_apply, hz, Matrix.zero_apply]
  obtain ⟨l, hl, rfl⟩ := WordKer.exists_word_of_eval_ne_zero h
  exact T.prop l _ _ hl

theorem gradedEval_ctrl (s : I) (p : Matrix ι ι D.diagonal)
    {X : Type*} [MulAction G X] {y : ι → X} (hp : Ctrl y (p.map D.diagonal.val)) :
    Ctrl (fun i : T.S × ι => y i.2) ((T.gradedEval D s p).map D.diagonal.val) := by
  intro i j g h
  exact WordKer.ctrl_eval (p := D.grouped p) (fun g i j => hp i j g)
    (T.κ s) i.1 j.1 g i.2 j.2 h

theorem gradedEval_fix_ctrl (s : I) (p : Matrix ι ι D.diagonal)
    {X : Type*} [MulAction G X] {y : ι → X} (hp : Ctrl y (p.map D.diagonal.val))
    (hs : 4 * ‖T.gradedEval D s p - T.gradedEval D s p * T.gradedEval D s p‖ < 1) :
    Ctrl (fun i : T.S × ι => y i.2) ((idemFix (T.gradedEval D s p)).map D.diagonal.val) := by
  change Ctrl _ ((idemFix (T.gradedEval D s p)).map D.diagonal.val.toRingHom)
  rw [← idemFix_map D.diagonal.val.toRingHom continuous_subtype_val hs]
  exact (T.gradedEval_ctrl D s p hp).idemFix

end TransferData

end Bost
