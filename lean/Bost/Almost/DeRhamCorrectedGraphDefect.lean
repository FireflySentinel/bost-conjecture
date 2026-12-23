module
public import Bost.Almost.DeRhamCorrectedBounds
public import Bost.Almost.DeRhamCorrectionCovariance
public import Bost.Almost.DeRhamRightJGraph
@[expose] public section
noncomputable section
open Set Filter Topology ContinuousLinearMap
namespace Bost.Lafforgue

section Graph

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (D : Submodule ℂ (X × X))

theorem correctedDifferential_val (T : D →L[ℂ] D) (B : X →L[ℂ] X)
    (hT : ∀ x, (T x).val.1=x.val.2+B x.val.1) (hsq : T*T=0) (x : D) :
    (T x).val=(x.val.2+B x.val.1,-B (x.val.2+B x.val.1)) := by
  have h := congrArg (fun v : D →L[ℂ] D => (v x).val.1) hsq
  change (T (T x)).val.1 = 0 at h
  rw [hT,hT x] at h
  exact Prod.ext (hT x) (eq_neg_of_add_eq_zero_left h)

theorem graphOperator_matrix_compact (hD : IsClosed (D : Set (X × X))) (T : D →L[ℂ] D)
    (A B : X →L[ℂ] X) (ε : ℂ)
    (hT : ∀ x, (T x).val=graphMatrix A B ε x.val)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) : IsCompactOperator T := by
  have h : ∀ x ∈ D, graphMatrix A B ε x ∈ D :=
    fun x hx => (hT ⟨x,hx⟩).symm ▸ (T ⟨x,hx⟩).property
  have he : T=graphMatrixRestrict D A B ε h :=
    ContinuousLinearMap.ext (fun x => Subtype.ext (hT x))
  exact he.symm ▸ graphMatrixRestrict_compact D hD A B ε h hA hB

theorem graphOperator_matrix_norm (T : D →L[ℂ] D) (A B : X →L[ℂ] X) (ε : ℂ)
    (hT : ∀ x, (T x).val=graphMatrix A B ε x.val) :
    ‖T‖ ≤ ‖B‖+(1+‖ε‖)*‖A‖ := by
  have h := graphMatrix_norm_le A B ε
  apply opNorm_le_bound _ (by positivity)
  intro x
  change ‖(T x).val‖ ≤ _
  rw [hT]
  exact ((graphMatrix A B ε).le_opNorm x.val).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem correctedDifferential_difference_matrix (T U : D →L[ℂ] D) (B C : X →L[ℂ] X)
    (hT : ∀ x, (T x).val=(x.val.2+B x.val.1,-B (x.val.2+B x.val.1)))
    (hU : ∀ x, (U x).val=(x.val.2+C x.val.1,-C (x.val.2+C x.val.1)))
    (x : D) :
    ((T-U) x).val = graphMatrix (B-C) (C*C-B*B) (-1) x.val := by
  change (T x).val-(U x).val=_
  rw [hT,hU,graphMatrix_apply]
  apply Prod.ext
  · change x.val.2+B x.val.1-(x.val.2+C x.val.1)=B x.val.1-C x.val.1
    abel
  · change -B (x.val.2+B x.val.1)- -C (x.val.2+C x.val.1)=C (C x.val.1)-B (B x.val.1)+(-1:ℂ) • (B x.val.2-C x.val.2)
    rw [map_add,map_add,neg_one_smul]
    abel

theorem correctedDifferential_difference_compact (hD : IsClosed (D : Set (X × X)))
    (T U : D →L[ℂ] D) (B C : X →L[ℂ] X)
    (hT : ∀ x, (T x).val=(x.val.2+B x.val.1,-B (x.val.2+B x.val.1)))
    (hU : ∀ x, (U x).val=(x.val.2+C x.val.1,-C (x.val.2+C x.val.1)))
    (hB : IsCompactOperator (↑(B-C) : X → X)) :
    IsCompactOperator (↑(T-U) : D → D) := by
  exact graphOperator_matrix_compact D hD (T-U) (B-C) (C*C-B*B) (-1)
    (correctedDifferential_difference_matrix D T U B C hT hU) hB (by
      rw [← neg_sub]
      exact (compact_difference_mul hB hB).neg)

theorem correctedContraction_difference_matrix (T U : D →L[ℂ] D) (j k B C P Q : X →L[ℂ] X)
    (hT : ∀ x, (T x).val=(j x.val.1,x.val.1-j (x.val.2+B x.val.1)-P x.val.1-B (j x.val.1)))
    (hU : ∀ x, (U x).val=(k x.val.1,x.val.1-k (x.val.2+C x.val.1)-Q x.val.1-C (k x.val.1)))
    (x : D) :
    ((T-U) x).val = graphMatrix (j-k) ((k*C-j*B)+(Q-P)+(C*k-B*j)) (-1) x.val := by
  change (T x).val-(U x).val=_
  rw [hT,hU,graphMatrix_apply]
  apply Prod.ext
  · rfl
  · change (x.val.1-j (x.val.2+B x.val.1)-P x.val.1-B (j x.val.1))-
      (x.val.1-k (x.val.2+C x.val.1)-Q x.val.1-C (k x.val.1))=
      (k (C x.val.1)-j (B x.val.1))+(Q x.val.1-P x.val.1)+(C (k x.val.1)-B (j x.val.1))+(-1:ℂ) • (j x.val.2-k x.val.2)
    rw [map_add,map_add,neg_one_smul]
    abel

theorem correctedContraction_difference_compact (hD : IsClosed (D : Set (X × X)))
    (T U : D →L[ℂ] D) (j k B C P Q : X →L[ℂ] X)
    (hT : ∀ x, (T x).val=(j x.val.1,x.val.1-j (x.val.2+B x.val.1)-P x.val.1-B (j x.val.1)))
    (hU : ∀ x, (U x).val=(k x.val.1,x.val.1-k (x.val.2+C x.val.1)-Q x.val.1-C (k x.val.1)))
    (hj : IsCompactOperator (↑(j-k) : X → X)) (hB : IsCompactOperator (↑(B-C) : X → X))
    (hP : IsCompactOperator (↑(P-Q) : X → X)) :
    IsCompactOperator (↑(T-U) : D → D) := by
  apply graphOperator_matrix_compact D hD (T-U) (j-k) ((k*C-j*B)+(Q-P)+(C*k-B*j)) (-1)
    (correctedContraction_difference_matrix D T U j k B C P Q hT hU) hj
  have h₁ : IsCompactOperator (↑(k*C-j*B) : X → X) := by
    rw [← neg_sub]
    exact (compact_difference_mul hj hB).neg
  have h₂ : IsCompactOperator (↑(Q-P) : X → X) := by rw [← neg_sub]; exact hP.neg
  have h₃ : IsCompactOperator (↑(C*k-B*j) : X → X) := by
    rw [← neg_sub]
    exact (compact_difference_mul hB hj).neg
  exact (h₁.add h₂).add h₃

end Graph

end Bost.Lafforgue
