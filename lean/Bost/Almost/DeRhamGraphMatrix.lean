module

public import Bost.Almost.DeRhamBanachHomotopy
public import Bost.Lafforgue.Poincare.EquivariantGraphCompact

@[expose] public section

noncomputable section
open Bost.Analytic ContinuousLinearMap

namespace Bost.Lafforgue

section Matrix

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def graphMatrix (A B : X →L[ℂ] X) (ε : ℂ) : (X × X) →L[ℂ] (X × X) :=
  (A.comp (ContinuousLinearMap.fst ℂ X X)).prod
    (B.comp (ContinuousLinearMap.fst ℂ X X)+(ε • A).comp (ContinuousLinearMap.snd ℂ X X))

@[simp] theorem graphMatrix_apply (A B : X →L[ℂ] X) (ε : ℂ) (x : X × X) :
    graphMatrix A B ε x = (A x.1,B x.1+ε • A x.2) := rfl

theorem graphMatrix_mul (A B C D : X →L[ℂ] X) (ε η : ℂ) :
    graphMatrix A B ε * graphMatrix C D η = graphMatrix (A*C) (B*C+ε • (A*D)) (ε*η) := by
  apply ContinuousLinearMap.ext
  intro x
  change graphMatrix A B ε (graphMatrix C D η x) = _
  rw [graphMatrix_apply,graphMatrix_apply,graphMatrix_apply]
  apply Prod.ext
  · rfl
  · change B (C x.1)+ε • A (D x.1+η • C x.2) = B (C x.1)+ε • A (D x.1)+(ε*η) • A (C x.2)
    rw [map_add,map_smul,smul_add,smul_smul,add_assoc]

theorem graphMatrix_sub (A B C D : X →L[ℂ] X) (ε : ℂ) :
    graphMatrix A B ε-graphMatrix C D ε = graphMatrix (A-C) (B-D) ε := by
  apply ContinuousLinearMap.ext
  intro x
  apply Prod.ext
  · rfl
  · change (B x.1+ε • A x.2)-(D x.1+ε • C x.2) = (B x.1-D x.1)+ε • (A x.2-C x.2)
    rw [smul_sub]; abel

theorem graphMatrix_norm_le (A B : X →L[ℂ] X) (ε : ℂ) :
    ‖graphMatrix A B ε‖ ≤ ‖B‖+(1+‖ε‖)*‖A‖ := by
  have hC : 0 ≤ ‖B‖+(1+‖ε‖)*‖A‖ := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  rw [graphMatrix_apply,Prod.norm_def,max_le_iff]
  constructor
  · refine (A.le_opNorm x.1).trans (mul_le_mul ?_ (_root_.norm_fst_le x) (norm_nonneg _) hC)
    nlinarith [norm_nonneg A,norm_nonneg B,norm_nonneg ε,mul_nonneg (norm_nonneg ε) (norm_nonneg A)]
  · apply (norm_add_le _ _).trans
    rw [norm_smul]
    have h₁ := mul_le_mul_of_nonneg_left (_root_.norm_fst_le x) (norm_nonneg B)
    have h₂ := mul_le_mul_of_nonneg_left (_root_.norm_snd_le x) (norm_nonneg A)
    calc
      _ ≤ ‖B‖*‖x.1‖+‖ε‖*(‖A‖*‖x.2‖) := add_le_add (B.le_opNorm _) (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
      _ ≤ ‖B‖*‖x‖+‖ε‖*(‖A‖*‖x‖) := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg x)]

theorem graphMatrix_compact (A B : X →L[ℂ] X) (ε : ℂ) (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    IsCompactOperator (graphMatrix A B ε) := by
  let M := A.prodMap (ε • A)
  let N := (ContinuousLinearMap.inr ℂ X X).comp (B.comp (ContinuousLinearMap.fst ℂ X X))
  have hM : IsCompactOperator M := by
    apply Chart.compact_prodMap_aux A (ε • A) hA
    exact hA.smul ε
  have hN : IsCompactOperator N := (hB.comp_clm (ContinuousLinearMap.fst ℂ X X)).clm_comp (ContinuousLinearMap.inr ℂ X X)
  have he : graphMatrix A B ε = M+N := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · change A x.1 = A x.1+0
      rw [add_zero]
    · change B x.1+ε • A x.2 = ε • A x.2+B x.1
      exact add_comm _ _
  rw [he]
  exact hM.add hN

variable (D : Submodule ℂ (X × X))

def graphMatrixRestrict (A B : X →L[ℂ] X) (ε : ℂ) (h : ∀ x ∈ D, graphMatrix A B ε x ∈ D) : D →L[ℂ] D :=
  ((graphMatrix A B ε).comp D.subtypeL).codRestrict D (fun x => h x.val x.property)

@[simp] theorem graphMatrixRestrict_apply (A B : X →L[ℂ] X) (ε : ℂ) (h : ∀ x ∈ D, graphMatrix A B ε x ∈ D) (x : D) :
    (graphMatrixRestrict D A B ε h x).val = (A x.val.1,B x.val.1+ε • A x.val.2) := rfl

theorem graphMatrixRestrict_compact (hD : IsClosed (D : Set (X × X)))
    (A B : X →L[ℂ] X) (ε : ℂ) (h : ∀ x ∈ D, graphMatrix A B ε x ∈ D)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    IsCompactOperator (graphMatrixRestrict D A B ε h) :=
  ((graphMatrix_compact A B ε hA hB).comp_clm D.subtypeL).codRestrict (fun x => h x.val x.property) hD

end Matrix

end Bost.Lafforgue
