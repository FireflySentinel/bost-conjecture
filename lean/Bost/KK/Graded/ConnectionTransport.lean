module

public import Bost.KK.Graded.ConnectionAnnihilator

@[expose] public noncomputable section

namespace Bost.KK.Graded

variable {D R L I : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
  [Ring R] [Algebra ℝ R] [StarRing R] [CStarAlgebra L]
  [NormedAlgebra ℝ L] [IsScalarTower ℝ ℂ L]

omit [IsScalarTower ℝ ℂ L] in
theorem mapped_connection_annihilator (f : R →⋆ₐ[ℝ] L) (φ : D →⋆ₐ[ℝ] R) (Γ : D →⋆ₐ[ℝ] D) (Q : I → R) (S : D)
    (hSq : ∀ i U, f ((Q i*Q i-1)*φ (U*S))=0)
    (hDiff : ∀ i j U, f ((Q i-Q j)*φ (U*S))=0)
    (hComm : ∀ i odd V U, Γ V=gradedSign odd V →
      f (gradedConnectionCommutator odd (Q i) (φ V)*φ (U*S))=0) :
    f (φ S) ∈ connectionAnnihilator (f.comp φ) Γ (fun i => f (Q i)) := by
  rw [mem_connectionAnnihilator]
  refine ⟨?_,?_,?_⟩
  · intro i U
    simpa only [map_mul,map_sub,map_one,StarAlgHom.comp_apply] using hSq i U
  · intro i j U
    simpa only [map_mul,map_sub,StarAlgHom.comp_apply] using hDiff i j U
  · intro i o V U hV
    have h := hComm i o V U hV
    cases o <;> simpa only [gradedConnectionCommutator,gradedSign,Bool.false_eq_true,ite_false,ite_true,map_mul,map_sub,map_neg,StarAlgHom.comp_apply] using h

omit [IsScalarTower ℝ ℂ L] in
theorem connectionAnn_defects (φ : D →⋆ₐ[ℝ] L) (Γ : D →⋆ₐ[ℝ] D) (Q : I → L) (x : L)
    (hx : x ∈ connectionAnnihilator φ Γ Q) :
    (∀ i, (Q i*Q i-1)*x=0) ∧ (∀ i j, (Q i-Q j)*x=0) ∧
      (∀ i o V, Γ V=gradedSign o V → gradedConnectionCommutator o (Q i) (φ V)*x=0) := by
  have h := (mem_connectionAnnihilator φ Γ Q x).mp hx
  refine ⟨fun i => ?_,fun i j => ?_,fun i o V hV => ?_⟩
  · simpa only [map_one,one_mul] using h.1 i 1
  · simpa only [map_one,one_mul] using h.2.1 i j 1
  · simpa only [map_one,one_mul] using h.2.2 i o V 1 hV

end Bost.KK.Graded
