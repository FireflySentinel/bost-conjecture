module

public import Bost.Finite.Classes
public import Bost.CoefficientAssembly.ReferenceDifference

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Finite

namespace Bost.Graph.Degrees

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [NormedAlgebra ℂ R] in
theorem difference_zero (p : Matrix κ κ R) : difference p 0 = fromBlocks 1 0 0 p := by
  have hneg : turn (-(1 : Matrix κ κ R)) = fromBlocks 0 1 (-1) 0 := by
    simp [turn, upper, lower, fromBlocks_multiply]
  have hpos : turn (1 : Matrix κ κ R) = fromBlocks 0 (-1) 1 0 := by
    simp [turn, upper, lower, fromBlocks_multiply]
  rw [difference, sub_zero, hpos, hneg]
  simp [fromBlocks_multiply]

theorem map_projClass {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] (f : R →A[ℂ] D)
    (P : Proj R ι) : TopK.map f 0 (projClass ℂ P) = projClass ℂ (onProj f P) := by
  have h := map_classAt (𝕜 := ℂ) (j := 0) f 0 (Cubes.susp (constCube ℂ P))
  exact h.trans (congrArg (classAt (𝕜 := ℂ) (j := 0) 0) (onCubes_susp f (constCube ℂ P)))

theorem projClass_fromBlocks_one (p : Matrix κ κ R) (hp : p * p = p)
    (h : fromBlocks p 0 0 1 * fromBlocks p 0 0 1 = fromBlocks p 0 0 (1 : Matrix κ κ R)) :
    projClass ℂ ⟨fromBlocks p 0 0 1, h⟩ = idemClass ℂ p hp := by
  let γ : C(I, Proj R κ) :=
    ⟨fun t => rotateAgainst (𝕜 := ℂ) t ⟨p, hp⟩ ⟨0, mul_zero 0⟩,
      continuous_rotateAgainst continuous_id continuous_const continuous_const⟩
  have h0 : γ 0 = ⟨fromBlocks p 0 0 1, h⟩ := by
    apply Subtype.ext
    change (rotateAgainst (𝕜 := ℂ) 0 ⟨p, hp⟩ ⟨0, mul_zero 0⟩).val = _
    rw [rotateAgainst_zero, sub_zero]
  have h1 : (γ 1).val = fromBlocks 1 0 0 p := by
    change (rotateAgainst (𝕜 := ℂ) 1 ⟨p, hp⟩ ⟨0, mul_zero 0⟩).val = _
    rw [rotateAgainst_one]
    exact difference_zero p
  have hγ := projClass_path (𝕜 := ℂ) γ
  rw [h0] at hγ
  rw [hγ]
  exact congrArg (projClass ℂ) (Subtype.ext h1)

variable {H : AddSubgroup (K ℂ R 0)}

theorem idemClass_mem
    (hH : ∀ (m : ℕ) (P : Matrix (Fin m) (Fin m) R) (hP : P * P = P),
      Statement.idempotentClass ℂ P hP ∈ H)
    (M : Matrix κ κ R) (hM : M * M = M) : idemClass ℂ M hM ∈ H := by
  let e := Fintype.equivFin κ
  have hq : reindex e e M * reindex e e M = reindex e e M := by
    simp only [reindex_apply, submatrix_mul_equiv, hM]
  rw [← idemClass_reindex e M hM hq]
  exact hH _ _ hq

theorem projClass_fromBlocks_sub
    (X Y : Matrix κ κ R) (hX : X * X = X) (hY : Y * Y = Y)
    (h : fromBlocks X 0 0 Y * fromBlocks X 0 0 Y = fromBlocks X 0 0 Y) :
    projClass ℂ ⟨fromBlocks X 0 0 Y, h⟩ = idemClass ℂ X hX - idemClass ℂ (1 - Y) (comp_idem hY) := by
  have hY' : (1 - Y) * (1 - Y) = 1 - Y := comp_idem hY
  have hU : fromBlocks 1 0 0 (1 - Y) * fromBlocks 1 0 0 (1 - Y) =
      fromBlocks (1 : Matrix κ κ R) 0 0 (1 - Y) := by
    simp [fromBlocks_multiply, hY']
  have hX1 : fromBlocks X 0 0 1 * fromBlocks X 0 0 1 = fromBlocks X 0 0 (1 : Matrix κ κ R) := by
    simp [fromBlocks_multiply, hX]
  let P : Proj R κ := ⟨fromBlocks X 0 0 Y, h⟩
  let U : Proj R κ := ⟨fromBlocks 1 0 0 (1 - Y), hU⟩
  let Z : Proj R κ := ⟨fromBlocks X 0 0 1, hX1⟩
  have hUc : projClass ℂ U = idemClass ℂ (1 - Y) hY' := rfl
  have hZc : projClass ℂ Z = idemClass ℂ X hX := projClass_fromBlocks_one X hX hX1
  let F : I → Matrix ((κ ⊕ κ) ⊕ (κ ⊕ κ)) ((κ ⊕ κ) ⊕ (κ ⊕ κ)) R := fun t =>
    fromBlocks (fromBlocks X 0 0 1) 0 0 (rotateAgainst (𝕜 := ℂ) t ⟨Y, hY⟩ ⟨Y, hY⟩).val
  have hF : ∀ t, F t * F t = F t := by
    intro t
    simp only [F, fromBlocks_multiply, (rotateAgainst (𝕜 := ℂ) t ⟨Y, hY⟩ ⟨Y, hY⟩).property, hX1,
      mul_zero, zero_mul, add_zero, zero_add]
  have hFc : Continuous F :=
    continuous_const.matrix_fromBlocks continuous_const continuous_const
      (continuous_rotateAgainst (𝕜 := ℂ) (p := fun _ : I => (⟨Y, hY⟩ : Idempotent R κ))
        (q := fun _ : I => (⟨Y, hY⟩ : Idempotent R κ)) continuous_id continuous_const
        continuous_const).subtype_val
  let γ : C(I, Proj R (κ ⊕ κ)) := ⟨fun t => ⟨F t, hF t⟩, hFc.subtype_mk _⟩
  have h0 : γ 0 = blockSum P U := by
    apply Subtype.ext
    change F 0 = _
    simp only [F]
    rw [rotateAgainst_zero]
    apply Matrix.ext
    rintro ((i | i) | (i | i)) ((k | k) | (k | k)) <;>
      simp [blockSum, interleave, P, U]
  have h1 : γ 1 = blockSum Z (reference R κ) := by
    apply Subtype.ext
    change F 1 = _
    simp only [F]
    rw [rotateAgainst_one]
    change fromBlocks (fromBlocks X 0 0 1) 0 0 (difference Y Y) = _
    rw [difference_self hY]
    apply Matrix.ext
    rintro ((i | i) | (i | i)) ((k | k) | (k | k)) <;>
      simp [blockSum, interleave, Z, reference, base]
  have hγ := projClass_path (𝕜 := ℂ) γ
  rw [h0, h1, projClass_blockSum, projClass_pad, hZc, hUc] at hγ
  exact eq_sub_of_add_eq hγ

theorem projClass_fromBlocks_mem
    (hH : ∀ (m : ℕ) (P : Matrix (Fin m) (Fin m) R) (hP : P * P = P),
      Statement.idempotentClass ℂ P hP ∈ H)
    (X Y : Matrix κ κ R) (hX : X * X = X) (hY : Y * Y = Y)
    (h : fromBlocks X 0 0 Y * fromBlocks X 0 0 Y = fromBlocks X 0 0 Y) :
    projClass ℂ ⟨fromBlocks X 0 0 Y, h⟩ ∈ H := by
  rw [projClass_fromBlocks_sub X Y hX hY h]
  exact H.sub_mem (idemClass_mem hH X hX) (idemClass_mem hH (1 - Y) (comp_idem hY))

theorem projClass_mem
    (hH : ∀ (m : ℕ) (P : Matrix (Fin m) (Fin m) R) (hP : P * P = P),
      Statement.idempotentClass ℂ P hP ∈ H)
    (Q : Proj R ι) : projClass ℂ Q ∈ H := by
  let γ₁ : C(I, Proj R (ι ⊕ ι)) :=
    ⟨fun t => referenceDifferencePath (𝕜 := ℂ) t Q,
      continuous_referenceDifferencePath continuous_id continuous_const⟩
  let γ₂ : C(I, Proj R (ι ⊕ ι)) :=
    ⟨fun t => rotateAgainst (𝕜 := ℂ) t Q (reference R ι),
      continuous_rotateAgainst continuous_id continuous_const continuous_const⟩
  have e₁ := projClass_path (𝕜 := ℂ) γ₁
  have e₂ := projClass_path (𝕜 := ℂ) γ₂
  have h₁₀ : γ₁ 0 = pairDifference Q (reference R ι) := referenceDifferencePath_zero (𝕜 := ℂ) Q
  have h₁₁ : γ₁ 1 = blockSum Q (reference R ι) := referenceDifferencePath_one (𝕜 := ℂ) Q
  have h₂₁ : γ₂ 1 = pairDifference Q (reference R ι) := rotateAgainst_one Q (reference R ι)
  have hR : (1 - (reference R ι).val) * (1 - (reference R ι).val) = 1 - (reference R ι).val :=
    comp_idem (reference R ι).property
  have h₂₀ : γ₂ 0 = ⟨fromBlocks Q.val 0 0 (1 - (reference R ι).val), by
      simp [fromBlocks_multiply, Q.property, hR]⟩ :=
    Subtype.ext (rotateAgainst_zero Q (reference R ι))
  rw [h₁₀, h₁₁, projClass_pad] at e₁
  rw [h₂₁, h₂₀] at e₂
  rw [← e₁, ← e₂]
  exact projClass_fromBlocks_mem hH _ _ Q.property hR _

theorem projClass_eq_zero (sc : R →A[ℂ] ℂ) (s : ℂ →A[ℂ] R)
    (hs : sc.comp s = ContinuousAlgHom.id ℂ ℂ)
    (hH : ∀ (m : ℕ) (P : Matrix (Fin m) (Fin m) R) (hP : P * P = P),
      Statement.idempotentClass ℂ P hP ∈ (TopK.map s 0).range)
    (Q : Proj R ι) (hQ : onProj sc Q = reference ℂ ι) : projClass ℂ Q = 0 := by
  obtain ⟨y, hy⟩ := projClass_mem (H := (TopK.map s 0).range) hH Q
  have hsc : TopK.map sc 0 (projClass ℂ Q) = 0 := by
    rw [map_projClass, hQ, projClass_reference]
  have hy0 : y = 0 := by
    have h := DFunLike.congr_fun (TopK.map_comp (j := 0) s sc) y
    rw [hs, TopK.map_id, AddMonoidHom.comp_apply, hy, hsc] at h
    exact h
  rw [← hy, hy0, map_zero]

end Bost.Graph.Degrees
