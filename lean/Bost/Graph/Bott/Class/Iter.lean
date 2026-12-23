module

public import Bost.Graph.Bott.Props
public import Bost.Graph.Degrees.Classes

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy
open Matrix

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec Bost.Finite Bost.Telescope

universe v

section

variable {R : Type v} [NormedRing R] [NormedAlgebra ℂ R] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem projClass_fromBlocks_sub (X Y : Matrix κ κ R) (hX : X * X = X) (hY : Y * Y = Y)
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
  have hZc : projClass ℂ Z = idemClass ℂ X hX := Degrees.projClass_fromBlocks_one X hX hX1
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

theorem projClass_pairDifference (e f : Idempotent R κ) :
    projClass ℂ (pairDifference e f) =
      idemClass ℂ e.val e.property - idemClass ℂ f.val f.property := by
  have hm : fromBlocks e.val 0 0 (1 - f.val) * fromBlocks e.val 0 0 (1 - f.val) =
      fromBlocks e.val 0 0 (1 - f.val) := by
    simp [fromBlocks_multiply, e.property, comp_idem f.property]
  let γ : C(I, Proj R κ) :=
    ⟨fun t => rotateAgainst (𝕜 := ℂ) t e f,
      continuous_rotateAgainst continuous_id continuous_const continuous_const⟩
  have hγ := projClass_path (𝕜 := ℂ) γ
  have h0 : γ 0 = ⟨fromBlocks e.val 0 0 (1 - f.val), hm⟩ :=
    Subtype.ext (rotateAgainst_zero (𝕜 := ℂ) e f)
  have h1 : γ 1 = pairDifference e f := rotateAgainst_one (𝕜 := ℂ) e f
  rw [h0, h1, projClass_fromBlocks_sub e.val (1 - f.val) e.property (comp_idem f.property) hm,
    idemClass_congr _ f.property (sub_sub_cancel 1 f.val)] at hγ
  exact hγ.symm

end

section

variable {R : Type v} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem iterC_boundary (ρ : ℝ) (hρ : 1 ≤ ρ) (e f : Idempotent R ι) :
    ∀ (b : ℕ), ∀ x ∈ Cube.boundary (axis ℂ 0 b), iterC ρ e b x = iterC ρ f b x
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | b + 1, x, ⟨i, hi⟩ => by
    change pairProduct (pairRight ρ x) (iterC ρ e b (pairLeft x)) =
      pairProduct (pairRight ρ x) (iterC ρ f b (pairLeft x))
    cases i with
    | inl i => rw [iterC_boundary ρ hρ e f b _ ⟨i, hi⟩]
    | inr i => exact pairProduct_outer (hρ.trans (expand_boundary (by linarith) ⟨i, hi⟩)) _ _

theorem classAt_iterC_succ (ρ : ℝ) (hρ : 1 ≤ ρ) (e f : Idempotent R ι) (b : ℕ) :
    classAt (𝕜 := ℂ) (j := 0) b (pairDifferenceCube (iterC ρ e (b + 1)) (iterC ρ f (b + 1))
      (iterC_boundary ρ hρ e f (b + 1))) =
      classAt (𝕜 := ℂ) (j := 0) 0 (pairDifferenceCube (iterC ρ e 1) (iterC ρ f 1)
        (iterC_boundary ρ hρ e f 1)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    exact (classAt_pairProduct (𝕜 := ℂ) (j := 0) b ρ hρ (iterC ρ e (b + 1)) (iterC ρ f (b + 1))
      (iterC_boundary ρ hρ e f (b + 1))).trans ih

theorem classAt_iterC_one (ρ : ℝ) (hρ : 1 ≤ ρ) (e f : Idempotent R ι) :
    classAt (𝕜 := ℂ) (j := 0) 0 (pairDifferenceCube (iterC ρ e 1) (iterC ρ f 1)
      (iterC_boundary ρ hρ e f 1)) =
      idemClass ℂ e.val e.property - idemClass ℂ f.val f.property := by
  have hc : pairDifferenceCube (iterC ρ e 0) (iterC ρ f 0) (iterC_boundary ρ hρ e f 0) =
      constCube ℂ (pairDifference e f) := GenLoop.ext _ _ fun _ => rfl
  calc classAt (𝕜 := ℂ) (j := 0) 0 (pairDifferenceCube (iterC ρ e 1) (iterC ρ f 1)
        (iterC_boundary ρ hρ e f 1))
      = classAt (𝕜 := ℂ) (j := 0) 0 (pairProductCube ρ hρ (iterC ρ e 0) (iterC ρ f 0)
          (iterC_boundary ρ hρ e f 0)) := rfl
    _ = classAt (𝕜 := ℂ) (j := 0) 0 (Cubes.place (Equiv.sumProdDistrib _ _ (BI ℂ)).symm
          (pairProductCube ρ hρ (iterC ρ e 0) (iterC ρ f 0) (iterC_boundary ρ hρ e f 0))) :=
        (classAt_place _ _ _).symm
    _ = classAt (𝕜 := ℂ) (j := 0) 0 (scaledSusp ρ hρ
          (pairDifferenceCube (iterC ρ e 0) (iterC ρ f 0) (iterC_boundary ρ hρ e f 0))) :=
        classAt_hom _ (pairProductCube_hom ρ hρ _ _ _)
    _ = classAt (𝕜 := ℂ) (j := 0) 0 (Cubes.susp
          (pairDifferenceCube (iterC ρ e 0) (iterC ρ f 0) (iterC_boundary ρ hρ e f 0))) :=
        classAt_hom _ (scaledSusp_hom ρ hρ _)
    _ = projClass ℂ (pairDifference e f) := by rw [hc]; rfl
    _ = _ := projClass_pairDifference e f

end

theorem classIter : ClassIter.{v} := by
  intro R _ _ N ρ hρ e f b h
  exact (classAt_iterC_succ ρ hρ e f b).trans (classAt_iterC_one ρ hρ e f)

end Bost.Graph.Bott
