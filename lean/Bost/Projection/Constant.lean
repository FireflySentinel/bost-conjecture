import Bost.Projection.Family
import Bost.Projection.Diagonal

/-! # Constant matrices and the input on a single coordinate -/
noncomputable section
open Filter Topology
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
namespace Bost.Proj
variable {H S : Type} [Group H] [Fintype S] {L : WordLen H} {a M : ℝ}
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {p : Ell1 H A}

namespace Family

theorem coeff_bound (W : Matrix S S ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∑ j, ‖W i j‖ₑ ≤ C :=
  ⟨∑ i, ∑ j, ‖W i j‖ₑ, ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.sum_ne_top.mpr fun _ _ => enorm_ne_top,
    fun i => Finset.single_le_sum (f:=fun i => ∑ j, ‖W i j‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ i)⟩

def const (W : Matrix S S ℝ) : Family L a M S :=
  ⟨fun _ => WordKer.const H W, by
    obtain ⟨C,hC,hb⟩ := coeff_bound W
    refine ⟨⟨C,hC,fun B _ _ i => ?_⟩,?_⟩
    · rw [WordKer.rowSum_const]; exact hb i
    · intro B _ _ _
      simp [WordKer.rowSum_zero]⟩

def letter (ha : 0 < a) (W : Matrix S S ℝ) : Family L a M S :=
  ⟨fun _ => WordKer.letter H W, by
    obtain ⟨C,hC,hb⟩ := coeff_bound W
    refine ⟨⟨C * ENNReal.ofReal M,ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,?_⟩,?_⟩
    · intro B hB _ i
      rw [WordKer.rowSum_letter]
      refine mul_le_mul' (hb i) ((ENNReal.tsum_le_tsum fun g => ?_).trans hB)
      exact le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr ((L.isWeight ha.le).one_le g))
    · intro B _ _ _
      simp [WordKer.rowSum_zero]⟩

@[simp] theorem ker_const (W : Matrix S S ℝ) (t : I) :
    (const (L:=L) (a:=a) (M:=M) W).ker t = WordKer.const H W := rfl

@[simp] theorem ker_letter (ha : 0 < a) (W : Matrix S S ℝ) (t : I) :
    (letter (L:=L) (M:=M) ha W).ker t = WordKer.letter H W := rfl

theorem val_const (W : Matrix S S ℝ) (t : I) (hp : Moment L a M (fun i => ‖p i‖ₑ)) (i j : S) :
    (const W).val t hp i j = W i j • (1 : Ell1 H A) :=
  WordKer.eval_const _ _ _ _

theorem val_letter (ha : 0 < a) (W : Matrix S S ℝ) (t : I)
    (hp : Moment L a M (fun i => ‖p i‖ₑ)) (i j : S) :
    (letter ha W).val t hp i j = W i j • p :=
  WordKer.eval_letter _ _ _ _

variable [DecidableEq S]
theorem val_diag (f : S → Prop) (t : I) (hp : Moment L a M (fun i => ‖p i‖ₑ)) :
    (const (diag f ℝ)).val t hp = diag f (Ell1 H A) := by
  apply Matrix.ext; intro i j
  rw [val_const,diag_apply,diag_apply]
  split <;> simp

theorem val_one (t : I) (hp : Moment L a M (fun i => ‖p i‖ₑ)) :
    (const (1 : Matrix S S ℝ)).val t hp = 1 := by
  apply Matrix.ext; intro i j
  rw [val_const,Matrix.one_apply,Matrix.one_apply]
  split <;> simp

omit [Fintype S] in
theorem diag_prop (f : S → Prop) (z : S → EFin H) :
    WordKer.Propagates z 0 (WordKer.const H (diag f ℝ)) := by
  rintro (_|⟨g,l⟩) i j h
  · simp only [WordKer.const_nil,diag_apply] at h
    have he := (of_not_not fun h' => h (ite_eq_right h') : i=j ∧ f i)
    simp [he.1]
  · simp at h

omit [Fintype S] in
theorem one_prop (z : S → EFin H) : WordKer.Propagates z 0 (WordKer.const H (1 : Matrix S S ℝ)) := by
  rintro (_|⟨g,l⟩) i j h
  · by_cases he : i=j
    · simp [he]
    · simp [he] at h
  · simp at h

end Family
end Bost.Proj
