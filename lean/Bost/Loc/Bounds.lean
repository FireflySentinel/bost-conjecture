module

public import Bost.Loc.Bott

@[expose] public section

open scoped Matrix.Norms.Operator
noncomputable section
namespace Bost.Loc
variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]

abbrev Tangent := Fin (BottData.d 𝕜) → ℝ

def factor (v : Tangent 𝕜) (i : Fin 9) :=
  (clList (BottData.Y (𝕜 := 𝕜) v - 1) (BottData.Y' v - 1)).get i

theorem continuous_factor (i : Fin 9) : Continuous fun v => factor 𝕜 v i := by
  have h : Continuous (BottData.Y (𝕜 := 𝕜)) := BottData.cont_Y
  have h' : Continuous (BottData.Y' (𝕜 := 𝕜)) := BottData.cont_Y'
  have hcp {f : Tangent 𝕜 → Matrix (Fin 2) (Fin 2)
      (Matrix (Fin (BottData.c 𝕜)) (Fin (BottData.c 𝕜)) 𝕜)} (hf : Continuous f) :
      Continuous fun v => cp (f v) :=
    continuous_matrix fun x y => (hf.matrix_elem x.1 y.1).matrix_elem x.2 y.2
  fin_cases i <;> simp [factor, clList] <;>
    constructor <;> first | exact continuous_const | apply hcp
  all_goals
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

def Uniform (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ v : Tangent 𝕜, ∀ s ∈ clList (BottData.Y (𝕜 := 𝕜) v - 1) (BottData.Y' v - 1),
    ‖s.1‖ ≤ C ∧ ‖s.2‖ ≤ C

theorem exists_uniform : ∃ C, Uniform 𝕜 C := by
  have h : Continuous (factor 𝕜) := continuous_pi (continuous_factor 𝕜)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Tangent 𝕜) 1).exists_bound_of_continuousOn h.continuousOn
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro v s hs
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
  change ‖(factor 𝕜 v i).1‖ ≤ _ ∧ ‖(factor 𝕜 v i).2‖ ≤ _
  have hv : ‖factor 𝕜 v‖ ≤ C := by
    by_cases hv : ‖v‖ ≤ 1
    · exact hC v (by simpa using hv)
    · let w := ‖v‖⁻¹ • v
      have hw : ‖w‖ = 1 := by
        unfold w
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact inv_mul_cancel₀ (by linarith)
      have he : factor 𝕜 v = factor 𝕜 w := by
        funext j
        let f := fun x y : Matrix (Fin (BottData.c 𝕜)) (Fin (BottData.c 𝕜)) 𝕜 =>
          (clList (x - 1) (y - 1)).get j
        exact congrArg₂ f ((BottData.one_of_large v (by linarith)).trans
          (BottData.one_of_large w hw.ge).symm)
          ((BottData.one_of_large' v (by linarith)).trans (BottData.one_of_large' w hw.ge).symm)
      rw [he]
      exact hC w (by simpa using hw.le)
  have hi := (norm_le_pi_norm (factor 𝕜 v) i).trans (hv.trans (le_max_right 1 C))
  rwa [Prod.norm_def, max_le_iff] at hi

end Bost.Loc
