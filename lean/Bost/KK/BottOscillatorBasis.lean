module

public import Bost.KK.BottOscillatorBlock

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

namespace Bost.KK.BottOscillator

open BottClifford
variable (𝕜 : Type) [RCLike 𝕜]

def rawVacuum : SpinSpace 𝕜 := WithLp.toLp 2 (Matrix.vec (1 : BottClifford.Mat 𝕜))

theorem rawVacuum_ne_zero : rawVacuum 𝕜 ≠ 0 := by
  intro h
  have h' := congrArg (fun x : SpinSpace 𝕜 => x ((0,0),(0,0))) h
  simp [rawVacuum,Matrix.vec] at h'

def spinVacuum : SpinSpace 𝕜 := (‖rawVacuum 𝕜‖⁻¹:ℝ) • rawVacuum 𝕜

theorem spinVacuum_norm : ‖spinVacuum 𝕜‖ = 1 := by
  rw [spinVacuum,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (rawVacuum_ne_zero 𝕜))]

theorem Jop_rawVacuum (i : Fin 8) : Jop 𝕜 i (rawVacuum 𝕜) = rawVacuum 𝕜 := by
  have h := (J_fixed_iff 𝕜 i (1 : BottClifford.Mat 𝕜)).2 (Commute.one_left _)
  exact congrArg (WithLp.toLp 2) h

theorem Jop_spinVacuum (i : Fin 8) : Jop 𝕜 i (spinVacuum 𝕜) = spinVacuum 𝕜 := by
  rw [spinVacuum,map_smul_of_tower,Jop_rawVacuum]

theorem Pop_spinVacuum : Pop 𝕜 (spinVacuum 𝕜) = spinVacuum 𝕜 := by
  rw [spinVacuum,map_smul_of_tower]
  exact congrArg (fun v : SpinSpace 𝕜 => (‖rawVacuum 𝕜‖⁻¹:ℝ) • v) (congrArg (WithLp.toLp 2) (P_vec_one 𝕜))

theorem Xop_square (i : Fin 8) : Xop 𝕜 i * Xop 𝕜 i = 1 := by
  rw [Xop,← map_mul (matrixCLM 𝕜),X_square,map_one]

theorem Xop_selfAdjoint (i : Fin 8) (x y : SpinSpace 𝕜) :
    ⟪Xop 𝕜 i x,y⟫_𝕜 = ⟪x,Xop 𝕜 i y⟫_𝕜 := by
  have he : star (Xop 𝕜 i) = Xop 𝕜 i := by rw [Xop,← map_star (matrixCLM 𝕜),X_star]
  rw [← he,star_eq_adjoint,adjoint_inner_left,← star_eq_adjoint,he]

theorem Xop_norm (i : Fin 8) (x : SpinSpace 𝕜) : ‖Xop 𝕜 i x‖ = ‖x‖ := by
  have h := Xop_selfAdjoint 𝕜 i x (Xop 𝕜 i x)
  have hsq : Xop 𝕜 i (Xop 𝕜 i x) = x := congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T x) (Xop_square 𝕜 i)
  rw [hsq,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_injective (by push_cast; exact h))

theorem Jop_selfAdjoint (i : Fin 8) (x y : SpinSpace 𝕜) :
    ⟪Jop 𝕜 i x,y⟫_𝕜 = ⟪x,Jop 𝕜 i y⟫_𝕜 := by
  have he : star (Jop 𝕜 i) = Jop 𝕜 i := by rw [Jop,← map_star (matrixCLM 𝕜),J_star]
  rw [← he,star_eq_adjoint,adjoint_inner_left,← star_eq_adjoint,he]

theorem Jop_Xop_same (i : Fin 8) (x : SpinSpace 𝕜) : Jop 𝕜 i (Xop 𝕜 i x) = - Xop 𝕜 i (Jop 𝕜 i x) := by
  have he := congrArg (matrixCLM 𝕜) (J_X_same 𝕜 i)
  simp only [map_mul,map_neg] at he
  exact congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T x) he

def spinList : List (Fin 8) → SpinSpace 𝕜
  | [] => spinVacuum 𝕜
  | i::l => Xop 𝕜 i (spinList l)

theorem spinList_norm (l : List (Fin 8)) : ‖spinList 𝕜 l‖ = 1 := by
  induction l with
  | nil => exact spinVacuum_norm 𝕜
  | cons i l ih => change ‖Xop 𝕜 i (spinList 𝕜 l)‖ = 1; rw [Xop_norm,ih]

theorem Jop_spinList (i : Fin 8) (l : List (Fin 8)) (hl : l.Nodup) :
    Jop 𝕜 i (spinList 𝕜 l) = if i∈l then -spinList 𝕜 l else spinList 𝕜 l := by
  induction l with
  | nil => simp [spinList,Jop_spinVacuum]
  | cons j l ih =>
    have hj := List.nodup_cons.mp hl
    change Jop 𝕜 i (Xop 𝕜 j (spinList 𝕜 l)) = if i∈j::l then -Xop 𝕜 j (spinList 𝕜 l) else Xop 𝕜 j (spinList 𝕜 l)
    by_cases h : i=j
    · subst j
      rw [Jop_Xop_same,ih hj.2,ite_eq_right hj.1]
      simp
    · have he := congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T (spinList 𝕜 l)) (Jop_Xop_other 𝕜 h).eq
      change Jop 𝕜 i (Xop 𝕜 j (spinList 𝕜 l)) = Xop 𝕜 j (Jop 𝕜 i (spinList 𝕜 l)) at he
      rw [he,ih hj.2]
      by_cases hi : i∈l <;> simp [h,hi]

def spinVector (s : Finset (Fin 8)) : SpinSpace 𝕜 := spinList 𝕜 (s.sort (· ≤ ·))

theorem spinVector_norm (s : Finset (Fin 8)) : ‖spinVector 𝕜 s‖ = 1 := spinList_norm 𝕜 _

theorem Jop_spinVector (i : Fin 8) (s : Finset (Fin 8)) :
    Jop 𝕜 i (spinVector 𝕜 s) = if i∈s then -spinVector 𝕜 s else spinVector 𝕜 s := by
  simpa only [spinVector,Finset.mem_sort] using Jop_spinList 𝕜 i (s.sort (· ≤ ·)) (Finset.sort_nodup _ _)

theorem spinVector_orthonormal : Orthonormal 𝕜 (spinVector 𝕜) := by
  rw [orthonormal_iff_ite]
  intro s t
  by_cases h : s=t
  · subst t; rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,spinVector_norm]; simp
  · rw [ite_eq_right h]
    have hj : ∃ j, (j ∈ s ∧ j ∉ t) ∨ (j ∉ s ∧ j ∈ t) := by
      by_contra he
      push Not at he
      apply h
      ext j
      exact ⟨(he j).1,fun ht => by_contra fun hs => (he j).2 hs ht⟩
    obtain ⟨j,hj|hj⟩ := hj
    all_goals
      have he := Jop_selfAdjoint 𝕜 j (spinVector 𝕜 s) (spinVector 𝕜 t)
      rw [Jop_spinVector,Jop_spinVector] at he
      simp [hj.1,hj.2,inner_neg_left,inner_neg_right] at he
      first | linear_combination (-1/2 : 𝕜) * he | linear_combination (1/2 : 𝕜) * he

def spinBasis : Module.Basis (Finset (Fin 8)) 𝕜 (SpinSpace 𝕜) :=
  basisOfOrthonormalOfCardEqFinrank (spinVector_orthonormal 𝕜) (by simp [SpinPair,Spin,finrank_euclideanSpace])

theorem spinBasis_apply (s : Finset (Fin 8)) : spinBasis 𝕜 s = spinVector 𝕜 s := by
  exact congrFun (coe_basisOfOrthonormalOfCardEqFinrank _ _) s

end Bost.KK.BottOscillator
