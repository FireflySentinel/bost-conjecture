module

public import Definitions.KDefs

@[expose] public section

open scoped BigOperators Matrix Kronecker unitInterval Topology

noncomputable section

namespace Bost

universe u v w

section Clutch

variable {S : Type*} [Ring S]

def clutchProjection (a a' : S) :
    {p : Matrix (Fin 2) (Fin 2) S // p * p = p} := by
  have diag10_idem : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) S) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    rw [Matrix.mul_fin_two]
    congr! <;> simp

  have wInv_mul_wMat (a a' : S) : wInv a a' * wMat a a' = 1 := by
    have h1 : !![1, -a; 0, 1] * !![1, a; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) S) := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      congr! <;> simp
    have h2 : !![1, 0; a', 1] * !![1, 0; -a', 1] = (1 : Matrix (Fin 2) (Fin 2) S) := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      congr! <;> simp
    have h3 : !![0, 1; -1, 0] * !![0, -1; 1, 0] = (1 : Matrix (Fin 2) (Fin 2) S) := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      congr! <;> simp
    simp only [wMat, wInv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc !![1, -a; 0, 1] !![1, a; 0, 1], h1, Matrix.one_mul,
      ← Matrix.mul_assoc !![1, 0; a', 1] !![1, 0; -a', 1], h2, Matrix.one_mul,
      ← Matrix.mul_assoc !![1, -a; 0, 1] !![1, a; 0, 1], h1, Matrix.one_mul, h3]
  refine ⟨clutch a a', ?_⟩
  calc clutch a a' * clutch a a'
      = wMat a a' * !![1, 0; 0, 0] * (wInv a a' * wMat a a') * !![1, 0; 0, 0] * wInv a a' := by
        simp only [clutch, Matrix.mul_assoc]
    _ = clutch a a' := by
        rw [wInv_mul_wMat, Matrix.mul_one, Matrix.mul_assoc (wMat a a'), diag10_idem, clutch]

def clutchMap [TopologicalSpace S] [IsTopologicalRing S] {Z : Type*}
    [TopologicalSpace Z] (a a' : C(Z, S)) :
    C(Z, {p : Matrix (Fin 2) (Fin 2) S // p * p = p}) where
  toFun z := clutchProjection (a z) (a' z)
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous fun z => clutch (a z) (a' z)
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Bost.clutch, wMat, wInv] <;> fun_prop

def clutchBoundary (S : Type*) [Ring S] :
    {p : Matrix (Fin 2) (Fin 2) S // p * p = p ∧
      ∀ a b : S, a * b = 1 → b * a = 1 → clutch a b = p} := by
  refine ⟨!![1, 0; 0, 0], ?_, ?_⟩
  · rw [Matrix.mul_fin_two]
    congr! <;> simp
  intro a a' h h'
  have hw : wMat a a' = !![a, 0; 0, a'] := by
    simp only [wMat, Matrix.mul_fin_two]
    congr! <;> simp [h, h']
  have hw' : wInv a a' = !![a', 0; 0, a] := by
    simp only [wInv, Matrix.mul_fin_two]
    congr! <;> simp [h, h']
  rw [clutch, hw, hw', Matrix.mul_fin_two, Matrix.mul_fin_two]
  congr! <;> simp [h]

end Clutch

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]

def bottConstant : {p : Matrix (BI 𝕜) (BI 𝕜) 𝕜 // p * p = p} := by
  refine ⟨bottE0 𝕜, ?_⟩
  have h := congrArg (Matrix.compRingEquiv (Fin 2) (Fin (BottData.c 𝕜)) 𝕜)
    (clutchBoundary (Matrix (Fin (BottData.c 𝕜)) (Fin (BottData.c 𝕜)) 𝕜)).property.1
  rwa [map_mul] at h

def bottProjection (r : BR 𝕜) : {p : Matrix (BI 𝕜) (BI 𝕜) 𝕜 // p * p = p} := by
  refine ⟨bottE 𝕜 r, ?_⟩
  have := congrArg (Matrix.compRingEquiv (Fin 2) (Fin (BottData.c 𝕜)) 𝕜)
    (clutchProjection (1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y r.1 - 1))
      (1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y' r.1 - 1))).property
  rwa [map_mul] at this

def bottProjectionMap : C(BR 𝕜, {p : Matrix (BI 𝕜) (BI 𝕜) 𝕜 // p * p = p}) where
  toFun := bottProjection 𝕜
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hr : Continuous fun r : BR 𝕜 => ((ramp (-r.2) : ℝ) : 𝕜) := by
      unfold ramp
      fun_prop
    let a : C(BR 𝕜, Matrix (Fin (BottData.c 𝕜)) (Fin (BottData.c 𝕜)) 𝕜) :=
      ⟨fun r => 1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y r.1 - 1),
        continuous_const.add (hr.smul ((BottData.cont_Y.comp continuous_fst).sub continuous_const))⟩
    let b : C(BR 𝕜, Matrix (Fin (BottData.c 𝕜)) (Fin (BottData.c 𝕜)) 𝕜) :=
      ⟨fun r => 1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y' r.1 - 1),
        continuous_const.add (hr.smul ((BottData.cont_Y'.comp continuous_fst).sub continuous_const))⟩
    have hc := (clutchMap a b).continuous.subtype_val
    exact continuous_matrix fun i j => (hc.matrix_elem i.1 j.1).matrix_elem i.2 j.2

def bottFamily : {f : C(BR 𝕜, {p : Matrix (BI 𝕜) (BI 𝕜) 𝕜 // p * p = p}) //
    ∀ r, 1 ≤ ‖r‖ → f r = bottConstant 𝕜} := by
  refine ⟨bottProjectionMap 𝕜, ?_⟩
  · intro r h
    apply Subtype.ext
    change bottE 𝕜 r = bottE0 𝕜
    have ramp_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : ramp x = 1 := by
      rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

    have ramp_of_le {x : ℝ} (h : x ≤ -(1 / 2)) : ramp x = 0 := by
      rw [ramp, max_eq_left]; exact (min_le_right _ _).trans (by linarith)
    have clutch_inv {a b : Matrix (Fin (BottData.c 𝕜)) (Fin (BottData.c 𝕜)) 𝕜}
        (h : a * b = 1) (h' : b * a = 1) : clutch a b = !![1, 0; 0, 0] :=
      (clutchBoundary _).property.2 a b h h'
    have clutch_one_one := clutch_inv (a := 1) (b := 1) (one_mul 1) (one_mul 1)
    unfold bottE bottE0
    apply congrArg (Matrix.comp (Fin 2) (Fin 2) (Fin (BottData.c 𝕜)) (Fin (BottData.c 𝕜)) 𝕜)
    rw [Prod.norm_def, le_max_iff] at h
    rcases h with h | h
    · rw [BottData.one_of_large _ h, BottData.one_of_large' _ h]
      simpa using clutch_one_one
    · rw [Real.norm_eq_abs, le_abs] at h
      rcases h with h | h
      · rw [ramp_of_le (by linarith)]
        simpa using clutch_one_one
      · rw [ramp_of_ge (by linarith)]
        simpa using clutch_inv (BottData.mul_Y' r.1) (BottData.Y'_mul r.1)

end Bost
