module

public import Bost.Amenable.Asymptotic.BottElement
public import Bost.Amenable.Asymptotic.Morphism

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

variable {G J : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra J]
  {α : IsometricAction ℂ G (Susp 1 (Susp 1 ℂ))} {β : IsometricAction ℂ G J}

structure ProjectionEntries (h : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)) : Prop where
  adjoint (i j : Fin 2) : star (h i j) = h j i
  idempotent (i j : Fin 2) : h i 0 * h 0 j + h i 1 * h 1 j +
    (if i = 1 then h i j else 0) + (if j = 1 then h i j else 0) = h i j

theorem bottEntry_projectionEntries : ProjectionEntries bottEntry :=
  ⟨star_bottEntry, bottEntry_idempotent⟩

variable {h : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)}

def rhoMatrix (φ : AsymptoticMorphism α β) (h : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)) (i j : Fin 2)
    (x : openCube 1) : J :=
  min 1 (rhoParameter x) • φ.map (rhoTime x) (h i j)

theorem tendsto_rhoMatrix_adjoint (φ : AsymptoticMorphism α β) (hh : ProjectionEntries h)
    (i j : Fin 2) :
    Tendsto (fun x => star (rhoMatrix φ h i j x) - rhoMatrix φ h j i x) (cocompact (openCube 1))
      (𝓝 0) := by
  obtain ⟨M, hM⟩ := φ.bounded (h i j)
  obtain ⟨N, hN⟩ := φ.bounded (h j i)
  have he : Tendsto (fun t => star (φ.map t (h i j)) - φ.map t (h j i)) atTop
      (𝓝 0) := by
    have h' := (φ.asymptotic_star (h i j)).neg
    rw [neg_zero, hh.adjoint] at h'
    refine h'.congr fun t => ?_
    abel
  refine tendsto_rhoDefect _ (M + N) (fun x => ?_) _ he fun x hu => ?_
  · have hm : 0 ≤ min 1 (rhoParameter x) := le_min zero_le_one (rhoParameter_pos x).le
    rw [rhoMatrix, rhoMatrix, star_smul, star_trivial (min 1 (rhoParameter x)), ← smul_sub,
      norm_smul, Real.norm_of_nonneg hm]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ (hN _))) hm
    rw [norm_star]
    exact hM _
  · rw [rhoMatrix, rhoMatrix, min_eq_left hu, one_smul, one_smul]

theorem tendsto_rhoMatrix_idempotent (φ : AsymptoticMorphism α β) (hh : ProjectionEntries h)
    (i j : Fin 2) :
    Tendsto (fun x => rhoMatrix φ h i 0 x * rhoMatrix φ h 0 j x +
      rhoMatrix φ h i 1 x * rhoMatrix φ h 1 j x + (if i = 1 then rhoMatrix φ h i j x else 0) +
      (if j = 1 then rhoMatrix φ h i j x else 0) - rhoMatrix φ h i j x)
      (cocompact (openCube 1)) (𝓝 0) := by
  have hb (k l : Fin 2) := φ.bounded (h k l)
  choose M hM using hb
  have hM0 (k l : Fin 2) : 0 ≤ M k l := (norm_nonneg _).trans (hM k l ⟨(1 : ℝ), self_mem_Ici⟩)
  let v (k l : Fin 2) (t : Set.Ici (1 : ℝ)) := φ.map t (h k l)
  let c (p : Prop) [Decidable p] (z : J) : J := if p then z else 0
  have hc (p : Prop) [Decidable p] (z : J) : ‖c p z‖ ≤ ‖z‖ := by
    unfold c
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hif (p : Prop) [Decidable p] : Tendsto (fun t =>
      φ.map t (if p then h i j else 0) - c p (v i j t)) atTop (𝓝 0) := by
    by_cases hp : p
    · simp only [c, v, ite_eq_left hp, sub_self]
      exact tendsto_const_nhds
    · simp only [c, ite_eq_right hp, sub_zero]
      have h := φ.asymptotic_smul 0 0
      simpa only [zero_smul, sub_zero] using h
  have he : Tendsto (fun t => v i 0 t * v 0 j t + v i 1 t * v 1 j t + c (i = 1) (v i j t) +
      c (j = 1) (v i j t) - v i j t) atTop (𝓝 0) := by
    have h1 := φ.asymptotic_mul (h i 0) (h 0 j)
    have h2 := φ.asymptotic_mul (h i 1) (h 1 j)
    have h3 := φ.asymptotic_add (h i 0 * h 0 j) (h i 1 * h 1 j)
    have h4 := φ.asymptotic_add (h i 0 * h 0 j + h i 1 * h 1 j)
      (if i = 1 then h i j else 0)
    have h5 := φ.asymptotic_add (h i 0 * h 0 j + h i 1 * h 1 j +
      (if i = 1 then h i j else 0)) (if j = 1 then h i j else 0)
    rw [hh.idempotent] at h5
    have h := (((((h1.add h2).add h3).add h4).add h5).neg.sub (hif (i = 1))).sub (hif (j = 1))
    simp only [add_zero, neg_zero, sub_zero] at h
    refine h.congr fun t => ?_
    simp only [v]
    abel
  refine tendsto_rhoDefect _ (M i 0 * M 0 j + M i 1 * M 1 j + M i j + M i j + M i j)
    (fun x => ?_) _ he fun x hu => ?_
  · have hm : 0 ≤ min 1 (rhoParameter x) := le_min zero_le_one (rhoParameter_pos x).le
    have hm1 : min 1 (rhoParameter x) ≤ 1 := min_le_left _ _
    have hw (k l : Fin 2) : ‖rhoMatrix φ h k l x‖ ≤ min 1 (rhoParameter x) * M k l := by
      rw [rhoMatrix, norm_smul, Real.norm_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left (hM k l _) hm
    have hp (k : Fin 2) : ‖rhoMatrix φ h i k x * rhoMatrix φ h k j x‖ ≤
        min 1 (rhoParameter x) * (M i k * M k j) := by
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul (hw i k) ((hw k j).trans (mul_le_of_le_one_left (hM0 k j) hm1))
        (norm_nonneg _) (mul_nonneg hm (hM0 i k))).trans_eq ?_
      rw [mul_assoc]
    change ‖rhoMatrix φ h i 0 x * rhoMatrix φ h 0 j x + rhoMatrix φ h i 1 x * rhoMatrix φ h 1 j x +
      c (i = 1) (rhoMatrix φ h i j x) + c (j = 1) (rhoMatrix φ h i j x) - rhoMatrix φ h i j x‖ ≤ _
    have h1 := (hc (i = 1) (rhoMatrix φ h i j x)).trans (hw i j)
    have h2 := (hc (j = 1) (rhoMatrix φ h i j x)).trans (hw i j)
    refine (norm_sub_le _ _).trans ?_
    have h3 := norm_add_le (rhoMatrix φ h i 0 x * rhoMatrix φ h 0 j x +
      rhoMatrix φ h i 1 x * rhoMatrix φ h 1 j x + c (i = 1) (rhoMatrix φ h i j x))
      (c (j = 1) (rhoMatrix φ h i j x))
    have h4 := norm_add₃_le (a := rhoMatrix φ h i 0 x * rhoMatrix φ h 0 j x)
      (b := rhoMatrix φ h i 1 x * rhoMatrix φ h 1 j x) (c := c (i = 1) (rhoMatrix φ h i j x))
    have h5 := hp 0
    have h6 := hp 1
    have h7 := hw i j
    nlinarith
  · have hw (k l : Fin 2) : rhoMatrix φ h k l x = v k l (rhoTime x) := by
      rw [rhoMatrix, min_eq_left hu, one_smul]
    simp only [hw]
    rfl

end Bost.Asymptotic
