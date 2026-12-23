module

public import Bost.Graph.Bott.Props

@[expose] public section

noncomputable section
open scoped unitInterval
open Matrix

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec

namespace ExactPart

section Generic

variable {R : Type*} [Ring R] [Algebra ℂ R] {ι : Type*} (φ : R →+* R)

theorem skron_map {κ : Type*} (hφ : ∀ c : ℂ, φ (algebraMap ℂ R c) = algebraMap ℂ R c)
    (p : Matrix ι ι R) (e : Matrix κ κ ℂ) : (skron p e).map φ = skron (p.map φ) e := by
  ext x y
  simp only [map_apply, skron_apply, Algebra.smul_def, map_mul, hφ]

theorem diagR_map [DecidableEq ι] (hφ : ∀ c : ℂ, φ (algebraMap ℂ R c) = algebraMap ℂ R c) (D : ι → ℝ) :
    (diagR D : Matrix ι ι R).map φ = diagR D := by
  simp only [diagR, diagonal_map (map_zero φ), hφ]

theorem baseE_map [DecidableEq ι] (hφ : ∀ c : ℂ, φ (algebraMap ℂ R c) = algebraMap ℂ R c) :
    (baseE : Matrix (ι × BI ℂ) (ι × BI ℂ) R).map φ = baseE := by
  simp only [baseE, skron_map φ hφ, Matrix.map_one φ (map_zero φ) (map_one φ)]

variable [Fintype ι] [DecidableEq ι]

theorem bottU_map (hφ : ∀ c : ℂ, φ (algebraMap ℂ R c) = algebraMap ℂ R c) (v : Matrix ι ι R)
    (D : ι → ℝ) (y : Matrix (Fin cdim) (Fin cdim) ℂ) :
    (bottU v D y).map φ = bottU (v.map φ) D y := by
  unfold bottU
  rw [Matrix.map_add _ (map_add φ), Matrix.map_one φ (map_zero φ) (map_one φ), skron_map φ hφ,
    Matrix.map_mul, diagR_map φ hφ]

theorem clutchE_map (hφ : ∀ c : ℂ, φ (algebraMap ℂ R c) = algebraMap ℂ R c) (v : Matrix ι ι R)
    (D : ι → ℝ) (Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ) :
    (clutchE v D Y Y').map φ = clutchE (v.map φ) D Y Y' := by
  have h := clutch_map φ.mapMatrix (bottU v D Y) (bottU v D Y')
  simp only [RingHom.mapMatrix_apply, bottU_map φ hφ] at h
  unfold clutchE
  rw [← h]
  rfl

theorem step_map (hφ : ∀ c : ℂ, φ (algebraMap ℂ R c) = algebraMap ℂ R c) (v : Matrix ι ι R)
    (D H : ι → ℝ) (Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ) :
    (step v D H Y Y').map φ = step (v.map φ) D H Y Y' := by
  unfold step
  rw [← RingHom.mapMatrix_apply]
  simp only [map_add, map_mul, map_sub, RingHom.mapMatrix_apply, diagR_map φ hφ, baseE_map φ hφ,
    clutchE_map φ hφ]

end Generic

end ExactPart

open ExactPart

universe v

theorem towerMap : TowerMap.{v} := by
  intro R _ _ ι _ _ φ hφ ρ a sh k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [tower, tower, step_map φ hφ, ih]

end Bost.Graph.Bott
