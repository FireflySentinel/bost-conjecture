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

variable {R : Type*} [Ring R] [Algebra ℂ R] {ι : Type*} {κ : Type*}

theorem skron_add_right (p : Matrix ι ι R) (e e' : Matrix κ κ ℂ) :
    skron p (e + e') = skron p e + skron p e' := by
  ext x y
  simp [skron_apply, add_smul]

theorem skron_zero_right (p : Matrix ι ι R) : skron p (0 : Matrix κ κ ℂ) = 0 := by
  ext x y
  simp [skron_apply]

theorem skron_one_one [DecidableEq ι] [DecidableEq κ] : skron (1 : Matrix ι ι R) (1 : Matrix κ κ ℂ) = 1 := by
  ext x y
  simp only [skron_apply, one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

theorem skron_smul_left (c : ℂ) (p : Matrix ι ι R) (e : Matrix κ κ ℂ) :
    skron (c • p) e = skron p (c • e) := by
  ext x y
  simp [skron_apply, smul_smul, mul_comm]

def splitHom [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (p : Matrix ι ι R) (hp : p * p = p) :
    Matrix κ κ ℂ × Matrix κ κ ℂ →+* Matrix (ι × κ) (ι × κ) R where
  toFun u := skron p u.1 + skron (1 - p) u.2
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one]
    rw [← skron_add, add_sub_cancel, skron_one_one]
  map_mul' u w := by
    have h₁ : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
    have h₂ : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
    have h₃ : (1 - p) * (1 - p) = 1 - p := by rw [sub_mul, one_mul, h₁, sub_zero]
    simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, skron_mul, hp, h₃, h₁, h₂,
      skron_zero, add_zero, zero_add]
  map_zero' := by simp [skron_zero_right]
  map_add' u w := by
    simp only [Prod.fst_add, Prod.snd_add, skron_add_right]
    abel

end Generic

section Split

variable {R : Type*} [Ring R] [Algebra ℂ R] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bottU_split (p : Matrix ι ι R) (hp : p * p = p) (s : ℝ)
    (y : Matrix (Fin cdim) (Fin cdim) ℂ) :
    bottU p (fun _ => s) y = splitHom p hp (1 + (s : ℂ) • (y - 1), 1) := by
  have hd : (diagR (fun _ : ι => s) : Matrix ι ι R) * p = (s : ℂ) • p := by
    ext i j
    simp [diagR, diagonal_mul, Algebra.smul_def]
  have h1 : (1 : Matrix (ι × Fin cdim) (ι × Fin cdim) R) =
      skron p (1 : Matrix (Fin cdim) (Fin cdim) ℂ) + skron (1 - p) (1 : Matrix (Fin cdim) (Fin cdim) ℂ) := by
    rw [← skron_add, add_sub_cancel, skron_one_one]
  show 1 + skron (diagR (fun _ : ι => s) * p) (y - 1) =
    skron p (1 + (s : ℂ) • (y - 1)) + skron (1 - p) 1
  rw [hd, skron_smul_left, skron_add_right, h1]
  abel

theorem flat_clutch_split (p : Matrix ι ι R) (hp : p * p = p)
    (a a' : Matrix (Fin cdim) (Fin cdim) ℂ) :
    flat (clutch (splitHom p hp (a, 1)) (splitHom p hp (a', 1))) =
      skron p (Matrix.comp _ _ _ _ _ (clutch a a')) + skron (1 - p) (bottE0 ℂ) := by
  have e1 : ∀ i j, ((clutch ((a, 1) : Matrix (Fin cdim) (Fin cdim) ℂ × Matrix (Fin cdim) (Fin cdim) ℂ)
      (a', 1)) i j).1 = clutch a a' i j := fun i j =>
    congrFun (congrFun (clutch_map
      (RingHom.fst (Matrix (Fin cdim) (Fin cdim) ℂ) (Matrix (Fin cdim) (Fin cdim) ℂ)) (a, 1) (a', 1)) i) j
  have e2 : ∀ i j, ((clutch ((a, 1) : Matrix (Fin cdim) (Fin cdim) ℂ × Matrix (Fin cdim) (Fin cdim) ℂ)
      (a', 1)) i j).2 = clutch 1 1 i j := fun i j =>
    congrFun (congrFun (clutch_map
      (RingHom.snd (Matrix (Fin cdim) (Fin cdim) ℂ) (Matrix (Fin cdim) (Fin cdim) ℂ)) (a, 1) (a', 1)) i) j
  rw [← clutch_map (splitHom (κ := Fin cdim) p hp) (a, 1) (a', 1)]
  ext κ μ
  show ((clutch ((a, 1) : Matrix (Fin cdim) (Fin cdim) ℂ × Matrix (Fin cdim) (Fin cdim) ℂ)
      (a', 1)) κ.2.1 μ.2.1).1 κ.2.2 μ.2.2 • p κ.1 μ.1 +
      ((clutch ((a, 1) : Matrix (Fin cdim) (Fin cdim) ℂ × Matrix (Fin cdim) (Fin cdim) ℂ)
      (a', 1)) κ.2.1 μ.2.1).2 κ.2.2 μ.2.2 • (1 - p) κ.1 μ.1 =
    clutch a a' κ.2.1 μ.2.1 κ.2.2 μ.2.2 • p κ.1 μ.1 +
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (Matrix (Fin cdim) (Fin cdim) ℂ)) κ.2.1 μ.2.1
        κ.2.2 μ.2.2 • (1 - p) κ.1 μ.1
  rw [e1, e2, clutch_one_one]

theorem clutchE_split (p : Matrix ι ι R) (hp : p * p = p) (s : ℝ)
    (y y' : Matrix (Fin cdim) (Fin cdim) ℂ) :
    clutchE p (fun _ => s) y y' =
      skron p (Matrix.comp _ _ _ _ _ (clutch (1 + (s : ℂ) • (y - 1)) (1 + (s : ℂ) • (y' - 1)))) +
        skron (1 - p) (bottE0 ℂ) := by
  unfold clutchE
  rw [bottU_split p hp, bottU_split p hp, flat_clutch_split]

theorem step_eq (p : Matrix ι ι R) (hp : p * p = p) (r : BR ℂ) :
    step p (fun _ : ι => ramp (-r.2)) (fun _ : ι => Psi r.2) (BottData.Y r.1) (BottData.Y' r.1) =
      skron p (bottE ℂ r) + skron (1 - p) (bottE0 ℂ) := by
  have hP : skron p (bottE ℂ r) + skron (1 - p) (bottE0 ℂ) =
      clutchE p (fun _ => ramp (-r.2)) (BottData.Y r.1) (BottData.Y' r.1) := by
    rw [clutchE_split p hp]
    rfl
  rw [hP]
  by_cases hΨ : Psi r.2 = 1
  · have h1 : (diagR (fun _ : ι × BI ℂ => (1 : ℝ)) : Matrix (ι × BI ℂ) (ι × BI ℂ) R) = 1 := by
      simp [diagR]
    simp only [step, hΨ, h1, one_mul, mul_one, add_sub_cancel]
  · have hlt : 1 < |r.2| := by
      by_contra h
      exact hΨ (ramp_of_ge (by linarith [not_lt.mp h]))
    have hs : ramp (-r.2) = 0 ∨ ramp (-r.2) = 1 := by
      rcases lt_abs.mp hlt with h | h
      · exact Or.inl (ramp_of_le (by linarith))
      · exact Or.inr (ramp_of_ge (by linarith))
    have hc : clutch (1 + ((ramp (-r.2) : ℝ) : ℂ) • (BottData.Y r.1 - 1))
        (1 + ((ramp (-r.2) : ℝ) : ℂ) • (BottData.Y' r.1 - 1)) = !![1, 0; 0, 0] := by
      rcases hs with h | h <;> rw [h]
      · simpa using clutch_one_one
      · simpa using clutch_inv (BottData.mul_Y' r.1) (BottData.Y'_mul r.1)
    have hK : clutchE p (fun _ => ramp (-r.2)) (BottData.Y r.1) (BottData.Y' r.1) = baseE := by
      rw [clutchE_split p hp, hc]
      show skron p (bottE0 ℂ) + skron (1 - p) (bottE0 ℂ) = baseE
      rw [← skron_add, add_sub_cancel]
      rfl
    simp only [step, hK, sub_self, mul_zero, zero_mul, add_zero]

end Split

end ExactPart

open ExactPart

universe v

theorem towerExact : TowerExact.{v} := by
  intro R _ _ ι _ _ ρ e sh hsh k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [tower, ih]
    simp only [hsh, zero_sub, sub_zero]
    exact step_eq _ (iterC ρ e k (pairLeft x)).property (coord ℂ (pairRight ρ x))

end Bost.Graph.Bott
