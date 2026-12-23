module

public import Mathlib

@[expose] public section

open scoped BigOperators Matrix Kronecker unitInterval Topology

noncomputable section

namespace Bost

universe u v w

section Clutch

variable {S : Type*} [Ring S]

def wMat (a a' : S) : Matrix (Fin 2) (Fin 2) S :=
  !![1, a; 0, 1] * !![1, 0; -a', 1] * !![1, a; 0, 1] * !![0, -1; 1, 0]

def wInv (a a' : S) : Matrix (Fin 2) (Fin 2) S :=
  !![0, 1; -1, 0] * !![1, -a; 0, 1] * !![1, 0; a', 1] * !![1, -a; 0, 1]

def clutch (a a' : S) : Matrix (Fin 2) (Fin 2) S :=
  wMat a a' * !![1, 0; 0, 0] * wInv a a'

end Clutch

class BottData (𝕜 : Type) [RCLike 𝕜] where
  d : ℕ
  c : ℕ
  Y : (Fin d → ℝ) → Matrix (Fin c) (Fin c) 𝕜
  Y' : (Fin d → ℝ) → Matrix (Fin c) (Fin c) 𝕜
  cont_Y : Continuous Y
  cont_Y' : Continuous Y'
  mul_Y' : ∀ v, Y v * Y' v = 1
  Y'_mul : ∀ v, Y' v * Y v = 1
  one_of_large : ∀ v, 1 ≤ ‖v‖ → Y v = 1
  one_of_large' : ∀ v, 1 ≤ ‖v‖ → Y' v = 1

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]

abbrev bdim : ℕ := BottData.d 𝕜 + 1

abbrev BR : Type := (Fin (BottData.d 𝕜) → ℝ) × ℝ

abbrev BI : Type := Fin 2 × Fin (BottData.c 𝕜)

def ramp (x : ℝ) : ℝ := max 0 (min 1 (1 / 2 + x))

def bottE (r : BR 𝕜) : Matrix (BI 𝕜) (BI 𝕜) 𝕜 :=
  Matrix.comp _ _ _ _ _ (clutch (1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y r.1 - 1))
    (1 + ((ramp (-r.2) : ℝ) : 𝕜) • (BottData.Y' r.1 - 1)))

def bottE0 : Matrix (BI 𝕜) (BI 𝕜) 𝕜 := Matrix.comp _ _ _ _ _ !![1, 0; 0, 0]

section SKron

variable {𝕜 : Type*} [Field 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]

variable {ι κ : Type*}

def skron (p : Matrix ι ι A) (e : Matrix κ κ 𝕜) : Matrix (ι × κ) (ι × κ) A :=
  fun x y => e x.2 y.2 • p x.1 y.1

end SKron

end Bost
