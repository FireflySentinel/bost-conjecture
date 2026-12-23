module

public import Bost.Graph.Bott.Defs

@[expose] public noncomputable section

namespace Bost.Graph.Bott

def LB (K : ℕ) : ℝ := 5 * ((K : ℝ) + 1)

def deltaB (K : ℕ) : ℝ := 1 / (8 * LB K * ((K : ℝ) + 1) * 6 ^ (K + 1))

def thetaB (K : ℕ) : ℝ := 1 / 2 + 3 / (4 * LB K)

def shT {X : Type*} (K : ℕ) {N : ℕ} (w : Fin N → EFin X) (t : ℝ) : ℕ → Fin N → ℝ :=
  fun k i => (1 - t) * (LB K * min (gap (w i) (k + 1)) 1)

theorem LB_ge (K : ℕ) : 5 ≤ LB K := by
  unfold LB
  have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  linarith

end Bost.Graph.Bott
