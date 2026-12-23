module

public import Bost.Graded.CrossedProduct

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Operator ENNReal unitInterval

namespace Bost.TransferData

open CrossedProduct

variable {G A ι : Type} [Group G] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Fintype ι] [DecidableEq ι] (α : IsometricAction ℝ G A) {L : WordLen G} {a M ε : ℝ}
  {N K : ℕ} (T : TransferData L a M N K ε)

def crossedFix (s : I) (p : Matrix ι ι (CrossedProduct α)) :
    Matrix (T.S × ι) (T.S × ι) (CrossedProduct α) :=
  idemFix (T.crossedEval α s p)

theorem crossedFix_start (p : Matrix ι ι (CrossedProduct α)) (hp : p * p = p) :
    T.crossedFix α 0 p = T.crossedEval α 0 p := by
  apply idemFix_of_idem
  let e : Matrix ι ι (CrossedProduct α) →+* Matrix ι ι (closedGrading α).diagonal :=
    (diagonalEquiv α).toRingEquiv.toRingHom.mapMatrix
  have hi : e p * e p = e p := by rw [← map_mul, hp]
  have h := T.gradedEval_start_idempotent (closedGrading α) (e p) hi
  let back : Matrix (T.S × ι) (T.S × ι) (closedGrading α).diagonal →+*
      Matrix (T.S × ι) (T.S × ι) (CrossedProduct α) :=
    (diagonalEquiv α).symm.toRingEquiv.toRingHom.mapMatrix
  change back (T.gradedEval (closedGrading α) 0 (e p)) * back (T.gradedEval (closedGrading α) 0 (e p)) =
    back (T.gradedEval (closedGrading α) 0 (e p))
  rw [← map_mul, h]

theorem crossedEval_small (h1 : ‖(1 : A)‖ ≤ 1) (s : I) (p : Matrix ι ι (CrossedProduct α))
    (hp : p * p = p)
    (hm : ∑' g, ‖p.map (fun x => x g)‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hK : 4 * (T.Λ ^ K)⁻¹ < 1) :
    4 * ‖T.crossedEval α s p - T.crossedEval α s p * T.crossedEval α s p‖ < 1 := by
  rw [norm_sub_rev]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (T.crossedEval_bounds α h1 s p hp hm).2
    (by positivity)) hK

theorem crossedFix_idempotent (s : I) (p : Matrix ι ι (CrossedProduct α))
    (hs : 4 * ‖T.crossedEval α s p - T.crossedEval α s p * T.crossedEval α s p‖ < 1) :
    T.crossedFix α s p * T.crossedFix α s p = T.crossedFix α s p :=
  idemFix_mul_self hs

theorem continuous_crossedFix {Z : Type*} [TopologicalSpace Z] {s : Z → I}
    {p : Z → Matrix ι ι (CrossedProduct α)} (hs : Continuous s) (hp : Continuous p)
    (h1 : ‖(1 : A)‖ ≤ 1) {b : G → ℝ≥0∞}
    (hA : ∑' g, b g * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hd : ∀ x g, ‖(p x).map (fun y => y g)‖ₑ ≤ b g) (hi : ∀ x, p x * p x = p x)
    (hK : 4 * (T.Λ ^ K)⁻¹ < 1) :
    Continuous fun x => T.crossedFix α (s x) (p x) :=
  continuous_idemFix_comp (T.continuous_crossedEval α hs hp h1 hA hd) fun x =>
    T.crossedEval_small α h1 (s x) (p x) (hi x)
      ((ENNReal.tsum_le_tsum fun g => mul_le_mul_left (hd x g) _).trans hA) hK

theorem crossedFix_ctrl (s : I) (p : Matrix ι ι (CrossedProduct α)) {X : Type*} [MulAction G X]
    {y : ι → X} (hp : ∀ i j g, p i j g ≠ 0 → y i = g • y j)
    (hs : 4 * ‖T.crossedEval α s p - T.crossedEval α s p * T.crossedEval α s p‖ < 1)
    (i j : T.S × ι) (g : G) (hne : T.crossedFix α s p i j g ≠ 0) : y i.2 = g • y j.2 := by
  have hd : Ctrl (fun i : T.S × ι => y i.2)
      ((T.crossedEval α s p).map (diagonal (α := α))) := by
    intro u v h hn
    exact T.crossedEval_ctrl α s p hp u v h fun hz => hn (by
      simp only [Matrix.map_apply, diagonal_apply, hz, single_zero])
  have hc := hd.idemFix
  change Ctrl (fun u : T.S × ι => y u.2)
    (idemFix ((T.crossedEval α s p).map (diagonal (α := α)).toRingHom)) at hc
  rw [idemFix_map (diagonal (α := α)).toRingHom continuous_diagonal hs] at hc
  exact hc i j g fun hz => hne (by
    change diagonal (T.crossedFix α s p i j) g = 0 at hz
    have he := congrArg (fun q : CrossedProduct α => q g) hz
    simpa only [diagonal_apply, single_apply_self, CrossedProduct.zero_apply] using he)

end Bost.TransferData
