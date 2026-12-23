module

public import Bost.CoefficientAssembly.IteratedPairs
public import Bost.CoefficientAssembly.PositionedTransferStart
public import Bost.CoefficientAssembly.RelativeLocalization
public import Bost.CoefficientAssembly.PositionedPairBott

@[expose] public section

noncomputable section

open scoped Classical unitInterval Topology Topology.Homotopy
open Bost.Spec GenLoop

namespace Bost.CoefficientAssembly

open TopK GradedLoc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
  {G A ι : Type} [Group G] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} [Fintype ι] [DecidableEq ι] {j : ℤ} {a : ℕ}

variable (l : C((axis 𝕜 j (a + 1) → I), ι → Proper.Simplex G))

def iteratedPositions (n : ℕ) :
    C((axis 𝕜 j (a + n + 1) → I), Index 𝕜 ι n → Proper.Simplex G) :=
  ⟨fun x i => l (bottInput j a n x) (baseIndex n i), continuous_pi fun i =>
    ((continuous_apply (baseIndex n i)).comp l.continuous).comp (bottInput j a n).continuous⟩

omit [Fintype ι] [DecidableEq ι] in
theorem iteratedPositions_succ (n : ℕ) (x : axis 𝕜 j (a + (n + 1) + 1) → I) :
    iteratedPositions l (n + 1) x = fun i => iteratedPositions l n (pairLeft x) i.1 := rfl

theorem iteratedProduct_controlled (ρ : ℝ)
    (P : C((axis 𝕜 j (a + 1) → I), Idempotent (CrossedProduct α) ι))
    (hP : ∀ x, (P x).val ∈ crossedEndomorphisms α (l x)) (n : ℕ) :
    ∀ x, (iteratedProduct ρ P n x).val ∈ crossedEndomorphisms α (iteratedPositions l n x) := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    intro x
    exact positionedProductFamily_controlled ρ (iteratedPositions l n) (iteratedProduct ρ P n) ih x

variable (b : Proper.Simplex G) (ρ : ℝ) (hρ : 1 ≤ ρ)
  (P Q : C((axis 𝕜 j (a + 1) → I), Idempotent (CrossedProduct α) ι))
  (hP : ∀ x, (P x).val ∈ crossedEndomorphisms α (l x))
  (hQ : ∀ x, (Q x).val ∈ crossedEndomorphisms α (l x))
  (hPQ : ∀ x ∈ Cube.boundary (axis 𝕜 j (a + 1)), P x = Q x)

def positionedIteratedPair (n : ℕ) :
    CrossedCubes α b (Index 𝕜 ι n) (axis 𝕜 j (a + n + 1)) :=
  positionedPairCube b (iteratedPositions l n) (iteratedProduct ρ P n) (iteratedProduct ρ Q n)
    (iteratedProduct_controlled l ρ P hP n) (iteratedProduct_controlled l ρ Q hQ n)
    (iteratedProduct_agree ρ hρ P Q hPQ n)

theorem positionedIteratedPair_zero :
    positionedIteratedPair l b ρ hρ P Q hP hQ hPQ 0 = positionedPairCube b l P Q hP hQ hPQ :=
  GenLoop.ext _ _ fun _ => rfl

theorem positionedIteratedPair_succ (n : ℕ) :
    positionedIteratedPair l b ρ hρ P Q hP hQ hPQ (n + 1) =
      positionedPairProductCube b ρ hρ (iteratedPositions l n)
        (iteratedProduct ρ P n) (iteratedProduct ρ Q n)
        (iteratedProduct_controlled l ρ P hP n) (iteratedProduct_controlled l ρ Q hQ n)
        (iteratedProduct_agree ρ hρ P Q hPQ n) :=
  GenLoop.ext _ _ fun _ => rfl

theorem crossedClassAt_positionedIteratedPair [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] (n : ℕ) :
    crossedClassAt (j := j) (a + n) (positionedIteratedPair l b ρ hρ P Q hP hQ hPQ n) =
      crossedClassAt a (positionedPairCube b l P Q hP hQ hPQ) := by
  induction n with
  | zero => simp only [Nat.add_zero, positionedIteratedPair_zero]
  | succ n ih =>
    rw [positionedIteratedPair_succ]
    exact (crossedClassAt_positionedPairProduct (j := j) (a + n) b ρ hρ (iteratedPositions l n)
      (iteratedProduct ρ P n) (iteratedProduct ρ Q n)
      (iteratedProduct_controlled l ρ P hP n) (iteratedProduct_controlled l ρ Q hQ n)
      (iteratedProduct_agree ρ hρ P Q hPQ n)).trans ih

omit [BottData 𝕜] in
private theorem positionedAt_eq_of_pair
    {κ N : Type} [Fintype κ] [DecidableEq κ]
    (W : CubePairPath (CrossedProduct α) κ N) (b : Proper.Simplex G)
    (l₁ l₂ : C((N → I), κ → Proper.Simplex G))
    (h₁ : ∀ t x, (W.pos (t, x)).val ∈ crossedEndomorphisms α (l₁ x))
    (h₂ : ∀ t x, (W.neg (t, x)).val ∈ crossedEndomorphisms α (l₁ x))
    (P Q : C((N → I), Idempotent (CrossedProduct α) κ))
    (hP : ∀ x, (P x).val ∈ crossedEndomorphisms α (l₂ x))
    (hQ : ∀ x, (Q x).val ∈ crossedEndomorphisms α (l₂ x))
    (hPQ : ∀ x ∈ Cube.boundary N, P x = Q x) (t : I)
    (hl : ∀ x, l₁ x = l₂ x)
    (hp : ∀ x, (W.pos (t, x)).val = (P x).val)
    (hq : ∀ x, (W.neg (t, x)).val = (Q x).val) :
    W.positionedAt b l₁ h₁ h₂ t = positionedPairCube b l₂ P Q hP hQ hPQ := by
  apply GenLoop.ext
  intro x
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  refine Prod.ext (congrArg (fun ys => Sum.elim ys ys) (hl x)) (Subtype.ext ?_)
  change difference (W.pos (t, x)).val (W.neg (t, x)).val = difference (P x).val (Q x).val
  rw [hp, hq]

section Localization

variable [NormOneClass A]
  {Z : Type*} [TopologicalSpace Z] {m : ℕ} {z : ι → EFin G}
  {q p : Z → Matrix ι ι (CrossedProduct α)} (h : CrossedLocalization α m z q p)
  (z₀ : Z) (s : C((axis 𝕜 j (a + 1) → I), Z))
  (eP : ∀ x, q (s x) = (P x).val) (eQ : ∀ x, q z₀ = (Q x).val)
  (hl : ∀ x ∈ Cube.boundary (axis 𝕜 j (a + m + 1 + 1)),
    (q (s (bottInput j a (m + 1) x)) = q z₀ ∧ p (s (bottInput j a (m + 1) x)) = p z₀) ∨
      ∃ k, 34 ≤ ‖bottParameters j a (m + 1) ρ x k‖)
  (hid : ∀ x, q x * q x = q x)

include eP hP in
omit [NormOneClass A] in
theorem localizedControl_pos (x : axis 𝕜 j (a + m + 1 + 1) → I) :
    q (s (bottInput j a (m + 1) x)) ∈ crossedEndomorphisms α (l (bottInput j a (m + 1) x)) := by
  rw [eP]
  exact hP _

include eQ hQ in
omit [NormOneClass A] [TopologicalSpace Z] in
theorem localizedControl_neg (x : axis 𝕜 j (a + m + 1 + 1) → I) :
    q z₀ ∈ crossedEndomorphisms α (l (bottInput j a (m + 1) x)) := by
  rw [eQ (bottInput j a (m + 1) x)]
  exact hQ _

include h eP in
private theorem localizedStart_pos_eq (x : axis 𝕜 j (a + m + 1 + 1) → I) :
    crossedMoveWindows α z (q (s (bottInput j a (m + 1) x))) 0 (bottParameters j a (m + 1) ρ x) =
      (iteratedProduct ρ P (m + 1) x).val := by
  rw [h.start, iteratedProduct_crossed, eP]

include h eQ in
private theorem localizedStart_neg_eq (x : axis 𝕜 j (a + m + 1 + 1) → I) :
    crossedMoveWindows α z (q z₀) 0 (bottParameters j a (m + 1) ρ x) =
      (iteratedProduct ρ Q (m + 1) x).val := by
  rw [h.start, iteratedProduct_crossed, eQ (bottInput j a (m + 1) x)]

theorem localizedRelativeStart_eq_positionedIteratedPair :
    LocalizedCube.relativeStart h b z₀ (s.comp (bottInput j a (m + 1)))
      (bottParameters j a (m + 1) ρ) hl (l.comp (bottInput j a (m + 1)))
      (localizedControl_pos l P hP s eP) (localizedControl_neg l Q hQ z₀ eQ) hid =
      positionedIteratedPair l b ρ hρ P Q hP hQ hPQ (m + 1) := by
  unfold LocalizedCube.relativeStart positionedIteratedPair
  refine positionedAt_eq_of_pair _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) ?_ ?_
  · exact localizedStart_pos_eq ρ P h s eP
  · exact localizedStart_neg_eq ρ Q h z₀ eQ

include hρ in
theorem crossedClassAt_localizedRelativeStart [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] :
    crossedClassAt (j := j) (a + (m + 1))
      (LocalizedCube.relativeStart h b z₀ (s.comp (bottInput j a (m + 1)))
        (bottParameters j a (m + 1) ρ) hl (l.comp (bottInput j a (m + 1)))
        (localizedControl_pos l P hP s eP) (localizedControl_neg l Q hQ z₀ eQ) hid) =
      crossedClassAt a (positionedPairCube b l P Q hP hQ hPQ) := by
  rw [localizedRelativeStart_eq_positionedIteratedPair l b ρ hρ P Q hP hQ hPQ h z₀ s eP eQ hl hid]
  exact crossedClassAt_positionedIteratedPair l b ρ hρ P Q hP hQ hPQ (m + 1)

end Localization

end Bost.CoefficientAssembly
