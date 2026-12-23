module

public import Bost.CoefficientAssembly.CrossedLocalizedCube
public import Bost.CoefficientAssembly.BottCoordinates

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Bost.Spec GenLoop

namespace Bost.CoefficientAssembly

open TopK GradedLoc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
  {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
  {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℤ} {a : ℕ}

def iteratedProduct (ρ : ℝ) (p : C((axis 𝕜 j (a + 1) → I), Idempotent R ι)) :
    ∀ n, C((axis 𝕜 j (a + n + 1) → I), Idempotent R (Index 𝕜 ι n))
  | 0 => p
  | n + 1 =>
    ⟨fun x => pairProduct (pairRight ρ x) (iteratedProduct ρ p n (pairLeft x)),
      continuous_pairProduct (continuous_pairRight ρ)
        ((iteratedProduct ρ p n).continuous.comp continuous_pairLeft)⟩

theorem iteratedProduct_agree (ρ : ℝ) (hρ : 1 ≤ ρ)
    (p q : C((axis 𝕜 j (a + 1) → I), Idempotent R ι))
    (h : ∀ x ∈ Cube.boundary _, p x = q x) (n : ℕ) :
    ∀ x ∈ Cube.boundary _, iteratedProduct ρ p n x = iteratedProduct ρ q n x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro x ⟨i, hi⟩
    change pairProduct (pairRight ρ x) (iteratedProduct ρ p n (pairLeft x)) =
      pairProduct (pairRight ρ x) (iteratedProduct ρ q n (pairLeft x))
    cases i with
    | inl i => rw [ih _ ⟨i, hi⟩]
    | inr i => exact pairProduct_outer (hρ.trans (expand_boundary (by linarith) ⟨i, hi⟩)) _ _

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem classAt_iteratedProduct (ρ : ℝ) (hρ : 1 ≤ ρ)
    (p q : C((axis 𝕜 j (a + 1) → I), Idempotent R ι))
    (h : ∀ x ∈ Cube.boundary _, p x = q x) (n : ℕ) :
    classAt (j := j) (a + n) (TopK.pairDifferenceCube (iteratedProduct ρ p n)
      (iteratedProduct ρ q n) (iteratedProduct_agree ρ hρ p q h n)) =
      classAt a (TopK.pairDifferenceCube p q h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (classAt_pairProduct (j := j) (a + n) ρ hρ
      (iteratedProduct ρ p n) (iteratedProduct ρ q n)
      (iteratedProduct_agree ρ hρ p q h n)).trans ih

section Crossed

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A}

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem iteratedProduct_crossed (ρ : ℝ)
    (p : C((axis 𝕜 j (a + 1) → I), Idempotent (CrossedProduct α) ι))
    (n : ℕ) (x : axis 𝕜 j (a + n + 1) → I) :
    (iteratedProduct ρ p n x).val =
      crossedBottIter α (p (bottInput j a n x)).val n (bottParameters j a n ρ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : (fun k : Fin n => bottParameters j a (n+1) ρ x k.castSucc) =
        bottParameters j a n ρ (pairLeft x) := funext (bottParameters_castSucc j a n ρ x)
    change (pairProduct (pairRight ρ x) (iteratedProduct ρ p n (pairLeft x))).val = _
    rw [crossedBottIter, bottInput_succ, bottParameters_last, hprev]
    change skron (iteratedProduct ρ p n (pairLeft x)).val
        (bottE 𝕜 (coord 𝕜 (pairRight ρ x))) +
      skron (1 - (iteratedProduct ρ p n (pairLeft x)).val) (bottE0 𝕜) = _
    rw [ih]
    rfl

variable [NormOneClass A] {m : ℕ} {z : ι → EFin G}
  {q p : (axis 𝕜 j (a + 1) → I) → Matrix ι ι (CrossedProduct α)}

theorem localizedPair_mem_range (h : CrossedLocalization α m z q p)
    (hz : ∀ i, (z i).val.support.ncard ≤ m)
    (q₀ : axis 𝕜 j (a + 1) → I) (hq : Continuous q) (hid : ∀ x, q x * q x = q x)
    (hb : ∀ x ∈ Cube.boundary (axis 𝕜 j (a + 1)), q x = q q₀)
    (hp : ∀ x ∈ Cube.boundary (axis 𝕜 j (a + 1)), p x = p q₀) :
    classAt (j := j) a (TopK.pairDifferenceCube
      (⟨fun x => ⟨q x, hid x⟩, hq.subtype_mk _⟩)
      (ContinuousMap.const _ ⟨q q₀, hid q₀⟩) (fun x hx => Subtype.ext (hb x hx))) ∈
      Set.range (crossedAssembly α j) := by
  let b := (Proper.center (⊥ : Subgroup G)).val
  let ρ : ℝ := 34
  let U := bottInput (𝕜 := 𝕜) j a (m + 1)
  let P := bottParameters (𝕜 := 𝕜) j a (m + 1) ρ
  let Q : C((axis 𝕜 j (a+1) → I), Idempotent (CrossedProduct α) ι) :=
    ⟨fun x => ⟨q x, hid x⟩, hq.subtype_mk _⟩
  let Q₀ : C((axis 𝕜 j (a+1) → I), Idempotent (CrossedProduct α) ι) :=
    ContinuousMap.const _ ⟨q q₀, hid q₀⟩
  have hQ : ∀ x ∈ Cube.boundary _, Q x = Q₀ x := fun x hx => Subtype.ext (hb x hx)
  let S := TopK.pairDifferenceCube (iteratedProduct ρ Q (m + 1))
    (iteratedProduct ρ Q₀ (m + 1)) (iteratedProduct_agree ρ (by norm_num [ρ]) Q Q₀ hQ (m + 1))
  have hU : ∀ x ∈ Cube.boundary _, (q (U x) = q q₀ ∧ p (U x) = p q₀) ∨ ∃ k, 34 ≤ ‖P x k‖ := by
    intro x hx
    rcases bottParameters_boundary j a (m + 1) (ρ := ρ) (by norm_num [ρ]) hx with he | he
    · exact Or.inl ⟨hb _ he, hp _ he⟩
    · exact Or.inr he
  have hS : S = LocalizedCube.iteratedBott h q₀ U P hU hid := by
    apply GenLoop.ext
    intro x
    apply Subtype.ext
    change difference (iteratedProduct ρ Q (m + 1) x).val
      (iteratedProduct ρ Q₀ (m + 1) x).val =
      (LocalizedCube.iteratedBott h q₀ U P hU hid x).val
    rw [LocalizedCube.iteratedBott_apply, iteratedProduct_crossed, iteratedProduct_crossed]
    rfl
  let C := LocalizedCube.positioned h b q₀ U P hU hz
  have hc := TopK.classAt_hom (j := j) (a + (m + 1))
    (LocalizedCube.compare h b q₀ U P hU hz hid)
  have he := classAt_iteratedProduct (a := a) (j := j) ρ (by norm_num [ρ]) Q Q₀ hQ (m+1)
  change TopK.classAt (j := j) a (TopK.pairDifferenceCube Q Q₀ hQ) ∈ _
  rw [← he, show TopK.pairDifferenceCube (iteratedProduct ρ Q (m + 1))
    (iteratedProduct ρ Q₀ (m + 1)) _ = S from rfl, hS, hc]
  exact classAt_mem_range_crossedAssembly j (a + (m + 1)) C

end Crossed
end Bost.CoefficientAssembly
