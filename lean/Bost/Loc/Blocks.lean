module

public import Bost.Loc.Surj

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

def Blocks (f : ι ⊕ κ ≃ ρ) (a : Mat 𝕜 G ι) (b : Mat 𝕜 G κ) (c : Mat 𝕜 G ρ) : Prop :=
  c.submatrix f f = Matrix.fromBlocks a 0 0 b

def plusIdx (f : ι ⊕ κ ≃ ρ) (τ : Type) : (ι × τ) ⊕ (κ × τ) ≃ ρ × τ :=
  (Equiv.sumProdDistrib ι κ τ).symm.trans (f.prodCongr (Equiv.refl _))

namespace Blocks
variable {f : ι ⊕ κ ≃ ρ} {a a' : Mat 𝕜 G ι} {b b' : Mat 𝕜 G κ} {c c' : Mat 𝕜 G ρ}

omit [BottData 𝕜] [Fintype κ] [Fintype ρ] [Fintype ι] in
theorem one (f : ι ⊕ κ ≃ ρ) : Blocks f (1 : Mat 𝕜 G ι) 1 1 := by
  rw [Blocks, Matrix.submatrix_one_equiv, Matrix.fromBlocks_one]

omit [BottData 𝕜] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] in
theorem add (h : Blocks f a b c) (h' : Blocks f a' b' c') :
    Blocks f (a + a') (b + b') (c + c') := by
  unfold Blocks at *
  change c.submatrix f f + c'.submatrix f f = _
  rw [h, h']
  simp [Matrix.fromBlocks_add]

omit [BottData 𝕜] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] in
theorem sub (h : Blocks f a b c) (h' : Blocks f a' b' c') :
    Blocks f (a - a') (b - b') (c - c') := by
  unfold Blocks at *
  change c.submatrix f f - c'.submatrix f f = _
  rw [h, h']
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp

omit [BottData 𝕜] [DecidableEq κ] [DecidableEq ρ] [DecidableEq ι] in
theorem mul (h : Blocks f a b c) (h' : Blocks f a' b' c') :
    Blocks f (a * a') (b * b') (c * c') := by
  unfold Blocks at *
  rw [← Matrix.submatrix_mul_equiv _ _ _ f, h, h']
  simp [Matrix.fromBlocks_multiply]

omit [BottData 𝕜] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] in
theorem tensor (h : Blocks f a b c) {τ : Type} (u : Matrix τ τ 𝕜) :
    Blocks (plusIdx f τ) (skron a u) (skron b u) (skron c u) := by
  have h' (i j) : c (f i) (f j) = Matrix.fromBlocks a 0 0 b i j := congrFun (congrFun h i) j
  apply Matrix.ext
  rintro (i|i) (j|j) <;>
    simp [plusIdx, Equiv.sumProdDistrib, skron_apply, h']

omit [BottData 𝕜] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] in
theorem scale (h : Blocks f a b c) (x : ι → ℝ) (y : κ → ℝ) (z : ρ → ℝ)
    (hx : ∀ i, z (f (.inl i)) = x i) (hy : ∀ i, z (f (.inr i)) = y i) :
    Blocks f (dmul x a) (dmul y b) (dmul z c) := by
  have h' (i j) : c (f i) (f j) = Matrix.fromBlocks a 0 0 b i j := congrFun (congrFun h i) j
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [dmul, h', hx, hy]

omit [BottData 𝕜] in
theorem product (h : Blocks f a b c) {τ : Type} [Fintype τ] [DecidableEq τ]
    (l : List (Matrix τ τ 𝕜 × Matrix τ τ 𝕜)) :
    Blocks (plusIdx f τ) (prodF a l) (prodF b l) (prodF c l) := by
  induction l with
  | nil => exact one _
  | cons s l ih =>
    simp only [prodF_cons]
    exact (((one f).tensor s.1).add (h.tensor s.2)).mul ih

omit [BottData 𝕜] in
theorem fix (h : Blocks f a b c) (ha : 4 * ‖a - a * a‖ < 1)
    (hb : 4 * ‖b - b * b‖ < 1) (hc : 4 * ‖c - c * c‖ < 1) :
    Blocks f (idemFix a) (idemFix b) (idemFix c) := by
  change Matrix.reindex f.symm f.symm (idemFix c) = _
  rw [← idemFix_reindex _ hc, ← idemFix_fromBlocks ha hb]
  exact congrArg idemFix h

theorem approx (h : Blocks f a b c) (m n : ℕ) (L : ℝ) (r : BR 𝕜)
    (x : ι → EFin G) (y : κ → EFin G) (z : ρ → EFin G)
    (hx : ∀ i, z (f (.inl i)) = x i) (hy : ∀ i, z (f (.inr i)) = y i) :
    Blocks (plusIdx f (BI 𝕜)) (approxStep m n L x a r) (approxStep m n L y b r)
      (approxStep m n L z c r) := by
  let w := χ (G := G) m L (fun _ => r.2) n
  have hh := (h.scale (w ∘ x) (w ∘ y) (w ∘ z) (fun i => congrArg w (hx i))
    (fun i => congrArg w (hy i))).product (clList (BottData.Y r.1 - 1) (BottData.Y' r.1 - 1))
  have hd : Blocks (plusIdx f (BI 𝕜)) (refMat ι G 𝕜 (BottData.c 𝕜))
      (refMat κ G 𝕜 (BottData.c 𝕜)) (refMat ρ G 𝕜 (BottData.c 𝕜)) := (one f).tensor _
  let v := outside (G := G) m L (fun _ => r.2) n
  exact hh.sub ((hh.sub hd).scale (fun i => v (x i.1)) (fun i => v (y i.1))
    (fun i => v (z i.1)) (fun i => congrArg v (hx i.1)) (fun i => congrArg v (hy i.1)))

end Blocks
end Bost.Loc
