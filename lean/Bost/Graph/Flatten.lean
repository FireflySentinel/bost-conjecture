module

public import Bost.TopK.MatrixFlatten
public import Bost.Analytic.RelativeRepresentatives

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy Matrix.Norms.Operator
open Matrix Bost.TopK Bost.Spec Bost.Analytic

namespace Bost.Graph

section Rings

variable {A : Type*} [Ring A] {κ : Type} [Fintype κ] [DecidableEq κ]

def flatEquiv {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    (e₁ : Y × κ ≃ Z) : Matrix Y Y (Matrix κ κ A) ≃+* Matrix Z Z A :=
  (Matrix.compRingEquiv Y κ A).trans (Matrix.reindexRingEquiv A e₁)

omit [DecidableEq κ] in
theorem flatEquiv_apply {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    (e₁ : Y × κ ≃ Z) (M : Matrix Y Y (Matrix κ κ A)) (z z' : Z) :
    flatEquiv e₁ M z z' = M (e₁.symm z).1 (e₁.symm z').1 (e₁.symm z).2 (e₁.symm z').2 := rfl

def sumFlat {Y Z : Type} (e₁ : Y × κ ≃ Z) : (Y ⊕ Y) × κ ≃ Z ⊕ Z :=
  (Equiv.sumProdDistrib Y Y κ).trans (Equiv.sumCongr e₁ e₁)

omit [DecidableEq κ] in
theorem flatEquiv_fromBlocks {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y]
    [DecidableEq Z] (e₁ : Y × κ ≃ Z) (a b c d : Matrix Y Y (Matrix κ κ A)) :
    flatEquiv (sumFlat e₁) (fromBlocks a b c d) =
      fromBlocks (flatEquiv e₁ a) (flatEquiv e₁ b) (flatEquiv e₁ c) (flatEquiv e₁ d) := by
  ext (z | z) (z' | z') <;> rfl

theorem flatEquiv_turn {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y]
    [DecidableEq Z] (e₁ : Y × κ ≃ Z) (x : Matrix Y Y (Matrix κ κ A)) :
    flatEquiv (sumFlat e₁) (turn x) = turn (flatEquiv e₁ x) := by
  simp only [turn, upper, lower, map_mul, flatEquiv_fromBlocks, map_one, map_zero, map_neg]

theorem flatEquiv_difference {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y]
    [DecidableEq Z] (e₁ : Y × κ ≃ Z) (p q : Matrix Y Y (Matrix κ κ A)) :
    flatEquiv (sumFlat e₁) (difference p q) = difference (flatEquiv e₁ p) (flatEquiv e₁ q) := by
  simp only [difference, map_mul, flatEquiv_turn, flatEquiv_fromBlocks, map_zero, map_neg,
    map_sub, map_one]

omit [DecidableEq κ] in
theorem flatEquiv_submatrix {Y Z W : Type} [Fintype Y] [Fintype Z] [Fintype W] [DecidableEq Y]
    [DecidableEq Z] [DecidableEq W] (e₁ : Y × κ ≃ Z) (e₂ : Z ≃ W) (M : Matrix Y Y (Matrix κ κ A)) :
    (flatEquiv e₁ M).submatrix e₂.symm e₂.symm = flatEquiv (e₁.trans e₂) M :=
  Matrix.ext fun _ _ => rfl

def kronFlat {X W β : Type} (e₂ : X × κ ≃ W) : (X × β) × κ ≃ W × β :=
  (Equiv.prodAssoc X β κ).trans ((Equiv.prodCongr (Equiv.refl X) (Equiv.prodComm β κ)).trans
    ((Equiv.prodAssoc X κ β).symm.trans (Equiv.prodCongr e₂ (Equiv.refl β))))

theorem flatEquiv_skron {𝕜 : Type*} [Field 𝕜] [Algebra 𝕜 A] {X W β : Type} [Fintype X]
    [Fintype W] [Fintype β] [DecidableEq X] [DecidableEq W] [DecidableEq β] (e₂ : X × κ ≃ W)
    (p : Matrix X X (Matrix κ κ A)) (e : Matrix β β 𝕜) :
    flatEquiv (kronFlat e₂) (skron p e) = skron (flatEquiv e₂ p) e := by
  ext ⟨w, b⟩ ⟨w', b'⟩
  rfl

end Rings

section Proj

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
  {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem flattenProj_val (p : Proj (Matrix κ κ A) ι) :
    (flattenProj p).val = flatEquiv (sumProduct ι κ) p.val := rfl

def nextFlat (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (ι κ : Type) : Next 𝕜 ι × κ ≃ Next 𝕜 (ι × κ) :=
  kronFlat (sumProduct ι κ)

theorem flatEquiv_product (v : Euclid (B 𝕜)) (p : Proj (Matrix κ κ A) ι) :
    flatEquiv (nextFlat 𝕜 ι κ) (product v p) = product v (flattenProj p) := by
  rw [product, map_add, nextFlat, flatEquiv_skron, flatEquiv_skron, map_sub, map_one]
  rfl

theorem relabel_flattenProj_bott (v : Euclid (B 𝕜)) (p : Proj (Matrix κ κ A) ι) :
    relabel (A := A) (nextFlat 𝕜 ι κ)
      (flattenProj (A := A) (κ := κ) (ι := Next 𝕜 ι) (bott (𝕜 := 𝕜) v p)) =
      bott (𝕜 := 𝕜) v (flattenProj p) := by
  apply Subtype.ext
  have h : (relabel (A := A) (nextFlat 𝕜 ι κ)
      (flattenProj (A := A) (κ := κ) (ι := Next 𝕜 ι) (bott (𝕜 := 𝕜) v p))).val =
      flatEquiv (sumFlat (nextFlat 𝕜 ι κ)) (bott (𝕜 := 𝕜) v p).val :=
    flatEquiv_submatrix (sumProduct (Next 𝕜 ι) κ) (Equiv.sumCongr (nextFlat 𝕜 ι κ) (nextFlat 𝕜 ι κ))
      (bott (𝕜 := 𝕜) v p).val
  rw [h]
  change flatEquiv (sumFlat (nextFlat 𝕜 ι κ)) (difference (product v p)
      (product v (reference (Matrix κ κ A) ι))) = difference (product v (flattenProj p))
      (product v (reference A (ι × κ)))
  exact (flatEquiv_difference (A := A) _ _ _).trans (congrArg₂ (fun x y => difference x y)
    (flatEquiv_product v p) ((flatEquiv_product v (reference (Matrix κ κ A) ι)).trans
      (congrArg (product v) flattenProj_reference)))

omit [DecidableEq ι] in
theorem flattenProj_place {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    (e : ι ⊕ α ≃ τ) (p : Proj (Matrix κ κ A) ι) :
    flattenProj (relabel e (blockSum p (reference (Matrix κ κ A) α))) =
      relabel ((Equiv.sumProdDistrib ι α κ).symm.trans (Equiv.prodCongr e (Equiv.refl κ)))
        (blockSum (flattenProj p) (reference A (α × κ))) := by
  have hb : flattenProj (blockSum p (reference (Matrix κ κ A) α)) =
      relabel (Equiv.sumProdDistrib ι α κ).symm (blockSum (flattenProj p) (reference A (α × κ))) := by
    rw [← flattenProj_reference, ← flattenProj_blockSum, relabel_trans, Equiv.self_trans_symm,
      relabel_refl]
  rw [flattenProj_relabel, hb, relabel_trans]

end Proj

section Cubes

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
  {κ : Type} [Fintype κ] [DecidableEq κ] {N : Type}

theorem flattenCube_place {ι α τ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Fintype τ] [DecidableEq τ] (e : ι ⊕ α ≃ τ) (p : Cubes (Matrix κ κ A) ι N) :
    flattenCube (Cubes.place e p) =
      Cubes.place ((Equiv.sumProdDistrib ι α κ).symm.trans (Equiv.prodCongr e (Equiv.refl κ)))
        (flattenCube p) :=
  GenLoop.ext _ _ fun x => flattenProj_place e (p x)

theorem flattenCube_susp {ι : Type} [Fintype ι] [DecidableEq ι] (p : Cubes (Matrix κ κ A) ι N) :
    Cubes.inCoords (nextFlat 𝕜 ι κ) (flattenCube (Cubes.susp (𝕜 := 𝕜) p)) =
      Cubes.susp (flattenCube p) :=
  GenLoop.ext _ _ fun x => relabel_flattenProj_bott (𝕜 := 𝕜) (expand 1 (fun i : B 𝕜 => x (.inr i)))
    (p (fun i => x (.inl i)))

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] {j : ℤ}

theorem classAt_inCoords {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (a : ℕ) (e : ι ≃ τ) (p : Cubes A ι (axis 𝕜 j (a + 1))) :
    classAt a (Cubes.inCoords e p) = classAt a p := by
  have h : Cubes.inCoords e p = Cubes.place ((Equiv.sumEmpty ι Empty).trans e) p := by
    rw [Cubes.place, ← Cubes.inCoords_trans]
    congr 1
    exact (Cubes.place_empty p).symm
  rw [h, classAt_place]

theorem classAt_flattenCube_place {ι α τ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] [Fintype τ] [DecidableEq τ] (a : ℕ) (e : ι ⊕ α ≃ τ)
    (p : Cubes (Matrix κ κ A) ι (axis 𝕜 j (a + 1))) :
    classAt a (flattenCube (Cubes.place e p)) = classAt a (flattenCube p) := by
  rw [flattenCube_place, classAt_place]

theorem classAt_flattenCube_susp {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℕ)
    (p : Cubes (Matrix κ κ A) ι (axis 𝕜 j (a + 1))) :
    classAt (𝕜 := 𝕜) (j := j) (a + 1) (flattenCube (Cubes.susp (𝕜 := 𝕜) p)) =
      classAt a (flattenCube p) :=
  calc classAt (𝕜 := 𝕜) (j := j) (a + 1) (flattenCube (Cubes.susp (𝕜 := 𝕜) p))
      = classAt (𝕜 := 𝕜) (j := j) (a + 1)
          (Cubes.inCoords (nextFlat 𝕜 ι κ) (flattenCube (Cubes.susp (𝕜 := 𝕜) p))) :=
        (classAt_inCoords (𝕜 := 𝕜) (j := j) (a + 1) (nextFlat 𝕜 ι κ) _).symm
    _ = classAt (𝕜 := 𝕜) (j := j) (a + 1) (Cubes.susp (𝕜 := 𝕜) (flattenCube p)) :=
        congrArg _ (flattenCube_susp p)
    _ = classAt a (flattenCube p) := classAt_susp a _

theorem classAt_flattenCube_advance {a : ℕ} (p : Family 𝕜 (Matrix κ κ A) j a) :
    classAt (a + 1) (flattenCube (advance p)) = classAt a (flattenCube p) := by
  have h : advance p = Cubes.place (Equiv.refl _) (Cubes.susp (𝕜 := 𝕜) p) :=
    (Cubes.advance_eq p).trans (Cubes.inCoords_refl _).symm
  rw [h]
  exact (classAt_flattenCube_place (𝕜 := 𝕜) (j := j) (a + 1) (Equiv.refl _)
    (Cubes.susp (𝕜 := 𝕜) p)).trans (classAt_flattenCube_susp a p)

theorem classAt_flattenCube_later {a b : ℕ} (h : a ≤ b) (p : Family 𝕜 (Matrix κ κ A) j a) :
    classAt b (flattenCube (laterFamily h p)) = classAt a (flattenCube p) := by
  induction b, h using Nat.le_induction with
  | base => rw [laterFamily_self]
  | succ b h ih => rw [laterFamily_succ h p, classAt_flattenCube_advance, ih]

theorem flattenCube_const {ι : Type} [Fintype ι] [DecidableEq ι] :
    flattenCube (GenLoop.const : Cubes (Matrix κ κ A) ι N) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => flattenProj_reference

theorem classAt_flattenCube_family {a : ℕ} (p : Family 𝕜 (Matrix κ κ A) j a)
    (hp : classOf p = 0) : classAt a (flattenCube p) = 0 := by
  obtain ⟨b, h, hb⟩ := laterFamily_null p hp
  rw [← classAt_flattenCube_later h, classAt_hom b (flattenCube_homotopic hb), flattenCube_const,
    classAt_const]

theorem classAt_flattenCube_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℕ)
    (p : Cubes (Matrix κ κ A) ι (axis 𝕜 j (a + 1))) (hp : classAt a p = 0) :
    classAt a (flattenCube p) = 0 := by
  refine size_induction j a (fun a {ι} _ _ p => classAt a p = 0 → classAt a (flattenCube p) = 0)
    ?_ ?_ p hp
  · intro a ι _ _ p hsize hp
    rw [classAt_now a p hsize] at hp
    rw [← classAt_flattenCube_place a (Bost.Telescope.fit hsize) p]
    exact classAt_flattenCube_family _ hp
  · intro a ι _ _ p ih hp
    rw [← classAt_flattenCube_susp]
    exact ih ((classAt_susp a p).trans hp)

end Cubes

end Bost.Graph
