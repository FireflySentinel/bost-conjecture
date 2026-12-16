import Bost.Telescope.Reindex

/-! # Bott multiplication and block decompositions -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]

open Matrix Cyc

def pair (e : ι ≃ κ) := Equiv.sumCongr e e

def nextEquiv (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (e : ι ≃ κ) : Next 𝕜 ι ≃ Next 𝕜 κ :=
  (pair e).prodCongr (Equiv.refl _)

def distribute (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (ι κ : Type) :
    Next 𝕜 (ι ⊕ κ) ≃ Next 𝕜 ι ⊕ Next 𝕜 κ :=
  ((interleave ι κ).prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)

def product (p q : Mat 𝕜 G ι) (v : Euclid (B 𝕜)) :=
  double (bottMat p (coord 𝕜 v)) (bottMat q (coord 𝕜 v))

omit [TopologicalSpace X] [Nonempty X] in
theorem tensor_product (y : Idems 𝕜 G X ι) (v : Euclid (B 𝕜)) :
    tensor y v = product y.val.2 (base ι _) v :=
  conjugate_formula _ _ (bottMat_idem base_mul _)

omit [Fintype ι] [Fintype κ] in
theorem bott_change (e : ι ≃ κ) (p : Mat 𝕜 G κ) (r : BR 𝕜) :
    bottMat (p.submatrix e e) r =
      (bottMat p r).submatrix (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) :=
  Matrix.ext (bottMat_congr e e.injective (fun _ _ => rfl) r)

theorem product_change (e : ι ≃ κ) (p q : Mat 𝕜 G κ) (v : Euclid (B 𝕜)) :
    product (p.submatrix e e) (q.submatrix e e) v =
      (product p q v).submatrix (pair (e.prodCongr (Equiv.refl _)))
        (pair (e.prodCongr (Equiv.refl _))) := by
  unfold product
  rw [bott_change,bott_change,double_reindex]
  rfl

omit [Fintype ι] [Fintype κ] in
theorem bott_blocks (p : Mat 𝕜 G ι) (p' : Mat 𝕜 G κ) (r : BR 𝕜) :
    bottMat (fromBlocks p 0 0 p') r =
      (fromBlocks (bottMat p r) 0 0 (bottMat p' r)).submatrix
        (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) := by
  apply Matrix.ext
  intro i k
  let d := Equiv.sumProdDistrib ι κ (BI 𝕜)
  simpa only [d,Equiv.symm_apply_apply,Matrix.submatrix_apply] using bottMat_fromBlocks p p' r (d i) (d k)

theorem product_blocks (p q : Mat 𝕜 G ι) (p' q' : Mat 𝕜 G κ) (v : Euclid (B 𝕜)) :
    product (fromBlocks p 0 0 p') (fromBlocks q 0 0 q') v =
      ((fromBlocks (product p q v) 0 0 (product p' q' v)).submatrix
        (interleave _ _) (interleave _ _)).submatrix
          (pair (Equiv.sumProdDistrib _ _ _)) (pair (Equiv.sumProdDistrib _ _ _)) := by
  unfold product
  rw [bott_blocks,bott_blocks,double_reindex,double_blocks]
  rfl

omit [Nonempty X] in
theorem spin_change (v : Euclid (B 𝕜)) (e : ι ≃ κ) (p : Idems 𝕜 G X ι) :
    spin v (change e p) = change (nextEquiv 𝕜 e) (spin v p) := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    cases i <;> rfl
  · have hb : base κ (Ell1 G 𝕜) = (base ι _).submatrix (pair e.symm) (pair e.symm) :=
      Matrix.ext (coordinates 𝕜 G e).base_eq
    change tensor (change e p) v =
      (tensor p v).submatrix (pair (nextEquiv 𝕜 e).symm) (pair (nextEquiv 𝕜 e).symm)
    rw [tensor_product,tensor_product,hb]
    exact product_change (pair e.symm) p.val.2 (base ι _) v

omit [Nonempty X] in
theorem spin_sum (v : Euclid (B 𝕜)) (p : Idems 𝕜 G X ι) (q : Idems 𝕜 G X κ) :
    spin v (block p q) = change (distribute 𝕜 ι κ).symm (block (spin v p) (spin v q)) := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    rcases i with ⟨(i|i)|(i|i),b⟩|⟨(i|i)|(i|i),b⟩ <;> rfl
  · have hb : base (ι ⊕ κ) (Ell1 G 𝕜) =
        (fromBlocks (base ι _) 0 0 (base κ _)).submatrix (interleave ι κ) (interleave ι κ) :=
      congrArg (fun y => y.val.2) (block_base (G:=G) (𝕜:=𝕜) (X:=Pt) (ι:=ι) (κ:=κ)).symm
    let d := distribute 𝕜 ι κ
    change tensor (block p q) v =
      ((fromBlocks (tensor p v) 0 0 (tensor q v)).submatrix (interleave _ _) (interleave _ _)).submatrix
        (pair d) (pair d)
    rw [tensor_product,tensor_product,tensor_product,hb]
    change product ((fromBlocks p.val.2 0 0 q.val.2).submatrix (interleave ι κ) (interleave ι κ)) _ v = _
    rw [product_change,product_blocks]
    apply Matrix.ext
    rintro (i|i) (k|k) <;> rfl

omit [Nonempty X] in
theorem spin_idle (v : Euclid (B 𝕜)) (x : X) :
    spin v (idle 𝕜 G ι x) = idle 𝕜 G (Next 𝕜 ι) x :=
  Subtype.ext (Prod.ext rfl (congrArg (fun y => y.val.2)
    (structure_origin (G:=G) (X:=Pt) (ι:=ι) v)))

end Bost.Telescope
