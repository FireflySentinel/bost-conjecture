import Bost.OrHom.Rotation
import Bost.Spec.Permute

/-! # Stabilized invariance under a change of coordinates -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}

namespace Rotation

variable (r : Rename 𝕜 G ι κ)

def extend : Rename 𝕜 G (κ ⊕ ι) (κ ⊕ κ) where
  e := (onRight r.e.symm).symm
  base_eq := by
    have h : reorder r.e.symm (origin 𝕜 G Pt κ) = origin _ _ _ _ :=
      Subtype.ext (Prod.ext rfl (Matrix.ext fun i j => (r.base_eq i j).symm))
    have hh : reorder (onRight r.e.symm) (origin 𝕜 G Pt (κ ⊕ κ)) = origin _ _ _ _ := by
      rw [← block_base (ι:=κ) (κ:=κ),reorder_block,h,block_base]
    exact fun i j => (congrArg (fun y => y.val.2 i j) hh).symm

omit [BottData 𝕜] [Nonempty X] [TopologicalSpace X] in
theorem extend_block (y z : Idems 𝕜 G X κ) :
    (extend r).apply (block y z) = block y (r.apply z) :=
  reorder_block r.e.symm y z

omit [BottData 𝕜] [Nonempty X] [TopologicalSpace X] in
theorem apply_idle (x : X) : r.apply (idle 𝕜 G κ x) = idle _ _ _ x :=
  Subtype.ext (Prod.ext rfl (Matrix.ext fun i j => (r.base_eq i j).symm))

omit [TopologicalSpace X] [Nonempty X] in
theorem extend_padR (x : Coend 𝕜 G X κ) :
    (changeIndex (extend r)).act ((padR 𝕜 G κ κ).act x) = (padR 𝕜 G κ ι).act x := by
  obtain ⟨T,v,p,rfl⟩ := cell_eq x
  induction p using Quotient.inductionOn with
  | _ y =>
    let t := Classical.arbitrary T.T
    change cell v (reduce ((extend r).apply (block y (idle 𝕜 G κ t)))) =
      cell v (reduce (block y (idle 𝕜 G ι t)))
    rw [extend_block,apply_idle]

omit [TopologicalSpace X] [Nonempty X] in
theorem extend_padL (x : Coend 𝕜 G X κ) :
    (changeIndex (extend r)).act ((padL 𝕜 G κ κ).act x) =
      (padL 𝕜 G ι κ).act ((changeIndex r).act x) := by
  obtain ⟨T,v,p,rfl⟩ := cell_eq x
  induction p using Quotient.inductionOn with
  | _ y =>
    let t := Classical.arbitrary T.T
    exact congrArg (fun z => cell v (reduce z)) (extend_block r (idle 𝕜 G κ t) y)

end Rotation

omit [Fintype N] in
/-- After adjoining one reference block, the two representatives are based
homotopic on the coend itself. The rotation is natural in the orbit. -/
theorem rename_homotopy (r : Rename 𝕜 G ι κ) (p : OrbitLoop 𝕜 G X κ N) :
    cls (left κ (rename r p)) = cls (right ι p) := by
  have h : cls (rename (Rotation.extend r) (right κ p)) =
      cls (rename (Rotation.extend r) (left κ p)) :=
    Quotient.sound (post_congr _ _ _ (Rotation.interchange p))
  have e : rename (Rotation.extend r) (right κ p) = right ι p :=
    GenLoop.ext _ _ fun x => Rotation.extend_padR r (p x)
  have f : rename (Rotation.extend r) (left κ p) = left κ (rename r p) :=
    GenLoop.ext _ _ fun x => Rotation.extend_padL r (p x)
  rw [e,f] at h
  exact h.symm

end Bost.OrHom
