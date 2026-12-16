import Bost.OrHom.Transform

/-! # Block inclusions, permutations and Bott suspension -/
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

/-- Block sum with the reference idempotent of index set `κ`. -/
def padR (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Transform 𝕜 G ι (ι ⊕ κ) where
  run T := extendRR κ (Classical.arbitrary T.T)
  natural a p := extendRR_map a.val a.property _ _ p
  based T p hp := by
    let t := Classical.arbitrary T.T
    rw [base_eq hp (show matrix (Coeff.baseR 𝕜 G t ι) = base ι _ from rfl),Coeff.right_base]
    rfl

def padL (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Transform 𝕜 G ι (κ ⊕ ι) where
  run T := extendLR κ (Classical.arbitrary T.T)
  natural a p := extendLR_map a.val a.property _ _ p
  based T p hp := by
    let t := Classical.arbitrary T.T
    rw [base_eq hp (show matrix (Coeff.baseR 𝕜 G t ι) = base ι _ from rfl),Coeff.left_base]
    rfl

def changeIndex (r : Rename 𝕜 G ι κ) : Transform 𝕜 G κ ι where
  run _ := r.actR
  natural a p := Rename.actR_map a.val a.property r p
  based T p hp := by
    induction p using Quotient.inductionOn with
    | _ p =>
      change p.val.2 = _ at hp
      change p.val.2.submatrix r.e r.e = _
      rw [hp]
      exact Matrix.ext fun i j => (r.base_eq i j).symm

/-- The product with the Bott class at the point `v`. -/
def beta (G : Type*) [Group G] (ι : Type) [Fintype ι] [DecidableEq ι] (v : Euclid (B 𝕜)) :
    Transform 𝕜 G ι (Next 𝕜 ι) where
  run _ := spinR v
  natural a p := spinR_map a.val a.property v p
  based T p hp := by
    let t := Classical.arbitrary T.T
    rw [base_eq hp (show matrix (Coeff.baseR 𝕜 G t ι) = base ι _ from rfl),Coeff.spin_base]
    rfl

omit [Nonempty X] in
theorem cont_padR : Continuous ((padR 𝕜 G ι κ).act (X:=X)) :=
  Transform.continuous _ fun _ => extendRR_cont _

omit [Nonempty X] in
theorem cont_padL : Continuous ((padL 𝕜 G ι κ).act (X:=X)) :=
  Transform.continuous _ fun _ => extendLR_cont _

omit [Nonempty X] [BottData 𝕜] in
theorem cont_change (r : Rename 𝕜 G ι κ) : Continuous ((changeIndex r).act (X:=X)) :=
  Transform.continuous _ fun _ => r.actR_cont

omit [Nonempty X] in
theorem cont_beta :
    Continuous fun z : Euclid (B 𝕜) × Coend 𝕜 G X ι => (beta G ι z.1).act z.2 :=
  Transform.cont_family (beta G ι) (fun _ => spinR_cont)

omit [TopologicalSpace X] in
theorem beta_outer {v : Euclid (B 𝕜)} (hv : 1 ≤ ‖v‖) (x : Coend 𝕜 G X ι) :
    (beta G ι v).act x = unitAt _ _ _ _ := by
  obtain ⟨T,w,p,rfl⟩ := cell_eq x
  change cell w (spinR v p) = _
  rw [Coeff.spin_outer (o:=Classical.arbitrary T.T) hv p]
  exact cell_unit _ rfl

end Bost.OrHom
