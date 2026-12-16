import Bost.OrHom.Sphere
import Bost.Coeff.Rotation

/-! # The block rotation on the balanced orbit quotient -/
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

omit [BottData 𝕜] [Nonempty X] [TopologicalSpace X] in
theorem respects (t : I) {y z : Idems 𝕜 G X ι} (h : Equal y z) :
    Equal (Spec.move y t) (Spec.move z t) := by
  refine ⟨congrArg (fun m => (rot m (base ι _) t).submatrix (shuffle ι) (shuffle ι)) h.1,?_⟩
  intro i hi
  have he := h.2 (Coeff.src i) (Coeff.used_move (Spec.forget y) t i hi)
  change Sum.elim y.val.1 y.val.1 (shuffle ι i) = Sum.elim z.val.1 z.val.1 (shuffle ι i)
  unfold Coeff.src at he
  cases hh : shuffle ι i <;> rw [hh] at he <;> exact he

def rotate (t : I) : Reduced 𝕜 G X ι → Reduced 𝕜 G X (ι ⊕ ι) :=
  Quotient.map (fun p => Spec.move p t) (fun _ _ => respects t)

omit [BottData 𝕜] [Nonempty X] in
theorem cont_rotate :
    Continuous fun z : I × Reduced 𝕜 G X ι => rotate z.1 z.2 := by
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
  have hc : Continuous fun z : I × Idems 𝕜 G X ι => Spec.move z.2 z.1 := by
    have hy := continuous_subtype_val.comp (continuous_snd (X:=I) (Y:=Idems 𝕜 G X ι))
    have hs : Continuous fun z : I × Idems 𝕜 G X ι => (z.1 : ℝ) • (1 : Mat 𝕜 G (Slots ι)) :=
      (continuous_subtype_val.comp continuous_fst).smul continuous_const
    have hr : Continuous fun z : I × Idems 𝕜 G X ι => rot z.2.val.2 (base ι _) z.1 :=
      ((cont_turn hs).mul (hy.snd.matrix_fromBlocks continuous_const
        continuous_const continuous_const)).mul (cont_turn hs.neg)
    apply Continuous.subtype_mk
    refine Continuous.prodMk (continuous_pi ?_) (hr.matrix_submatrix (shuffle ι) (shuffle ι))
    intro i
    change Continuous fun z : I × Idems 𝕜 G X ι =>
      Sum.elim z.2.val.1 z.2.val.1 (shuffle ι i)
    cases shuffle ι i <;> exact (continuous_apply _).comp hy.fst
  exact cont_reduce.comp hc

def hom (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (ι : Type) [Fintype ι]
    [DecidableEq ι] (t : I) : Transform 𝕜 G ι (ι ⊕ ι) where
  run _ := rotate t
  natural a p := by
    induction p using Quotient.inductionOn with
    | _ p =>
      apply congrArg reduce
      refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
      rcases i with (i|i)|(i|i) <;> rfl
  based T p hp := by
    induction p using Quotient.inductionOn with
    | _ p =>
      change p.val.2 = _ at hp
      change (rot p.val.2 (base ι _) t).submatrix _ _ = _
      rw [hp]
      exact congrArg (fun q => q.val.2) (move_base (𝕜:=𝕜) (G:=G) (X:=Pt) (ι:=ι) t)

def neutral (y : Idems 𝕜 G X ι) : Idems 𝕜 G X ι :=
  ⟨(y.val.1,base ι _),base_mul,ctrl_base _⟩

omit [BottData 𝕜] [Nonempty X] [TopologicalSpace X] in
theorem start (y : Idems 𝕜 G X ι) : Spec.move y 0 = block y (neutral y) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (rot y.val.2 _ 0).submatrix (shuffle ι) (shuffle ι) = _
  rw [rot_zero]
  rfl

omit [BottData 𝕜] [Nonempty X] [TopologicalSpace X] in
theorem finish (y : Idems 𝕜 G X ι) : Spec.move y 1 = block (neutral y) y := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (rot y.val.2 _ 1).submatrix (shuffle ι) (shuffle ι) = _
  rw [rot_one]
  rfl

omit [TopologicalSpace X] [Nonempty X] in
theorem at_zero (p : Coend 𝕜 G X ι) :
    (hom 𝕜 G ι 0).act p = (padR 𝕜 G ι ι).act p := by
  obtain ⟨T,v,p,rfl⟩ := cell_eq p
  induction p using Quotient.inductionOn with
  | _ y =>
    change cell v (reduce (Spec.move y 0)) = cell v (reduce (block y (idle 𝕜 G ι (Classical.arbitrary T.T))))
    rw [start]
    exact congrArg (cell v) (reduce_eq.mpr (block_respects ⟨rfl,fun _ _ => rfl⟩
      ⟨rfl,fun i hi => (used_base i hi).elim⟩))

omit [TopologicalSpace X] [Nonempty X] in
theorem at_one (p : Coend 𝕜 G X ι) :
    (hom 𝕜 G ι 1).act p = (padL 𝕜 G ι ι).act p := by
  obtain ⟨T,v,p,rfl⟩ := cell_eq p
  induction p using Quotient.inductionOn with
  | _ y =>
    change cell v (reduce (Spec.move y 1)) = cell v (reduce (block (idle 𝕜 G ι (Classical.arbitrary T.T)) y))
    rw [finish]
    exact congrArg (cell v) (reduce_eq.mpr (block_respects
      ⟨rfl,fun i hi => (used_base i hi).elim⟩ ⟨rfl,fun _ _ => rfl⟩))

omit [Fintype N] in
theorem interchange (p : OrbitLoop 𝕜 G X ι N) :
    GenLoop.Homotopic (right ι p) (left ι p) := by
  have hv : Continuous fun z : I × Coend 𝕜 G X ι => (hom 𝕜 G ι z.1).act z.2 :=
    Transform.cont_family (hom 𝕜 G ι) (fun T => cont_rotate (X:=T.T) (G:=G) (ι:=ι) (𝕜:=𝕜))
  have hp : Continuous fun z : I × (N → I) => (z.1,p z.2) :=
    continuous_fst.prodMk (p.val.continuous.comp continuous_snd)
  have hc := hv.comp hp
  refine post_hom (p:=right ι p) (q:=left ι p)
    (fun z => (hom 𝕜 G ι z.1).act (p z.2)) hc
    (fun x => at_zero (p x)) (fun x => at_one (p x)) ?_
  intro t x hx
  rw [show p x = unitAt _ _ _ _ from p.property x hx,Transform.unit]

end Rotation

end Bost.OrHom
