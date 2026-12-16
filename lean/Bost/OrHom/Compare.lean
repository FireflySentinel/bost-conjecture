import Bost.OrHom.Functor

/-! # Comparison of the basepoints on the norm simplex -/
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

theorem right_agrees (x : Coend 𝕜 G (EFin G) ι) :
    (padR 𝕜 G ι κ).act x = extendR κ x := by
  obtain ⟨O,v,p,rfl⟩ := cell_eq x
  exact (cell_right v p (Classical.arbitrary O.T)).symm

theorem left_agrees (x : Coend 𝕜 G (EFin G) ι) :
    (padL 𝕜 G ι κ).act x = extendL κ x := by
  obtain ⟨O,v,p,rfl⟩ := cell_eq x
  exact (cell_left v p (Classical.arbitrary O.T)).symm

omit [BottData 𝕜] in
theorem rename_agrees (r : Rename 𝕜 G ι κ) (x : Coend 𝕜 G (EFin G) κ) :
    (changeIndex r).act x = r.act x := by
  obtain ⟨O,v,p,rfl⟩ := cell_eq x
  exact (cell_rename v p r).symm

theorem beta_agrees (v : Euclid (B 𝕜)) (x : Coend 𝕜 G (EFin G) ι) :
    (beta G ι v).act x = shiftC v x := by
  obtain ⟨O,w,p,rfl⟩ := cell_eq x
  exact (cell_spin w p v).symm

def markC (p : OrbitLoop 𝕜 G (EFin G) ι N) : CLoop 𝕜 G ι N :=
  post id continuous_id unit_norm p

def unmarkC (p : CLoop 𝕜 G ι N) : OrbitLoop 𝕜 G (EFin G) ι N :=
  post id continuous_id unit_norm.symm p

def toPi : OrbitPi 𝕜 G (EFin G) ι N → CPi 𝕜 G ι N :=
  onPi N id continuous_id unit_norm

def fromPi : CPi 𝕜 G ι N → OrbitPi 𝕜 G (EFin G) ι N :=
  onPi N id continuous_id unit_norm.symm

omit [Fintype N] in
theorem mark_right (p : OrbitLoop 𝕜 G (EFin G) ι N) :
    markC (right κ p) = rightC κ (markC p) :=
  GenLoop.ext _ _ fun x => right_agrees (p x)
omit [Fintype N] in
theorem mark_left (p : OrbitLoop 𝕜 G (EFin G) ι N) :
    markC (left κ p) = leftC κ (markC p) :=
  GenLoop.ext _ _ fun x => left_agrees (p x)
omit [Fintype N] in
theorem mark_rename (r : Rename 𝕜 G ι κ) (p : OrbitLoop 𝕜 G (EFin G) κ N) :
    markC (rename r p) = r.loop (markC p) :=
  GenLoop.ext _ _ fun x => rename_agrees r (p x)
omit [Fintype N] in
theorem mark_susp (p : OrbitLoop 𝕜 G (EFin G) ι N) :
    markC (susp p) = suspC (markC p) :=
  GenLoop.ext _ _ fun x => beta_agrees (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i)))

omit [Fintype N] in
theorem unmark_right (p : CLoop 𝕜 G ι N) :
    unmarkC (rightC κ p) = right κ (unmarkC p) :=
  GenLoop.ext _ _ fun x => (right_agrees (p x)).symm
omit [Fintype N] in
theorem unmark_left (p : CLoop 𝕜 G ι N) :
    unmarkC (leftC κ p) = left κ (unmarkC p) :=
  GenLoop.ext _ _ fun x => (left_agrees (p x)).symm
omit [Fintype N] in
theorem unmark_rename (r : Rename 𝕜 G ι κ) (p : CLoop 𝕜 G κ N) :
    unmarkC (r.loop p) = rename r (unmarkC p) :=
  GenLoop.ext _ _ fun x => (rename_agrees r (p x)).symm
omit [Fintype N] in
theorem unmark_susp (p : CLoop 𝕜 G ι N) :
    unmarkC (suspC p) = susp (unmarkC p) :=
  GenLoop.ext _ _ fun x => (beta_agrees (expand 1 (fun i => x (.inr i)))
    (p (fun i => x (.inl i)))).symm

omit [Fintype N] in
theorem from_to (p : OrbitPi 𝕜 G (EFin G) ι N) : fromPi (toPi p) = p := by
  induction p using Quotient.inductionOn with
  | _ p => exact congrArg cls (show unmarkC (markC p) = p from GenLoop.ext _ _ fun _ => rfl)

omit [Fintype N] in
theorem to_from (p : CPi 𝕜 G ι N) : toPi (fromPi p) = p := by
  induction p using Quotient.inductionOn with
  | _ p => exact congrArg cmark (show markC (unmarkC p) = p from GenLoop.ext _ _ fun _ => rfl)

end Bost.OrHom
