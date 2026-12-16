import Bost.OrHom.Steps

/-! # Positive-dimensional homotopy groups of orbit quotients -/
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

/-- Based maps from the cube `I^N` modulo its boundary to the balanced product. -/
abbrev OrbitLoop (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Nonempty X] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N : Type) := Ω^ N (Coend 𝕜 G X ι) (unitAt 𝕜 G X ι)

/-- The homotopy group of the balanced product. -/
abbrev OrbitPi (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Nonempty X] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N : Type) := HomotopyGroup N (Coend 𝕜 G X ι) (unitAt 𝕜 G X ι)

def cls (p : OrbitLoop 𝕜 G X ι N) : OrbitPi 𝕜 G X ι N := Quotient.mk _ p

/-- Block sum of a loop with the reference idempotent. -/
def right (κ : Type) [Fintype κ] [DecidableEq κ] (p : OrbitLoop 𝕜 G X ι N) :
    OrbitLoop 𝕜 G X (ι ⊕ κ) N :=
  post (padR 𝕜 G ι κ).act cont_padR (padR 𝕜 G ι κ).unit p

def left (κ : Type) [Fintype κ] [DecidableEq κ] (p : OrbitLoop 𝕜 G X ι N) :
    OrbitLoop 𝕜 G X (κ ⊕ ι) N :=
  post (padL 𝕜 G ι κ).act cont_padL (padL 𝕜 G ι κ).unit p

def rename (r : Rename 𝕜 G ι κ) (p : OrbitLoop 𝕜 G X κ N) : OrbitLoop 𝕜 G X ι N :=
  post (changeIndex r).act (cont_change r) (changeIndex r).unit p

/-- The product of a loop with the Bott class. -/
def susp (p : OrbitLoop 𝕜 G X ι N) : OrbitLoop 𝕜 G X (Next 𝕜 ι) (N ⊕ B 𝕜) :=
  smash (𝕜:=𝕜) (fun v => (beta G ι v).act) cont_beta (fun _ => Transform.unit _) beta_outer p

structure Arrow (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X]
    (Y : Type*) [TopologicalSpace Y] [MulAction G Y] where
  f : X → Y
  cont : Continuous f
  eqv : ∀ (g : G) x, f (g • x) = g • f x

namespace Arrow
variable (u : Arrow G X Y)

def loop (p : OrbitLoop 𝕜 G X ι N) : OrbitLoop 𝕜 G Y ι N :=
  post (induce u.f u.eqv) (induce_cont u.f u.eqv u.cont) (unit_arrow u.f u.eqv) p

def onGroup : OrbitPi 𝕜 G X ι N → OrbitPi 𝕜 G Y ι N :=
  onPi N (induce u.f u.eqv) (induce_cont u.f u.eqv u.cont) (unit_arrow u.f u.eqv)

omit [Fintype N] in
theorem onGroup_cls (p : OrbitLoop 𝕜 G X ι N) : u.onGroup (cls p) = cls (u.loop p) := rfl

omit [Fintype N] in
theorem onGroup_mul [DecidableEq N] [Nonempty N] (p q : OrbitPi 𝕜 G X ι N) :
    u.onGroup (p*q) = u.onGroup p * u.onGroup q :=
  Coeff.onPi_mul _ _ _ _ _

omit [Fintype N] in
theorem loop_right (p : OrbitLoop 𝕜 G X ι N) :
    u.loop (right κ p) = right κ (u.loop p) :=
  GenLoop.ext _ _ fun x => (padR 𝕜 G ι κ).induce_act u.f u.eqv (p x)

omit [Fintype N] in
theorem loop_left (p : OrbitLoop 𝕜 G X ι N) :
    u.loop (left κ p) = left κ (u.loop p) :=
  GenLoop.ext _ _ fun x => (padL 𝕜 G ι κ).induce_act u.f u.eqv (p x)

omit [Fintype N] in
theorem loop_rename (r : Rename 𝕜 G ι κ) (p : OrbitLoop 𝕜 G X κ N) :
    u.loop (rename r p) = rename r (u.loop p) :=
  GenLoop.ext _ _ fun x => (changeIndex r).induce_act u.f u.eqv (p x)

omit [Fintype N] in
theorem loop_susp (p : OrbitLoop 𝕜 G X ι N) : u.loop (susp p) = susp (u.loop p) := by
  apply GenLoop.ext
  intro x
  exact (beta G ι (expand 1 (fun i => x (.inr i)))).induce_act u.f u.eqv (p (fun i => x (.inl i)))

end Arrow

end Bost.OrHom
