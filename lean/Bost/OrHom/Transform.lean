import Bost.OrHom.Base

/-! # The action of natural maps of coefficient spaces on the coend -/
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

/-- Based maps of the coefficient spaces, natural in the orbit. -/
structure Transform (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G]
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] where
  run : ∀ T : Orbit G, Reduced 𝕜 G T.T ι → Reduced 𝕜 G T.T κ
  natural : ∀ {T U : Orbit G} (a : Arrow T U) (p : Reduced 𝕜 G T.T ι),
    Strict.map a.val a.property (run T p) = run U (Strict.map a.val a.property p)
  based : ∀ (T : Orbit G) (p : Reduced 𝕜 G T.T ι), matrix p = base ι _ → matrix (run T p) = base κ _

namespace Transform
variable (u : Transform 𝕜 G ι κ)

/-- The induced map of balanced products. -/
def act : Coend 𝕜 G X ι → Coend 𝕜 G X κ :=
  Quot.lift (fun y => cell y.2.1 (u.run y.1 y.2.2)) (by
    intro a b h
    cases h with
    | bal a v p => exact (cell_bal a v _).trans (congrArg (cell v) (u.natural a p))
    | pt a b ha hb => exact Quot.sound (Rel.pt _ _ (u.based _ _ ha) (u.based _ _ hb)))

omit [Nonempty X] [BottData 𝕜] [TopologicalSpace X] in
theorem act_cell {O : Orbit G} (v : Weight O X) (p : Reduced 𝕜 G O.T ι) :
    u.act (cell v p) = cell v (u.run O p) := rfl

omit [TopologicalSpace X] in
theorem unit : u.act (unitAt 𝕜 G X ι) = unitAt _ _ _ _ :=
  cell_unit (zeroWeight G X) (u.based _ (Coeff.baseR 𝕜 G (show (regular G).T from (1:G)) ι) rfl)

omit [Nonempty X] [Nonempty Y] [BottData 𝕜] [TopologicalSpace X] [TopologicalSpace Y] in
theorem induce_act (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) (x : Coend 𝕜 G X ι) :
    induce f hf (u.act x) = u.act (induce f hf x) := by
  induction x using Quot.inductionOn with | _ a => rfl

omit [Nonempty X] [BottData 𝕜] in
theorem continuous (h : ∀ T, Continuous (u.run T)) : Continuous (u.act (X:=X)) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro T
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_fst.prodMk ((h T).comp continuous_snd)))

omit [Nonempty X] [BottData 𝕜] in
theorem cont_family {A : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    (v : A → Transform 𝕜 G ι κ)
    (hv : ∀ T : Orbit G, Continuous fun z : A × Reduced 𝕜 G T.T ι => (v z.1).run T z.2) :
    Continuous fun z : A × Coend 𝕜 G X ι => (v z.1).act z.2 := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  apply Proper.prod_sigma
  intro T
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_snd.fst.prodMk ((hv T).comp (continuous_fst.prodMk continuous_snd.snd))))
end Transform

end Bost.OrHom
