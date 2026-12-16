import Bost.OrHom.Functor

/-! # Equivariant homotopies induce equal homomorphisms -/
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

namespace Arrow
variable {u v : Arrow G X Y}

omit [BottData 𝕜] [Nonempty X] [Nonempty Y] in
theorem continuous_induce (w : I → Arrow G X Y)
    (h : Continuous fun z : I × X => (w z.1).f z.2) :
    Continuous fun z : I × Coend 𝕜 G X ι => induce (w z.1).f (w z.1).eqv z.2 := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  apply Proper.prod_sigma
  intro O
  have hv : Continuous fun z : I × (Weight O X × Reduced 𝕜 G O.T ι) =>
      Weight.send (w z.1).f (w z.1).eqv z.2.1 := by
    apply Continuous.subtype_mk
    exact continuous_pi fun t =>
      h.comp (continuous_fst.prodMk ((continuous_apply t).comp continuous_snd.fst.subtype_val))
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp (hv.prodMk continuous_snd.snd))

omit [Fintype N] in
theorem loop_hom (w : I → Arrow G X Y)
    (h : Continuous fun z : I × X => (w z.1).f z.2) (h₀ : w 0 = u) (h₁ : w 1 = v)
    (p : OrbitLoop 𝕜 G X ι N) : cls (u.loop p) = cls (v.loop p) := by
  subst u v
  have hp : Continuous fun z : I × (N → I) => (z.1,p z.2) :=
    continuous_fst.prodMk (p.val.continuous.comp continuous_snd)
  have hc := (continuous_induce (𝕜:=𝕜) (ι:=ι) w h).comp hp
  apply Quotient.sound
  refine post_hom (p:=(w 0).loop p) (q:=(w 1).loop p)
    (fun z => induce (w z.1).f (w z.1).eqv (p z.2)) hc (fun _ => rfl) (fun _ => rfl) ?_
  intro t x hx
  rw [show p x = unitAt _ _ _ _ from p.property x hx,unit_arrow]

theorem map_hom (w : I → Arrow G X Y)
    (h : Continuous fun z : I × X => (w z.1).f z.2) (h₀ : w 0 = u) (h₁ : w 1 = v) :
    u.map 𝕜 j = v.map 𝕜 j := by
  apply hom_ext_loop
  intro a ι _ _ p
  rw [map_loop,map_loop,loop_hom w h h₀ h₁ p]

omit [Nonempty X] [Nonempty Y] in
@[ext] theorem ext (h : ∀ x, u.f x = v.f x) : u = v := by
  cases u; cases v
  congr
  exact funext h

end Arrow

open Proper

def includeSimplex : Arrow G (Simplex G) (EFin G) :=
  ⟨Simplex.val,cont_val,val_smul⟩

def trimSimplex : Arrow G (EFin G) (Simplex G) :=
  ⟨narrow,cont_narrow,narrow_smul⟩

theorem weak_hom :
    (Arrow.ident G (Simplex G)).map 𝕜 j = (trimSimplex.comp includeSimplex).map 𝕜 j := by
  let w : I → Arrow G (Simplex G) (Simplex G) := fun t =>
    ⟨weakPath t,cont_weakPath.comp (continuous_const.prodMk continuous_id),weakPath_smul t⟩
  exact Arrow.map_hom w cont_weakPath (Arrow.ext weakPath_start) (Arrow.ext weakPath_finish)

theorem norm_hom :
    (Arrow.ident G (EFin G)).map 𝕜 j = (includeSimplex.comp trimSimplex).map 𝕜 j := by
  let w : I → Arrow G (EFin G) (EFin G) := fun t =>
    ⟨normPath t,cont_normPath.comp (continuous_const.prodMk continuous_id),normPath_smul t⟩
  exact Arrow.map_hom w cont_normPath (Arrow.ext normPath_start) (Arrow.ext normPath_finish)

def weakEquiv : H 𝕜 G (Simplex G) j ≃+ H 𝕜 G (EFin G) j where
  toFun := includeSimplex.map 𝕜 j
  invFun := trimSimplex.map 𝕜 j
  left_inv x := by
    change ((trimSimplex.map 𝕜 j).comp (includeSimplex.map 𝕜 j)) x = x
    rw [← Arrow.map_comp,← weak_hom,Arrow.map_id,AddMonoidHom.id_apply]
  right_inv x := by
    change ((includeSimplex.map 𝕜 j).comp (trimSimplex.map 𝕜 j)) x = x
    rw [← Arrow.map_comp,← norm_hom,Arrow.map_id,AddMonoidHom.id_apply]
  map_add' := _root_.map_add _

end Bost.OrHom
