module

public import Bost.LocallyCompact.EquivariantModuleRestriction

@[expose] public section

noncomputable section
open Set Topology

namespace Bost.Analytic.KasparovCycle

variable {𝕜 : Type} {G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)
  (V : Submodule 𝕜 c.E.hilbert.V)
  (hrep : ∀ a, MapsTo (c.representation a) (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V))

def restrictedRepresentation : A →ₙₐ[𝕜] (V →L[𝕜] V) where
  toFun a := c.E.hilbert.restrictOperator V (c.representation a) (hrep a)
  map_zero' := ContinuousLinearMap.ext fun x => Subtype.ext (by
    change c.representation 0 x.val = 0
    rw [map_zero]
    rfl)
  map_add' a b := ContinuousLinearMap.ext fun x => Subtype.ext (by
    change c.representation (a+b) x.val = c.representation a x.val + c.representation b x.val
    rw [map_add]
    rfl)
  map_mul' a b := ContinuousLinearMap.ext fun x => Subtype.ext (by
    change c.representation (a*b) x.val = c.representation a (c.representation b x.val)
    rw [map_mul]
    rfl)
  map_smul' r a := ContinuousLinearMap.ext fun x => Subtype.ext (by
    change c.representation (r • a) x.val = r • c.representation a x.val
    rw [map_smul]
    rfl)

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedRepresentation_bound (a : A) : ‖c.restrictedRepresentation V hrep a‖ ≤ ‖a‖ :=
  (c.E.hilbert.norm_restrictOperator_le V (c.representation a) (hrep a)).trans (c.representation_bound a)

variable (D : NonUnitalStarSubalgebra 𝕜 B)

local instance : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

variable (hV : IsClosed (V : Set c.E.hilbert.V))
  (hRight : ∀ (d : D) (v : V), c.E.hilbert.right d.val v.val ∈ V)
  (hInner : ∀ (v w : V), c.E.hilbert.inner v.val w.val ∈ D)
  (hPos : ∀ v : V, ∃ d : D, c.E.hilbert.inner v.val v.val = star d.val * d.val)

omit [TopologicalSpace G] [CStarRing A] in
theorem restrictedRepresentation_star (a : A) :
    (c.E.hilbert.restrictCoefficients D V hRight hInner hV hPos).IsAdjoint
      (c.restrictedRepresentation V hrep a) (c.restrictedRepresentation V hrep (star a)) :=
  c.E.hilbert.isAdjoint_restrictOperator D V hRight hInner (hrep a) (hrep (star a))
    hV hPos (c.representation_star a)

end Bost.Analytic.KasparovCycle
