module

public import Bost.KK.Orbit.MackeyCoefficients
public import Bost.KK.Coproduct.Universal
public import Bost.KK.Orbit.OpenSubgroupFunctor
public import Bost.MeyerNest.WeaklyContractible
public import Bost.MeyerNest.KKCone

@[expose] public noncomputable section

open Set Topology CategoryTheory CategoryTheory.Limits
open scoped Classical ZeroAtInfty

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact MeyerNest

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) (D : Obj.{u} 𝕜 U)

theorem weaklyContractible_indObj (hD : WeaklyContractible D) : WeaklyContractible (indObj U D) := by
  intro V hV
  let : LocallyCompactSpace V := hV.isClosed.locallyCompactSpace
  let : CompactSpace V := isCompact_iff_compactSpace.mp hV
  let : CompactSpace (V ⧸ Subgroup.connectedComponentOfOne V) := inferInstance
  let X := mackeyBlockObj U V D
  have hz (o : MackeyIndex U V) : IsZero (X o) := by
    let W := mackeyStabilizer U V o
    let p := mackeyConjugation U V o
    have hp := continuous_mackeyConjugation U V o
    let : CompactSpace W := isCompact_iff_compactSpace.mp W.isClosed.isCompact
    let Q := p.range
    have hQ : IsCompact (Q : Set U) := isCompact_range hp
    let : LocallyCompactSpace Q := hQ.isClosed.locallyCompactSpace
    let q := p.rangeRestrict
    have hq : Continuous q := hp.subtype_mk _
    have h₁ := hD.isZero Q hQ
    have h₂ := (pullback q hq).map_isZero h₁
    have h₃ : IsZero (D.pullback p hp) := h₂
    exact (indFunctor W (𝕜 := 𝕜)).map_isZero h₃
  have hsum : IsZero (Coproduct.obj X) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (Coproduct.isColimit X).hom_ext
    rintro ⟨o⟩
    change ofHom (Coproduct.ιHom X o) ≫ 𝟙 _ = ofHom (Coproduct.ιHom X o) ≫ 0
    rw [Category.comp_id,comp_zero]
    exact (hz o).eq_of_src _ _
  let e := KKCone.isoOfBijective (mackeyHom U V D) (mackeyHom_bijective U V D)
  exact hsum.of_iso e

end Bost.KK.Orbit
