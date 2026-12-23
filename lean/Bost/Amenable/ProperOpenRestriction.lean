module

public import Bost.Amenable.ProperRestriction

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

open Bost.Analytic Bost.KK Bost.Statement Bost.Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
    (P : ProperSupportedObject.{u,v} G) (R : SubMulAction G P.space)
    (hR : IsOpen (R : Set P.space))

def restrictCenter : C₀(R, ℂ) →⋆ₙₐ[ℂ] (P.supportObject R).alg.carrier where
  toFun f := ⟨P.centerHom (extendZeroC0 hR f),
    P.centerHom_mem R hR _ (extendZeroC0_apply_of_notMem hR f)⟩
  map_zero' := Subtype.ext
    ((congrArg P.centerHom (extendZeroC0Hom hR).map_zero).trans (map_zero P.centerHom))
  map_add' f g := Subtype.ext
    ((congrArg P.centerHom ((extendZeroC0Hom hR).map_add f g)).trans (map_add P.centerHom _ _))
  map_mul' f g := Subtype.ext
    ((congrArg P.centerHom ((extendZeroC0Hom hR).map_mul f g)).trans (map_mul P.centerHom _ _))
  map_smul' c f := Subtype.ext
    ((congrArg P.centerHom ((extendZeroC0Hom hR).map_smul c f)).trans (map_smul P.centerHom c _))
  map_star' f := Subtype.ext ((congrArg P.centerHom (show
      extendZeroC0 hR (star f) = star (extendZeroC0 hR f) by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    by_cases hx : x ∈ R
    · simp [hx]
    · simp [hx])).trans (map_star P.centerHom _))

theorem restrictCenter_commute (f : C₀(R,ℂ)) (a : (P.supportObject R).alg.carrier) :
    Commute (P.restrictCenter R hR f) a := Subtype.ext (P.central (extendZeroC0 hR f) a.val).eq

theorem restrictCenter_nondegenerate :
    Dense {a : (P.supportObject R).alg.carrier |
      ∃ f b, P.restrictCenter R hR f * b = a} := by
  intro a
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨b,hb,hba⟩ := Metric.mem_closure_iff.mp a.property ε hε
  let b' : (P.supportObject R).alg.carrier := ⟨b,P.localSupport_le R hb⟩
  obtain ⟨f,hf,hfb⟩ := hb
  refine ⟨b',⟨restrictSupportedC0 f hf,b',?_⟩,hba⟩
  apply Subtype.ext
  change P.centerHom (extendZeroC0 hR (restrictSupportedC0 f hf)) * b = b
  rw [extendZeroC0_restrictSupportedC0]
  exact hfb

theorem restrictCenter_equivariant (g : G) (f f' : C₀(R,ℂ))
    (hf' : ∀ x : R, f' x = f (g⁻¹ • x)) :
    (P.supportObject R).alg.action g (P.restrictCenter R hR f) =
      P.restrictCenter R hR f' := by
  apply Subtype.ext
  change P.obj.alg.action g (P.centerHom (extendZeroC0 hR f)) =
    P.centerHom (extendZeroC0 hR f')
  apply P.equivariant
  intro x
  by_cases hx : x ∈ R
  · have hgx : g⁻¹ • x ∈ R := R.smul_mem' g⁻¹ hx
    rw [extendZeroC0_apply_of_mem hR f' x hx,extendZeroC0_apply_of_mem hR f _ hgx]
    exact hf' ⟨x,hx⟩
  · have hgx : g⁻¹ • x ∉ R := fun h => hx (by simpa using R.smul_mem' g h)
    rw [extendZeroC0_apply_of_notMem hR f' _ hx,extendZeroC0_apply_of_notMem hR f _ hgx]

def restrictOpen : ProperSupportedObject.{u,v} G where
  obj := P.supportObject R
  space := R
  lc := hR.locallyCompactSpace
  secondCountable := TopologicalSpace.Subtype.secondCountableTopology (R : Set P.space)
  continuousAction := P.continuous_subaction R
  properAction := P.proper_subaction R
  centerHom := P.restrictCenter R hR
  central := P.restrictCenter_commute R hR
  nondegenerate := P.restrictCenter_nondegenerate R hR
  equivariant := P.restrictCenter_equivariant R hR

def includeSupport {S R : SubMulAction G P.space} (h : S ≤ R) :
    EquivHom (P.supportObject S) (P.supportObject R) where
  toHom := NonUnitalStarSubalgebra.inclusion (P.supportIdeal_mono h)
  equivariant _ _ := rfl

def supportInclusion : EquivHom (P.supportObject R) P.obj where
  toHom := Stages.incl (A := P.obj.alg) (P.supportStage R)
  equivariant _ _ := rfl

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
