module

public import Bost.KK.Orbit.Induction

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open CategoryTheory ContinuousLinearMap

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Uniqueness

universe u v
set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) (X : Obj.{u} 𝕜 U) (Y : Obj.{u} 𝕜 G)

instance openSubgroupSubgroupLocallyCompact : LocallyCompactSpace U.toSubgroup := U.isOpen.locallyCompactSpace

local instance orbitRestrictionCoeff : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance orbitRestrictionResCoeff : Fact (IsCStar 𝕜 (Y.res U.toSubgroup).alg.carrier) := ⟨Y.admissible.2.1⟩

def restriction (x : indObj U X ⟶ Y) : X ⟶ Y.res U.toSubgroup :=
  ofHom (baseInclude U X) ≫ (res U.toSubgroup).map x

def restrictedCycle (e : (indObj U X).Cycle Y) : X.Cycle (Y.res U.toSubgroup) :=
  (e.pullbackGroup U.toSubgroup.subtype continuous_subtype_val).homPullback
    (baseInclude U X).toHom (baseInclude U X).norm_le (baseInclude U X).equivariant

theorem restriction_cls (e : (indObj U X).Cycle Y) :
    restriction U X Y (cls e) = cls (restrictedCycle U X Y e) := by
  unfold restriction restrictedCycle
  change ofHom (baseInclude U X) ≫ cls (X := (indObj U X).res U.toSubgroup) (Y := Y.res U.toSubgroup) (e.pullbackGroup U.toSubgroup.subtype continuous_subtype_val) = _
  exact Criterion.Haar.pullback_class _ _

def orbitCocycle (g : G) (i : Cosets U) : U :=
  stabilizerOriginEquiv U (inducedCocycle (origin U) (representatives U) (representatives_smul U) g i)

omit [LocallyCompactSpace G] [T2Space G] in
theorem orbitCocycle_mul (g : G) (i : Cosets U) :
    representatives U i * (orbitCocycle U g i : G) = g * representatives U (g⁻¹ • i) := by
  change representatives U i * (inducedCocycle (origin U) (representatives U) (representatives_smul U) g i).val = _
  rw [inducedCocycle_val]
  group

end Bost.KK.Orbit
