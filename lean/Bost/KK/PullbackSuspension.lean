module

public import Bost.KK.Pullback
public import Bost.KK.Suspension

@[expose] public section

noncomputable section

namespace Bost.KK

open Analytic Statement

universe u v v'

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} {H : Type v'} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem pullbackGroup_suspensionAction {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    (α : IsometricAction 𝕜 H A) (q : G →* H) :
    (suspensionAction α 1).pullbackGroup q = suspensionAction (α.pullbackGroup q) 1 := by
  have h : ((suspensionAction α 1).pullbackGroup q).toMonoidHom =
      (suspensionAction (α.pullbackGroup q) 1).toMonoidHom :=
    MonoidHom.ext fun _ => RingEquiv.ext fun _ => rfl
  cases h' : (suspensionAction α 1).pullbackGroup q
  cases h'' : suspensionAction (α.pullbackGroup q) 1
  rw [h', h''] at h
  cases h
  rfl

theorem Obj.pullback_susp (q : G →* H) (hq : Continuous q) (X : Obj.{u} 𝕜 H) :
    X.susp.pullback q hq = (X.pullback q hq).susp := by
  have h := pullbackGroup_suspensionAction (𝕜 := 𝕜) X.alg.action q
  unfold Obj.pullback Obj.susp Obj.suspN GAlgebra.susp
  simp only [h]

theorem Obj.res_susp (K : Subgroup G) (X : Obj.{u} 𝕜 G) : X.susp.res K = (X.res K).susp :=
  Obj.pullback_susp _ _ X

end Bost.KK
