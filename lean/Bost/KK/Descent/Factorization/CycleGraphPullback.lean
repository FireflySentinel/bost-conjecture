module

public import Bost.KK.Descent.Factorization.CycleGraphData

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X X' Y : Obj.{u} 𝕜 G} (c : X'.Cycle Y) (f : EquivHom X X')

set_option backward.isDefEq.respectTransparency true

local instance cyclePullbackTargetCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

local notation "c₀" => c.homPullback f.toHom f.norm_le f.equivariant

def pullbackGraphData : CycleGraphMapData c₀ c f where
  amp := NonUnitalStarAlgHom.id 𝕜 _
  compact _ h := h
  equivariant _ _ := rfl
  rep _ := rfl
  left _ := rfl
  right _ := rfl
  operator _ := rfl

end Bost.KK.Factorization
