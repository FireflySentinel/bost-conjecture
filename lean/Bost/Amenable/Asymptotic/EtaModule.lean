module

public import Bost.Amenable.Asymptotic.Class
public import Bost.Amenable.Asymptotic.ModuleAction

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace HilbertObj

variable {B : Obj.{u} ℂ G} (E : HilbertObj B)

def compactsInclusion : E.compacts.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable where
  toFun T := (show compact E.module from T).val
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem compactsInclusion_injective : Function.Injective E.compactsInclusion :=
  fun _ _ h => Subtype.ext h

theorem mem_range_compactsInclusion (T : E.module.hilbert.adjointable) :
    T ∈ range E.compactsInclusion ↔ T.val ∈ E.module.hilbert.compactOperators :=
  ⟨fun ⟨k, hk⟩ => hk ▸ (show compact E.module from k).property, fun h => ⟨⟨T, h⟩, rfl⟩⟩

theorem exists_compactsInclusion_mul (T : E.module.hilbert.adjointable)
    (k : E.compacts.alg.carrier) :
    ∃ k' : E.compacts.alg.carrier, E.compactsInclusion k' = T * E.compactsInclusion k := by
  refine (E.mem_range_compactsInclusion _).mpr ?_
  exact E.module.hilbert.adjointable_mul_mem_compact T
    (show compact E.module from k).property

theorem compactsInclusion_equivariant (g : G) (k : E.compacts.alg.carrier) :
    E.compactsInclusion (E.compacts.alg.action g k) =
      multiplierAction E.module g (E.compactsInclusion k) := rfl

end HilbertObj

end Bost.Asymptotic
