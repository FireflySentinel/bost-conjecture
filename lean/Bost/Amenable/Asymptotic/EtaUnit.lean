module

public import Bost.Amenable.Asymptotic.EtaModule
public import Bost.Amenable.Asymptotic.EtaGeneric

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace HilbertObj

variable {B : Obj.{u} ℂ G} (E : HilbertObj B)

theorem exists_quasicentralUnit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (S : Set E.module.hilbert.adjointable) (hS : IsSeparable S)
    (hSc : ∀ m ∈ S, Continuous fun g : G => multiplierAction E.module g m) :
    Nonempty (QuasicentralUnit E.compacts.alg.action E.compactsInclusion S) :=
  have : SeparableSpace E.compacts.alg.carrier := E.compacts.admissible.2.2
  have : E.compacts.alg.action.StronglyContinuous := E.compacts.continuous
  exists_quasicentralUnit_adjointable E.module.hilbert E.compacts.alg (multiplierAction E.module)
    E.compactsInclusion E.compactsInclusion_injective E.exists_compactsInclusion_mul
    E.compactsInclusion_equivariant S hS hSc

end HilbertObj

end Bost.Asymptotic
