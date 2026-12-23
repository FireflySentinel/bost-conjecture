module

public import Bost.Amenable.Asymptotic.CompactIdealGeneric
public import Bost.Amenable.Asymptotic.EtaModule

@[expose] public section

noncomputable section

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal OAI.Pureness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance compactIdealCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem HilbertObj.exists_compactIdeal :
    ∃ K : ClosedStarIdeal E.module.hilbert.adjointable,
      (∀ x, x ∈ K.ideal ↔ x.val ∈ E.module.hilbert.compactOperators) ∧
      (∀ x ∈ K.ideal, x ∈ contElems (multiplierAction E.module)) ∧
      ∀ g, ∀ x ∈ K.ideal, multiplierAction E.module g x ∈ K.ideal := by
  have : E.compacts.alg.action.StronglyContinuous := E.compacts.continuous
  exact exists_compactIdeal_adjointable E.module.hilbert E.compacts.alg
    (multiplierAction E.module) E.compactsInclusion E.compactsInclusion_injective
    E.exists_compactsInclusion_mul E.mem_range_compactsInclusion E.compactsInclusion_equivariant
    fun g _ hx => E.module.translate_mem_compact g hx

end Bost.Asymptotic
