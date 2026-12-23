module

public import Bost.Analytic.ComponentQuotient
public import Bost.KK.Orbit.Cosets

@[expose] public noncomputable section

open scoped Classical
open Set Topology

namespace Bost.KK.Orbit

variable {H T : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace T] [DiscreteTopology T] [MulAction H T] [ContinuousSMul H T]

theorem component_smul_fixed (h : H) (hh : h ∈ Subgroup.connectedComponentOfOne H) (t : T) :
    h • t = t := by
  let f : H → T := fun g => g • t
  have hf : Continuous f := continuous_id.smul continuous_const
  have hp : IsPreconnected (f '' connectedComponent (1 : H)) :=
    isPreconnected_connectedComponent.image f hf.continuousOn
  exact (hp.subsingleton (mem_image_of_mem f hh)
    (show t ∈ f '' connectedComponent (1 : H) from ⟨1,mem_connectedComponent,one_smul H t⟩))

def componentOrbitMap (t : T) : H ⧸ Subgroup.connectedComponentOfOne H → T :=
  Quotient.lift (fun h : H => h • t) (by
    intro a b hab
    have h : a⁻¹ * b ∈ Subgroup.connectedComponentOfOne H := QuotientGroup.leftRel_apply.mp hab
    have ht := component_smul_fixed (a⁻¹ * b) h t
    have he := congrArg (a • ·) ht
    simpa only [mul_smul,smul_inv_smul] using he.symm)

theorem continuous_componentOrbitMap (t : T) : Continuous (componentOrbitMap (H := H) t) := by
  apply (QuotientGroup.isQuotientMap_mk (Subgroup.connectedComponentOfOne H)).continuous_iff.mpr
  change Continuous (fun h : H => h • t)
  exact continuous_id.smul continuous_const

theorem finite_orbit_almostConnected [CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H)] (t : T) :
    (range (fun h : H => h • t)).Finite := by
  have hc : IsCompact (range (componentOrbitMap t)) := isCompact_range (continuous_componentOrbitMap (H := H) t)
  apply hc.finite_of_discrete.subset
  rintro _ ⟨h,rfl⟩
  exact ⟨QuotientGroup.mk h,rfl⟩

end Bost.KK.Orbit
