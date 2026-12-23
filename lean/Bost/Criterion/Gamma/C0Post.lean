module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma

def c0Post {Z : Type*} [TopologicalSpace Z] {A A' : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra A'] (ψ : A →⋆ₙₐ[ℂ] A') : C₀(Z,A) →⋆ₙₐ[ℂ] C₀(Z,A') where
  toFun f := ⟨⟨fun z => ψ (f z), (AddMonoidHomClass.continuous_of_bound ψ 1 fun a => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le ψ a).comp (map_continuous f)⟩, by
    refine squeeze_zero_norm (fun z => NonUnitalStarAlgHom.norm_apply_le ψ (f z)) ?_
    exact tendsto_zero_iff_norm_tendsto_zero.mp (ZeroAtInftyContinuousMapClass.zero_at_infty f)⟩
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero ψ
  map_add' f g := ZeroAtInftyContinuousMap.ext fun z => map_add ψ (f z) (g z)
  map_mul' f g := ZeroAtInftyContinuousMap.ext fun z => map_mul ψ (f z) (g z)
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun z => map_smul ψ c (f z)
  map_star' f := ZeroAtInftyContinuousMap.ext fun z => map_star ψ (f z)

end Bost.Criterion.Gamma
