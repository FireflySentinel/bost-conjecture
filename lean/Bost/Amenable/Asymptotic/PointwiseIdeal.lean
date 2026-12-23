module

public import Bost.Amenable.Asymptotic.Reparametrization
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped unitInterval

namespace Bost.Asymptotic

local notation "T" => Set.Ici (1 : ℝ)

variable {J M : Type*} [NonUnitalCStarAlgebra J] [CStarAlgebra M] (ι : J →⋆ₙₐ[ℂ] M)

def pointwiseHom : C(I, J) →⋆ₙₐ[ℂ] C(I, M) :=
  have hc : Continuous ι := AddMonoidHomClass.continuous_of_bound ι 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le ι x).trans_eq (one_mul _).symm
  { toFun := fun x => ⟨fun ρ => ι (x ρ), hc.comp x.continuous⟩
    map_smul' := fun c x => ContinuousMap.ext fun ρ => map_smul ι c (x ρ)
    map_zero' := ContinuousMap.ext fun _ => map_zero ι
    map_add' := fun x y => ContinuousMap.ext fun ρ => map_add ι (x ρ) (y ρ)
    map_mul' := fun x y => ContinuousMap.ext fun ρ => map_mul ι (x ρ) (y ρ)
    map_star' := fun x => ContinuousMap.ext fun ρ => map_star ι (x ρ) }

theorem pointwiseHom_apply (x : C(I, J)) (ρ : I) : pointwiseHom ι x ρ = ι (x ρ) := rfl

variable (hι : Function.Injective ι)
include hι

theorem pointwiseHom_injective : Function.Injective (pointwiseHom ι) := fun _ _ h =>
  ContinuousMap.ext fun ρ => hι (DFunLike.congr_fun h ρ)

theorem exists_pointwiseHom_eq (y : C(I, M)) (hy : ∀ ρ, y ρ ∈ range ι) :
    ∃ x : C(I, J), pointwiseHom ι x = y := by
  have hiso : Isometry ι :=
    AddMonoidHomClass.isometry_of_norm ι fun x => NonUnitalStarAlgHom.norm_map ι hι x
  choose x hx using hy
  have hxc : Continuous x := by
    refine hiso.isEmbedding.continuous_iff.mpr (y.continuous.congr fun ρ => (hx ρ).symm)
  exact ⟨⟨x, hxc⟩, ContinuousMap.ext hx⟩

theorem exists_pointwiseHom_mul (hideal : ∀ (m : M) (k : J), ∃ k' : J, ι k' = m * ι k)
    (y : C(I, M)) (x : C(I, J)) : ∃ x' : C(I, J), pointwiseHom ι x' = y * pointwiseHom ι x :=
  exists_pointwiseHom_eq ι hι _ fun ρ => hideal (y ρ) (x ρ)

end Bost.Asymptotic
