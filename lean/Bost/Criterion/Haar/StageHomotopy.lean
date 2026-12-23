module

public import Bost.Criterion.Haar.StageMap
public import Bost.KK.BottProductSections
public import Bost.KK.HomomorphismHomotopy

@[expose] public noncomputable section

namespace Bost.Criterion.Haar.Top

open CategoryTheory KK Statement Analytic LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {A B : Obj.{u} 𝕜 G}
    {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

attribute [local instance] group

open Set
open scoped Pointwise ZeroAtInfty

variable {T : Type u} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [MulAction G T] [ContinuousSMul G T]
    {R : Type u} [TopologicalSpace R] [T2Space R] [LocallyCompactSpace R]
    [SecondCountableTopology R] [MulAction G R] [ContinuousSMul G R]
    {Y : CocompactSubspace G S} {Z : CocompactSubspace G T}
    {W : CocompactSubspace G R}

variable [ProperSMul G S] [ProperSMul G T]

local notation "I" => unitInterval

namespace StageMap

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] [SecondCountableTopology T]
  [ContinuousSMul G T] [IsTopologicalGroup G] [ProperSMul G S] in
theorem proper_homotopy (H : C(I × Y,Z)) (hH : ∀ t (g : G) (y : Y), H (t,g • y) = g • H (t,y)) :
    IsProperMap H := by
  obtain ⟨D,hD,hd⟩ := Y.exists_isCompact_cover
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨H.continuous, fun K hK => ?_⟩
  let P := (univ : Set I) ×ˢ D
  have hp : IsCompact P := isCompact_univ.prod hD
  let C := {g : G | (g • H '' P ∩ K).Nonempty}
  have hC : IsCompact C := ProperSMul.isCompact_setOfPred_inter_nonempty (hp.image H.continuous) hK
  refine (isCompact_univ.prod (hC.smul_set hD)).of_isClosed_subset
    (hK.isClosed.preimage H.continuous) ?_
  rintro ⟨t,y⟩ hy
  obtain ⟨g,hg⟩ := hd y
  have he : g • H (t,g⁻¹ • y) = H (t,y) := by rw [← hH,smul_inv_smul]
  have hc : g ∈ C :=
    ⟨g • H (t,g⁻¹ • y),smul_mem_smul_set ⟨(t,g⁻¹ • y),⟨mem_univ _,hg⟩,rfl⟩,he.symm ▸
      (show H (t,y) ∈ K from hy)⟩
  exact ⟨mem_univ _,g,hc,g⁻¹ • y,hg,smul_inv_smul g y⟩

def pathPull (H : C(I × Y,Z)) (hH : ∀ t (g : G) (y : Y), H (t,g • y) = g • H (t,y)) :
    EquivHom (spaceObj 𝕜 Z) (spaceObj 𝕜 Y).path := by
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let e : CocompactMap (I × Y) Z :=
    ⟨H,(isProperMap_iff_tendsto_cocompact.mp (proper_homotopy H hH)).2⟩
  let φ : C₀(Z,𝕜) →⋆ₙₐ[𝕜] C(I,C₀(Y,𝕜)) := {
    toFun a := (BottCube.curryC0 (a.comp e)).toContinuousMap
    map_zero' := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_add' := fun _ _ => ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_smul' := fun _ _ => ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_mul' := fun _ _ => ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    map_star' := fun _ => ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  refine ⟨φ,fun g a => ?_⟩
  change C₀(Z,𝕜) at a
  refine ContinuousMap.ext fun t => ZeroAtInftyContinuousMap.ext fun y => ?_
  change a (g⁻¹ • H (t,y)) = a (H (t,g⁻¹ • y))
  rw [hH]

omit [ProperSMul G S] in
theorem pull_homotopic (f f' : StageMap Y Z) (H : C(I × Y,Z))
    (hH : ∀ t (g : G) (y : Y), H (t,g • y) = g • H (t,y))
    (h₀ : ∀ y, H (0,y) = f.map y) (h₁ : ∀ y, H (1,y) = f'.map y) :
    ofHom (f.pull (𝕜 := 𝕜)) = ofHom f'.pull := by
  apply ofHom_eq_of_homotopic (pathPull H hH)
  · intro a
    change C₀(Z,𝕜) at a
    exact ZeroAtInftyContinuousMap.ext fun y => congrArg a (h₀ y)
  · intro a
    change C₀(Z,𝕜) at a
    exact ZeroAtInftyContinuousMap.ext fun y => congrArg a (h₁ y)

end StageMap

end Bost.Criterion.Haar.Top
