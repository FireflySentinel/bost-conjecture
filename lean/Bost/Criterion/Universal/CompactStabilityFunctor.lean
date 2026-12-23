module

public import Bost.Criterion.Universal.CompactStabilityFunctorCore
public import Bost.Criterion.Universal.CompactStabilityNatural

@[expose] public noncomputable section
open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Universal
open KK Statement Analytic

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type w'} [Category.{w} D] {F : StarObj.{u} 𝕜 G ⥤ D} (hS : Stable F)
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)
  [E.StronglyContinuous] [SeparableSpace E.hilbert.V]
  (V : GHilbertSpace 𝕜 G)

local instance compactStableFunctorFinalCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local notation "K" => compactObj E
local notation "L" => compactObj (HilbertTensor.equivariant V E)
local notation "hE" => compactModule_countablyGenerated E

set_option backward.isDefEq.respectTransparency false

include hS in
theorem scalarCorner_map_isIso (hv : ∀ g, V.U g V.unit=V.unit) :
    IsIso (F.map (X:=K) (Y:=L) (HilbertTensor.scalarEmbedding E V V.unit V.norm_unit hv).corner) :=
  scalarCorner_map_isIso_of_comm hS E V hv (CompactStabilization.compactAmp_scalarCorner E hE V hv)

include hS in
theorem scalarInclusion_map_isIso (W : GHilbertSpace 𝕜 G) (i : V.H →ₗᵢ[𝕜] W.H)
    (hi : ∀ g x, i (V.U g x)=W.U g (i x)) :
    IsIso (F.map (X:=L) (Y:=compactObj (HilbertTensor.equivariant W E))
      (HilbertTensorScalar.tensorEmbedding E V W i hi).corner) :=
  scalarInclusion_map_isIso_of_corner hS E V W i hi
    (CompactStabilization.scalarStabilizedMap E hE V W i hi)
    (CompactStabilization.scalarStabilizedMap_isCorner E hE V W i hi) rfl

end Bost.Criterion.Universal
