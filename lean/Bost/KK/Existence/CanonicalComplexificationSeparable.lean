module

public import Bost.KK.Existence.CanonicalComplexificationData

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Bost.Analytic Bost.Statement RealCStar TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G C : Type*} [Group G]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {γ : IsometricAction 𝕜 G C} [γ.PreservesStar] (E : EquivariantHilbertModule γ)

local instance canonicalSepCoeffReal : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance canonicalSepCoeffTower : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance canonicalSepCoeffStar : StarModule ℝ C := starModule_real (𝕜 := 𝕜)
local instance canonicalSepCoeffScalarTower : IsScalarTower ℝ C C := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance canonicalSepCoeffComm : SMulCommClass ℝ C C := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance canonicalSepCoeffCStar : Fact (IsCStar ℝ C) := ⟨isCStar_real (Fact.out : IsCStar 𝕜 C)⟩
local instance canonicalSepCoeffOrder : PartialOrder (Cx C) := CStarAlgebra.spectralOrder _
local instance canonicalSepCoeffStarOrder : StarOrderedRing (Cx C) := CStarAlgebra.spectralOrderedRing _



theorem separableSpace_complexEquivariant [SeparableSpace E.hilbert.V] :
    SeparableSpace (complexEquivariant E).hilbert.V :=
  (ComplexModule.pairEmbed_surjective (canonicalRealForm (𝕜 := 𝕜) (B := C)) (RealRestriction.module E.hilbert)).denseRange.separableSpace
    (ComplexModule.pairEmbed (canonicalRealForm (𝕜 := 𝕜) (B := C)) (RealRestriction.module E.hilbert)).continuous

end Bost.KK.Existence
