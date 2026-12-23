module

public import Bost.KK.ScalarIndex.RelativeMatrixProjection
public import Bost.KK.ScalarIndex.Omega
public import Bost.KK.ScalarIndex.ZeroAxisEntries

@[expose] public noncomputable section

attribute [-instance] Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra

open TopologicalSpace CategoryTheory Matrix WithLp Bost.TopK Bost.Spec Bost.Finite Bost.KTheory
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar Factorization Criterion.Universal _root_.Bost.KK.Group

universe u

variable {𝕜 : Type} [RCLike 𝕜]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B]

local notation "U" => Unitization 𝕜 B

local instance zeroAxisUnitizationCStar : Fact (IsCStar 𝕜 U) := ⟨unitization_isCStar B⟩
local instance zeroAxisUnitizationSeparable : SeparableSpace U :=
  (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.surjective.denseRange.separableSpace
    (Unitization.uniformEquivProd (𝕜 := 𝕜) (A := B)).symm.continuous


theorem unitizedOrthogonal_facts {κ : Type} [Fintype κ] [DecidableEq κ]
    (m : Matrix κ κ U) (hm : m*m=m) :
    (unitizedProjectionHom (G := singletonGroup) B κ m hm).toHom scalarUnit =
        compactOfMatrix (𝕜 := 𝕜) (G := singletonGroup) U κ (unitizedMatrixOrthogonal B κ m) ∧
      compactOfMatrix (𝕜 := 𝕜) (G := singletonGroup) U κ (unitizedMatrixOrthogonal B κ m) *
          compactOfMatrix (𝕜 := 𝕜) (G := singletonGroup) U κ (unitizedMatrixOrthogonal B κ m) =
        compactOfMatrix (𝕜 := 𝕜) (G := singletonGroup) U κ (unitizedMatrixOrthogonal B κ m) := by
  refine ⟨?_, ?_⟩
  · rw [unitizedProjectionHom_apply]
    exact one_smul 𝕜 _
  · apply compactEntries_injective (𝕜 := 𝕜) U κ
    rw [map_mul, compactEntries_of, unitizedMatrixOrthogonal_idem B κ m hm]

end Bost.KK.ScalarIndex
