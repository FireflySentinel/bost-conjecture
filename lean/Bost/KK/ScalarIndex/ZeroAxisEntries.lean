module

public import Bost.KK.ScalarIndex.MatrixCompactMap
public import Bost.KK.ScalarIndex.HaarSingleton

@[expose] public noncomputable section

attribute [-instance] Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra

open TopologicalSpace CategoryTheory Matrix WithLp Bost.TopK Bost.Spec Bost.Finite Bost.KTheory
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar Factorization Criterion.Universal _root_.Bost.KK.Group

universe u

variable {𝕜 : Type} [RCLike 𝕜]

abbrev EntriesHom (Z : Obj.{u} 𝕜 singletonGroup) (C : Type u) [NonUnitalNormedRing C]
    [NormedSpace 𝕜 C] (κ : Type) [Fintype κ] :=
  Z.alg.carrier →ₙₐ[𝕜] Matrix κ κ C

def compactEntries (C : Type u) [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
    [NormedSpace 𝕜 C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
    [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [SeparableSpace C] (κ : Type) [Fintype κ]
    [DecidableEq κ] :
    EntriesHom (freeCompactObj (𝕜 := 𝕜) (G := singletonGroup) C κ) C κ :=
  (compactMatrixEquiv (𝕜 := 𝕜) (G := singletonGroup) C κ).symm.toNonUnitalStarAlgHom.toNonUnitalAlgHom

theorem compactEntries_apply (C : Type u) [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
    [NormedSpace 𝕜 C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
    [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [SeparableSpace C] (κ : Type) [Fintype κ]
    [DecidableEq κ] (T : (freeCompactObj (𝕜 := 𝕜) (G := singletonGroup) C κ).alg.carrier)
    (i j : κ) : compactEntries C κ T i j = compactMatrixEntry C κ T i j := by
  change (compactMatrixEquiv (𝕜 := 𝕜) (G := singletonGroup) C κ).symm T i j = _
  rw [compactMatrixEquiv_symm]

theorem compactEntries_of (C : Type u) [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
    [NormedSpace 𝕜 C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
    [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [SeparableSpace C] (κ : Type) [Fintype κ]
    [DecidableEq κ] (a : Matrix κ κ C) :
    compactEntries C κ (compactOfMatrix (𝕜 := 𝕜) (G := singletonGroup) C κ a) = a := by
  apply Matrix.ext
  intro i j
  rw [compactEntries_apply, compactMatrixEntry_of]

theorem compactEntries_injective (C : Type u) [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
    [NormedSpace 𝕜 C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
    [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [SeparableSpace C] (κ : Type) [Fintype κ]
    [DecidableEq κ] : Function.Injective (compactEntries (𝕜 := 𝕜) C κ) := by
  intro a b h
  have he : compactMatrixEntry C κ a = compactMatrixEntry C κ b := by
    apply Matrix.ext
    intro i j
    rw [← compactEntries_apply, ← compactEntries_apply, h]
  exact (compactOfMatrix_entry C κ a).symm.trans
    ((congrArg (compactOfMatrix C κ) he).trans (compactOfMatrix_entry C κ b))

end Bost.KK.ScalarIndex
