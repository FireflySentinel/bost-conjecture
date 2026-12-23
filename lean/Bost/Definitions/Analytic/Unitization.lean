module

public import Mathlib.Analysis.Normed.Algebra.UnitizationL1
public import Mathlib.Topology.Algebra.Algebra

@[expose] public noncomputable section

namespace Bost.Analytic

open WithLp

variable (𝕜 : Type*) [NormedField 𝕜] {I : Type*} [NonUnitalNormedRing I] [NormedSpace 𝕜 I]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I]

abbrev BanachUnitization (I : Type*) [NonUnitalNormedRing I] [NormedSpace 𝕜 I] :=
  WithLp 1 (Unitization 𝕜 I)

def scalarQuotient : BanachUnitization 𝕜 I →A[𝕜] 𝕜 where
  toAlgHom := (Unitization.fstHom 𝕜 I).comp (unitizationAlgEquiv 𝕜).toAlgHom
  cont := by
    change Continuous (fun x : BanachUnitization 𝕜 I => (ofLp x).fst)
    exact continuous_fst.comp
      ((homeomorphProd 1 𝕜 I).continuous.comp
        (uniformEquiv_unitization_addEquiv_prod 𝕜 I).continuous)

def includeIdeal : I →ₙₐ[𝕜] BanachUnitization 𝕜 I :=
  (unitizationAlgEquiv 𝕜).symm.toAlgHom.toNonUnitalAlgHom.comp
    (Unitization.inrNonUnitalAlgHom 𝕜 I)

end Bost.Analytic
