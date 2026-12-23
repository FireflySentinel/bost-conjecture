module

public import Bost.KK.Bott11.ProductConnection
public import Bost.KK.Bott11.DiracCycle
public import Bost.KK.Bott11.Osc.ProductPositive

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)

local instance bottDiracFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

theorem bott_dirac_product :
    KasparovCycle.IsKasparovProduct (bottCycle X).toKasparovCycle (diracCycle X).toKasparovCycle
      (Osc.oscillatorCycle X).toKasparovCycle := by
  refine ⟨star_bottOperator X, diracOp_star X,
    BottScalarCycle.operator_star_amp X Osc.HZ Osc.operatorData, creation X,
    creation_inner X, creation_dense X, creation_rep X, creation_grade X,
    creation_act X Osc.vacuum Osc.norm_vacuum,
    connection_all X,
    matrixAmp X Osc.HZ Osc.clifford, lift_all X, Osc.product_positive X⟩

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem bottClass_diracClass : bottClass X ≫ diracClass X = 𝟙 X := by
  change cls (bottCycle X) ≫ cls (diracCycle X) = 𝟙 X
  rw [comp_eq_of_isKasparovProduct (bottCycle X) (diracCycle X) (Osc.oscillatorCycle X)
    (bott_dirac_product X), Osc.oscillator_class]

end Bost.KK.Bott11
