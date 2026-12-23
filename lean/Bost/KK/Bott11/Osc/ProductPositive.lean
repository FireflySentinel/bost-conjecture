module

public import Bost.KK.Bott11.Osc.Cycle
public import Bost.KK.Bott11.Osc.Positive
public import Bost.KK.BottScalarPositive

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace

namespace Bost.KK.Bott11.Osc

open Analytic Statement Criterion.Universal BottScalarCycle

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "L" => HilbertTensor.hilb (selfHilbertModule (𝕜 := ℝ) (B := X.alg.carrier)) HZ

local instance : Fact (IsCStar ℝ X.alg.carrier) := ⟨X.admissible.2.1⟩

theorem product_positive (a : X.alg.carrier) :
    ∃ k ∈ (L).compactOperators, KasparovCycle.IsPositiveOperator («M» := (L))
      (representation X HZ a * ((matrixAmp X HZ clifford).val * (matrixAmp X HZ operator).val +
        (matrixAmp X HZ operator).val * (matrixAmp X HZ clifford).val) *
          representation X HZ (star a) + k) :=
  amp_positive_mod_compact X HZ clifford operator correction correction_compact
    operator_positive a

end Bost.KK.Bott11.Osc
