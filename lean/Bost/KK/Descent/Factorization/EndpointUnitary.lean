module

public import Bost.KK.Descent.Factorization.EndpointLocalEquiv
public import Bost.KK.Descent.Factorization.EndpointCorrection

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar _root_.Bost.KK.Group TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance endpointCycleEquivCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointCycleEquivRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

def endpointCycleEquiv : CycleEquiv (endpointCycle c).toKasparovCycle
    (comparisonOneCorrected c hc).toKasparovCycle :=
  endpointLocalEquiv c hc (comparisonOneCorrection c) (comparisonOneCorrection_odd c hc)
    (comparisonOneCorrection_left c hc) (comparisonOneCorrection_right c hc)
    (fun x => congrArg (fun T : (W).adjointable => T.val x) (comparisonOneCorrected_op c hc))

theorem comparisonOne_class :
    ofHom (cycleDiag c hc 1) ≫ cls (comparisonCycle c hc)= -cls c := by
  calc
    _ = cls (comparisonDiagCycle c hc 1) :=
      left_hom_class _ _ (comparisonOp_star c)
    _ = cls (comparisonOneCorrected c hc) :=
      localPerturbation_class (comparisonDiagCycle c hc 1) (comparisonOneCorrection c)
        (comparisonOneCorrection_odd c hc) (comparisonOneCorrection_left c hc) (comparisonOneCorrection_right c hc)
    _ = cls (endpointCycle c) := (endpointCycleEquiv c hc).mk_eq.symm
    _ = _ := endpointCycle_class c

end Bost.KK.Factorization
