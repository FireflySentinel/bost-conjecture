module

public import Bost.KK.Descent.Factorization.CycleFactorKernelZero
public import Bost.KK.Descent.Factorization.CycleFactorKernelMorita
public import Bost.KK.Descent.Factorization.EndpointMatrixDiag
public import Bost.KK.Descent.Factorization.CycleAlgebraFull

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar KK.Group Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local notation "M" => c.E.hilbert
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)
local notation "J" => Kernel.obj (cycleCornerQuotient c hc)

local instance cycleFactorKernelRepresentationCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonKernel_rep_eq (a : (J).alg.carrier) (x : (W).V) :
    (comparisonKernelSum c hc s).representation a x=(comparisonKernelZero c hc s).representation a x := by
  change (diagAdj (M) (sumModule (M) (M)) (a.val.val.val.2,diagAdj (M) (M) (0,0))).val x=
    (TripleModule.matrix (M) (comparisonRepMatrix c hc ((comparisonKernelInclusion c hc).toHom a))).val x
  exact congrArg (fun T : (W).adjointable => T.val x)
    ((matrix_diag_value c a.val.val.val.2 0 0).symm.trans
      (congrArg (TripleModule.matrix (M)) (comparisonKernel_repMatrix c hc a)).symm)

end Bost.KK.Factorization
