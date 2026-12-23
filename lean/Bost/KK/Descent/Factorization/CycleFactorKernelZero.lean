module

public import Bost.KK.Descent.Factorization.CycleFactorKernelRep
public import Bost.KK.Descent.Factorization.CycleFactorKernelZeroGeneric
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
local notation "D" => c.E.hilbert.adjointable
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)
local notation "Pj" => cycleCorner c hc
local notation "p" => cycleCornerQuotient c hc
local notation "σ" => cycleCornerSplit c hc
local notation "j" => CornerMultiplier.cornerInclusion (cycleCorner c hc)
local notation "J" => Kernel.obj (cycleCornerQuotient c hc)
local notation "ι" => Kernel.incl (cycleCornerQuotient c hc)
local notation "r" => Kernel.splitRetract (cycleCornerQuotient c hc) (cycleCornerSplit c hc) (cycleCornerQuotient_split c hc)
local notation "λ₀" => cls (comparisonCycle c hc)

local instance cycleFactorKernelZeroCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false



def comparisonKernelZero : (J).Cycle Y :=
  zeroCompactCycle (comparisonKernelCycle c hc) (comparisonKernel_rep_compact c hc s)

theorem comparisonKernelZero_class :
    cls (comparisonKernelCycle c hc)=cls (comparisonKernelZero c hc s) :=
  zeroCompactCycle_class (comparisonKernelCycle c hc) (comparisonKernel_rep_compact c hc s)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonKernelZero_op : (comparisonKernelZero c hc s).operator=0 :=
  zeroCompactCycle_op (comparisonKernelCycle c hc) (comparisonKernel_rep_compact c hc s)

end Bost.KK.Factorization
