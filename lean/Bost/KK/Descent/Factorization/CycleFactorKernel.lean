module

public import Bost.KK.Descent.Factorization.CycleFactorKernelEquiv
public import Bost.KK.Descent.Factorization.CycleFactorKernelEquivClass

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

local instance cycleFactorKernelCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

theorem comparisonKernel_class :
    ofHom ((ι).comp j) ≫ λ₀ =
      ofHom (cycleKernelCompact c hc s) ≫ cls (s.cornerData.moritaCycle) := by
  calc
    _ = cls (comparisonKernelCycle c hc) := left_hom_class (comparisonKernelInclusion c hc) (comparisonCycle c hc) (comparisonOp_star c)
    _ = cls (comparisonKernelZero c hc s) := comparisonKernelZero_class c hc s
    _ = cls (comparisonKernelSum c hc s) := (kernelCycleEquivClass (A:=J) (B:=Y) (comparisonKernelEquiv c hc s)).symm
    _ = cls (comparisonKernelMoritaCycle c hc s) := comparisonKernelSum_class c hc s
    _ = _ := (left_hom_class (cycleKernelCompact c hc s) (s.cornerData.moritaCycle) (star_zero _)).symm

end Bost.KK.Factorization
