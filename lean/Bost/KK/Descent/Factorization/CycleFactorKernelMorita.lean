module

public import Bost.KK.Descent.Factorization.EndpointZeroCycle
public import Bost.KK.Descent.Factorization.CycleFactorKernelPullback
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

local instance cycleFactorKernelMoritaCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

section Generic

variable {A B : Obj.{u} 𝕜 G} (C : CornerData B)
  (f : EquivHom A (compactObj C.E))

local instance kernelMoritaGenericCStar : Fact (IsCStar 𝕜 B.alg.carrier) := ⟨B.admissible.2.1⟩

def kernelMoritaPullback : A.Cycle B :=
  kernelPullbackCycle (A:=compactObj C.E) (B:=B) (Z:=A) C.moritaCycle f

def kernelSumCycle (d z : A.Cycle B) : A.Cycle B :=
  sumCycleC d (sumCycleC z z)

theorem kernelSumCycle_class (d z : A.Cycle B) (hz : cls z=0) :
    cls (kernelSumCycle d z)=cls d := by
  rw [kernelSumCycle,← cls_add_cls,← cls_add_cls,hz,add_zero,add_zero]

end Generic

def comparisonKernelMoritaCycle : (J).Cycle Y :=
  kernelMoritaPullback (A:=J) (B:=Y) s.cornerData (cycleKernelCompact c hc s)

def comparisonKernelSum : (J).Cycle Y :=
  kernelSumCycle (A:=J) (B:=Y) (comparisonKernelMoritaCycle c hc s) (zeroOpCycle c J).opposite

theorem comparisonKernelSum_class :
    cls (comparisonKernelSum c hc s)=cls (comparisonKernelMoritaCycle c hc s) := by
  have hz : cls (zeroOpCycle c J).opposite=0 := by
    rw [show cls (zeroOpCycle c J).opposite= -cls (zeroOpCycle c J) from rfl,zeroOpCycle_class,neg_zero]
  exact kernelSumCycle_class (comparisonKernelMoritaCycle c hc s) (zeroOpCycle c J).opposite hz

end Bost.KK.Factorization
