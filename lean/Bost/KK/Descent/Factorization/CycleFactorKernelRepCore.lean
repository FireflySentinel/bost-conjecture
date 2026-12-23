module

public import Bost.KK.Descent.Factorization.CycleComparison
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

local instance cycleFactorKernelRepCoreCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

def comparisonKernelInclusion : EquivHom (J) (cycleObject c hc) := (ι).comp j

abbrev comparisonKernelCycle : (J).Cycle Y :=
  kernelPullbackCycle (A:=cycleObject c hc) (B:=Y) (Z:=J)
    (comparisonCycle c hc) (comparisonKernelInclusion c hc)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem comparisonKernel_repMatrix_aux (b : cycleAlgebra c hc) (hb : b.val.1=0) :
    comparisonRepMatrix c hc b = comparisonRep b.val.2 0 0 0 0 := by
  let f (z : compact (Matrix2.E X)) :=
    comparisonRep b.val.2 (evenRep c (Matrix2.entry X z 0 0)) (evenRep c (Matrix2.entry X z 0 1))
      (evenRep c (Matrix2.entry X z 1 0)) (evenRep c (Matrix2.entry X z 1 1))
  have h : comparisonRepMatrix c hc b = f b.val.1 := comparisonRepMatrix_apply c hc b
  have hz : f 0 = comparisonRep b.val.2 0 0 0 0 := by
    dsimp only [f]
    simp only [Matrix2.entry_zero,evenRep_zero]
  exact h.trans ((congrArg f hb).trans hz)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonKernel_repMatrix (a : (J).alg.carrier) :
    comparisonRepMatrix c hc ((comparisonKernelInclusion c hc).toHom a) = comparisonRep a.val.val.val.2 0 0 0 0 := by
  let b : cycleAlgebra c hc := a.val.val
  have hb : b.val.1=0 := cycleKernel_matrix_zero c hc a
  exact comparisonKernel_repMatrix_aux c hc b hb

end Bost.KK.Factorization
