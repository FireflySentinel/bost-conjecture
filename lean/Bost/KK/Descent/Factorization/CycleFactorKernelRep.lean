module

public import Bost.KK.Descent.Factorization.CycleFactorKernelRepCore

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

local instance cycleFactorKernelRepCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

private theorem matrix_single_compact
    {𝕜' : Type} [RCLike 𝕜'] {B' : Type*} [NonUnitalNormedRing B']
    [StarRing B'] [CStarRing B'] [NormedSpace 𝕜' B'] [StarModule 𝕜' B'] [IsScalarTower 𝕜' B' B']
    [SMulCommClass 𝕜' B' B'] [CompleteSpace B'] [Fact (IsCStar 𝕜' B')]
    (N : HilbertModule 𝕜' B') (T : N.adjointable) (h : T.val∈N.compactOperators) :
    (TripleModule.matrix N (comparisonRep T 0 0 0 0)).val∈(sumModule N (sumModule N N)).compactOperators := by
  apply TripleModule.matrix_compact
  intro i₁ i₂
  fin_cases i₁ <;> fin_cases i₂ <;>
    first | exact N.compactOperators.zero_mem | exact h

include s in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonKernel_rep_compact (a : (J).alg.carrier) :
    (comparisonKernelCycle c hc).representation a∈(W).compactOperators := by
  change (TripleModule.matrix (M) (comparisonRepMatrix c hc ((comparisonKernelInclusion c hc).toHom a))).val ∈ _
  rw [comparisonKernel_repMatrix]
  exact matrix_single_compact (M) a.val.val.val.2 ((cycleKernelCompact c hc s).toHom a).property

end Bost.KK.Factorization
