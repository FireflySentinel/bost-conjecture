module

public import Bost.Almost.DiracCliffordDefectGraph
public import Bost.Almost.DiracCliffordTestCore

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace ZeroAtInfty

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V,CF)
local notation "Γ" => cliffordSectionGrade (V := V)
local instance cliffordFinalExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordFinalInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordFinalComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance cliffordFinalNormedAdd : NormedAddCommGroup H := inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordFinalComplex : NormedSpace ℂ H := inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordFinalL2NormedAdd : NormedAddCommGroup L2 := MeasureTheory.Lp.instNormedAddCommGroup
local instance cliffordFinalFibre : CStarAlgebra CF := cliffordFibreCStar V
local instance cliffordFinalFibreNonUnital : NonUnitalCStarAlgebra CF :=
  @CStarAlgebra.toNonUnitalCStarAlgebra CF (cliffordFibreCStar V)
local instance cliffordFinalFibreRing : NonUnitalNormedRing CF := cliffordFinalFibreNonUnital.toNonUnitalNormedRing
local instance cliffordFinalFibreAdd : NormedAddCommGroup CF := @NonUnitalNormedRing.toNormedAddCommGroup CF cliffordFinalFibreRing
local instance cliffordFinalFibreComplex : NormedSpace ℂ CF := cliffordFinalFibreNonUnital.toNormedSpace
local instance cliffordFinalSection : NonUnitalCStarAlgebra CS := inferInstance
local instance cliffordFinalSectionRing : NonUnitalNormedRing CS := cliffordFinalSection.toNonUnitalNormedRing
local instance cliffordFinalSectionNormedAdd : NormedAddCommGroup CS := @NonUnitalNormedRing.toNormedAddCommGroup CS cliffordFinalSectionRing

variable {s : ℝ} (hs : C.region s 2)
local notation "D0" => C.unweightedDirac hs
local notation "hD0" => C.unweightedDirac_selfAdjoint hs
local notation "ρ" => C.cliffordMultiply
local notation "F0" => (@Dirac.btr L2 (cliffordFinalL2NormedAdd C) (cliffordFinalInner C) (cliffordFinalComplete C) D0 hD0)

theorem unweightedTestGraphCore_true : C.unweightedTestGraphCore hs :=
  C.unweightedDirac_testGraph_core hs

theorem unweightedBtr_cliffordGraded_compact (f : CS) :
    GradedCompact F0 (ρ f) (ρ (Γ f)) :=
  C.unweightedBtr_cliffordGraded_compact_of_core hs (C.unweightedTestGraphCore_true hs) f

end Bost.Lafforgue.Chart
