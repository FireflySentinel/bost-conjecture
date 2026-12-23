module

public import Bost.Almost.DiracCliffordDefectGraphData

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace ZeroAtInfty

namespace Bost.Lafforgue.Dirac

def GradedCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F A B : E →L[ℂ] E) : Prop :=
  IsCompactOperator (F*A-B*F)

theorem map_neg_of_add_hom {D E F : Type*} [AddGroup D] [AddGroup E] [FunLike F D E]
    [AddMonoidHomClass F D E] (R : F) (x : D) : R (-x) = -R x :=
  _root_.map_neg R x

theorem gradedCompact_of_split {D E R S : Type*} [AddCommGroup D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FunLike R D (E →L[ℂ] E)] [AddMonoidHomClass R D (E →L[ℂ] E)]
    [FunLike S D D] [AddMonoidHomClass S D D]
    (F : E →L[ℂ] E) (ρ : R) (γ : S) (e o g : D) (h : e+o=g)
    (he : GradedCompact F (ρ e) (ρ (γ e))) (ho : GradedCompact F (ρ o) (ρ (γ o))) :
    GradedCompact F (ρ g) (ρ (γ g)) :=
  compact_graded_add F (ρ e) (ρ (γ e)) (ρ o) (ρ (γ o)) (ρ g) (ρ (γ g))
    ((map_add ρ e o).symm.trans (congrArg ρ h))
    ((map_add ρ (γ e) (γ o)).symm.trans (congrArg ρ ((map_add γ e o).symm.trans (congrArg γ h)))) he ho

end Bost.Lafforgue.Dirac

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
local instance cliffordDGCExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordDGCInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordDGCComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance cliffordDGCNormedAdd : NormedAddCommGroup H := inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordDGCComplex : NormedSpace ℂ H := inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordDGCReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordDGCL2NormedAdd : NormedAddCommGroup L2 := MeasureTheory.Lp.instNormedAddCommGroup
local instance cliffordDGCL2Complex : NormedSpace ℂ L2 := MeasureTheory.Lp.instNormedSpace
local instance cliffordDGCEndRing : NormedRing (L2 →L[ℂ] L2) := ContinuousLinearMap.toNormedRing
local instance cliffordDGCEndNormedAdd : NormedAddCommGroup (L2 →L[ℂ] L2) := ContinuousLinearMap.toNormedAddCommGroup
local instance cliffordDGCEndAdd : AddCommGroup (L2 →L[ℂ] L2) := ContinuousLinearMap.addCommGroup
local instance cliffordDGCEndAddGroup : AddGroup (L2 →L[ℂ] L2) := (cliffordDGCEndAdd C).toAddGroup
local instance cliffordDGCEndNeg : Neg (L2 →L[ℂ] L2) := ContinuousLinearMap.neg
local instance cliffordDGCEndSub : Sub (L2 →L[ℂ] L2) := ContinuousLinearMap.sub
local instance cliffordDGCEndPlus : Add (L2 →L[ℂ] L2) := ContinuousLinearMap.add
local instance cliffordDGCEndMul : Mul (L2 →L[ℂ] L2) := ContinuousLinearMap.instMul
local instance cliffordDGCOpNormedAdd : NormedAddCommGroup (H →L[ℂ] H) := ContinuousLinearMap.toNormedAddCommGroup
local instance cliffordDGCOpComplex : NormedSpace ℂ (H →L[ℂ] H) := ContinuousLinearMap.toNormedSpace
local instance cliffordDGCOpReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _
local instance cliffordDGCFibre : CStarAlgebra CF := cliffordFibreCStar V
local instance cliffordDGCFibreNonUnital : NonUnitalCStarAlgebra CF :=
  @CStarAlgebra.toNonUnitalCStarAlgebra CF (cliffordFibreCStar V)
local instance cliffordDGCFibreRing : NonUnitalNormedRing CF := cliffordDGCFibreNonUnital.toNonUnitalNormedRing
local instance cliffordDGCFibreAdd : NormedAddCommGroup CF := @NonUnitalNormedRing.toNormedAddCommGroup CF cliffordDGCFibreRing
local instance cliffordDGCFibreComplex : NormedSpace ℂ CF := cliffordDGCFibreNonUnital.toNormedSpace
local instance cliffordDGCFibreReal : NormedSpace ℝ CF := cliffordFibreRealNormedSpace V
local instance cliffordDGCSection : NonUnitalCStarAlgebra CS := inferInstance
local instance cliffordDGCSectionRing : NonUnitalNormedRing CS := cliffordDGCSection.toNonUnitalNormedRing
local instance cliffordDGCSectionNormedAdd : NormedAddCommGroup CS := @NonUnitalNormedRing.toNormedAddCommGroup CS cliffordDGCSectionRing
local instance cliffordDGCSectionComplex : NormedSpace ℂ CS := cliffordDGCSection.toNormedSpace
local instance cliffordDGCSectionAdd : AddCommGroup CS := cliffordDGCSectionNormedAdd.toAddCommGroup
local instance cliffordDGCSectionPlus : Add CS := cliffordDGCSectionAdd.toAddCommMonoid.toAddMonoid.toAddZeroClass.toAdd
local instance cliffordDGCSectionAddGroup : AddGroup CS := cliffordDGCSectionAdd.toAddGroup
local instance cliffordDGCSectionNeg : Neg CS := cliffordDGCSectionAdd.toAddGroup.toSubNegMonoid.toNeg

variable {s : ℝ} (hs : C.region s 2)
local notation "D0" => C.unweightedDirac hs
local notation "hD0" => C.unweightedDirac_selfAdjoint hs
local notation "ρ" => C.cliffordMultiply
local notation "F0" => (@Dirac.btr L2 (cliffordDGCL2NormedAdd C) (cliffordDGCInner C) (cliffordDGCComplete C) D0 hD0)

theorem unweightedBtr_cliffordHomogeneous_compact (hCore : C.unweightedTestGraphCore hs) (f : CS) (hf : CliffordSmoothSection f)
    (h : ρ (Γ f) = ρ f ∨ ρ (Γ f) = -ρ f) :
    GradedCompact F0 (ρ f) (ρ (Γ f)) :=
  btr_gradedCompact_of_sign hD0 C.deRhamParityOperator (ρ f) (ρ (Γ f)) (C.cliffordDiracBounded f hf)
    C.deRhamHilbertParityOperator_sq (C.unweightedDirac_anticommute_parity hs)
    (C.cliffordDiracBounded_domain hs hCore f hf) (C.cliffordDiracBounded_compact_res hs f hf) h

theorem unweightedBtr_cliffordGraded_compact_of_core (hCore : C.unweightedTestGraphCore hs) (f : CS) :
    GradedCompact F0 (ρ f) (ρ (Γ f)) := by
  have hh (g : CS) (hg : CliffordSmoothSection g) : GradedCompact F0 (ρ g) (ρ (Γ g)) := by
    let e := cliffordEvenSection g
    let o := cliffordOddSection g
    let R := C.cliffordRepresentation
    have hγe : ρ (Γ e) = ρ e := congrArg (fun a : CS => ρ a) (cliffordEvenSection_grade g)
    have hγo : ρ (Γ o) = -ρ o := (congrArg (fun a : CS => ρ a) (cliffordOddSection_grade g)).trans (map_neg_of_add_hom R o)
    have he := C.unweightedBtr_cliffordHomogeneous_compact hs hCore e (cliffordEvenSection_smooth hg) (Or.inl hγe)
    have ho := C.unweightedBtr_cliffordHomogeneous_compact hs hCore o (cliffordOddSection_smooth hg) (Or.inr hγo)
    have h : e+o=g := cliffordEvenSection_add_oddSection g
    have hh := gradedCompact_of_split F0 R Γ e o g h he ho
    exact hh
  have h := C.cliffordGradedCommutator_compact_of_smooth F0 hh f
  exact h

end Bost.Lafforgue.Chart
