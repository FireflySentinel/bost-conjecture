module

public import Bost.Almost.AugmentedCycle
public import Bost.Almost.TriangularContractible

@[expose] public section

noncomputable section
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open ContinuousLinearMap

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [MulAction Q V] (C : Chart V Q)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.regionA s 0 p) (hq : q ≠ ∞)

local notation "𝓔" => C.augmentedPair (q := q) hz
local notation "U" => C.augmentedCovariance hz hq
local notation "D" => C.augmentedPairD (q := q) hz
local notation "J" => C.augmentedPairJ (q := q) hz
local notation "F" => C.augmentedOperator (q := q) hz
local notation "Γ" => C.augmentedGrade (q := q) hz
local notation "d" => Bost.Analytic.BanachPair.moduleOperator 𝓔 D (C.augmentedPairD_module hz)
local notation "j" => Bost.Analytic.BanachPair.moduleOperator 𝓔 J (C.augmentedPairJ_module hz)
local notation "γ" => Bost.Analytic.BanachPair.moduleOperator 𝓔 Γ (C.augmentedGrade_module hz)
local notation "hr" => C.region_of_regionA_zero hz

omit [IsTopologicalGroup Q] in
include hz in
theorem augmentedDifferential_square : d*d = 0 := by
  apply Subtype.ext
  apply (𝓔).operatorComponents_injective
  change composeOperator D D = 0
  exact Prod.ext (graphDifferential_square (C.EhatLA s 0 p q) (C.mem_EhatLA_d hz))
    (graphDifferential_square (C.EhatA s 0 p) (C.mem_EhatA_d hz))

omit [IsTopologicalGroup Q] in
include hz in
theorem augmentedContraction_identity : d*j+j*d = 1 := by
  apply Subtype.ext
  apply (𝓔).operatorComponents_injective
  change composeOperator D J + composeOperator J D = operatorId 𝓔
  apply Prod.ext
  · change C.augmentedLeftContraction hz * C.augmentedLeftDifferential hz + C.augmentedLeftDifferential hz * C.augmentedLeftContraction hz = 1
    rw [add_comm]
    exact graphContraction_identity (C.EhatLA s 0 p q) (C.JAtop s 0 p q) (C.mem_EhatLA_d hz) (C.JAtop_mem_EhatLA hz)
  · exact graphContraction_identity (C.EhatA s 0 p) (C.JAop s 0 p) (C.mem_EhatA_d hz) (C.JAop_mem_EhatA hz)

omit [IsTopologicalGroup Q] in
include hz in
theorem augmentedDifferential_odd : γ*d = -(d*γ) := by
  apply Subtype.ext
  apply (𝓔).operatorComponents_injective
  change composeOperator Γ D = -composeOperator D Γ
  apply Prod.ext
  · have h := graphGrading_d (C.EhatLA s 0 p q) (C.hatGrading (-s) q) (C.hatGrading_EhatLA hr) (C.mem_EhatLA_d hz)
    change C.augmentedLeftDifferential hz * C.augmentedLeftGrade hz = -(C.augmentedLeftGrade hz * C.augmentedLeftDifferential hz)
    exact (neg_neg _).symm.trans (congrArg Neg.neg h).symm
  · exact graphGrading_d (C.EhatA s 0 p) (C.hatGrading s p) (C.augmentedRightGrade_mem hz) (C.mem_EhatA_d hz)

omit [IsTopologicalGroup Q] in
include hz in
theorem augmentedContraction_odd : γ*j = -(j*γ) := by
  apply Subtype.ext
  apply (𝓔).operatorComponents_injective
  change composeOperator Γ J = -composeOperator J Γ
  apply Prod.ext
  · have h := graphGrading_J (C.EhatLA s 0 p q) (C.hatGrading (-s) q) (C.hatGrading_EhatLA hr)
      (C.JAtop s 0 p q) (C.JAtop_mem_EhatLA hz) (C.JAtop_zero_grade hz)
    change C.augmentedLeftContraction hz * C.augmentedLeftGrade hz = -(C.augmentedLeftGrade hz * C.augmentedLeftContraction hz)
    exact (neg_neg _).symm.trans (congrArg Neg.neg h).symm
  · exact graphGrading_J (C.EhatA s 0 p) (C.hatGrading s p) (C.augmentedRightGrade_mem hz)
      (C.JAop s 0 p) (C.JAop_mem_EhatA hz) (C.JAop_zero_grade hz)

theorem augmentedGraphCycle_zero : (C.augmentedGraphCycle hz hq).toKK =
    (BanachCycle.zero (IsometricAction.trivial : IsometricAction ℂ Q ℂ)
      (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (C.graphLength (s := s))).toKK := by
  exact contractible_complex_zero (C.augmentedGraphCycle hz hq) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) d j (C.augmentedDifferential_square hz) (C.augmentedContraction_identity hz)
    (C.augmentedD_invariant hz hq) (C.augmentedJDefect_compact hz hq) (C.augmentedJDefect_continuous hz hq)
    (C.augmentedF_formula hz).symm (C.augmentedF_square hz) (C.augmentedDifferential_odd hz) (C.augmentedContraction_odd hz)

end Bost.Lafforgue.Chart
