module

public import Bost.Almost.GradedGammaHomotopy
public import Bost.Analytic.GradedExteriorCycle
public import Bost.Almost.UniverseZeroCycle
public import Bost.Almost.GammaVanishing

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

universe w

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    (c : ContinuousKasparovCycle.{_,0,_,_,w} α β)

def toTrivialGraded : GradedKasparovCycle.{w}
    (CoefficientGrading.trivial α) (CoefficientGrading.trivial β) where
  E := c.E
  countablyGenerated := c.countablyGenerated
  grading := gradingLinearIsometry c
  grading_square := grading_action_square c
  grading_right := (c.E.hilbert.isAdjoint_star c.grading).rightLinear
  grading_inner := grading_preserves_inner c
  grading_equivariant := grading_action_equivariant c
  representation := c.representation
  representation_star := c.representation_star
  representation_bound := c.representation_bound
  representation_grade a := DFunLike.congr_fun (c.representation_even a)
  representation_equivariant := c.representation_equivariant
  operator := c.operator
  operator_odd := DFunLike.congr_fun (congrArg Subtype.val c.operator_odd)
  compact_commutator := c.compact_commutator
  compact_square := c.compact_square
  compact_adjoint := c.compact_adjoint
  compact_equivariance := c.compact_equivariance
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect := c.continuous_equivariance_defect

@[simp] theorem toTrivialGraded_toContinuousKasparovCycle :
    c.toTrivialGraded.toContinuousKasparovCycle = c := by
  cases c
  rfl

end Bost.Analytic.ContinuousKasparovCycle

namespace Bost.Almost

open Bost.KK Bost.KK.External Bost.Analytic CategoryTheory

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [Group Q] [TopologicalSpace Q]
    (π : G →* Q) (hπ : Continuous π) (N : Obj.{0} ℂ G)
    (c : ContinuousKasparovCycle.{_,_,_,_,0} (Bost.Lafforgue.trivialComplexAction Q)
      (Bost.Lafforgue.trivialComplexAction Q))

local notation "ν" => N.alg.action
local notation "α" => Bost.Lafforgue.trivialComplexAction G
local notation "β" => minimalAction (α) (ν)
local notation "d" => c.pullbackGroupAs π hπ (α) (fun _ _ => rfl)
local notation "K" => CoefficientGrading.trivial (β)

set_option backward.isDefEq.respectTransparency false in
theorem gammaProduct_eq_zero_of_gradedClass
    {z : GradedKasparovCycle.{1} (K) (K)}
    (hR : GradedClassRel ((d).exterior (ν)).toTrivialGraded z)
    (hZ : Subsingleton z.E.hilbert.V) : gammaProduct π hπ N c = 0 := by
  have hE := gradedScalarExterior_class_eq (ν) hR
  rw [ContinuousKasparovCycle.toTrivialGraded_toContinuousKasparovCycle] at hE
  let : Subsingleton (scalarExteriorTransport (ν) z.toContinuousKasparovCycle).E.hilbert.V := hZ
  have hS : Subsingleton (shrinkCycle.{0} (scalarExteriorTransport (ν)
      z.toContinuousKasparovCycle)).E.hilbert.V :=
    (moduleIso.{0} (scalarExteriorTransport (ν) z.toContinuousKasparovCycle).E.hilbert).injective.subsingleton
  exact ((scalarExteriorClass (ν) (d)).symm.trans hE).trans
    (zeroCycle_class_of_subsingleton _ hS)

end Bost.Almost
