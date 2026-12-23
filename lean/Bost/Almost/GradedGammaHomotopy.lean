module

public import Bost.Almost.ScalarExteriorClass
public import Bost.Almost.GradedPullback
public import Bost.Analytic.GradedHomotopy
public import Bost.KK.Graded.Ordinary
public import Bost.KK.External.PathTransport

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External TopologicalSpace
open scoped unitInterval

namespace Bost.Analytic

universe w

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

local notation "κ" => CoefficientGrading.trivial α
local notation "κB" => CoefficientGrading.trivial β

omit [TopologicalSpace G] in
theorem trivial_sectionGrade :
    ((κB).sectionGrading (J := I)).grade =
      (CoefficientGrading.trivial (sectionAction (J := I) β)).grade :=
  NonUnitalStarAlgHom.ext fun _ => ContinuousMap.ext fun _ => rfl

noncomputable def GradedKasparovHomotopy.toContinuous
    {c d : GradedKasparovCycle.{w} (κ) (κB)} (h : GradedKasparovHomotopy c d) :
    ContinuousKasparovHomotopy c.toContinuousKasparovCycle d.toContinuousKasparovCycle where
  pathCycle := (h.pathCycle.regrade rfl trivial_sectionGrade).toContinuousKasparovCycle
  start :=
    { map := h.start.map
      dense := h.start.dense
      right := h.start.right
      inner := h.start.inner
      action := h.start.action
      grading := h.start.grading
      representation := h.start.representation
      operator := h.start.operator }
  finish :=
    { map := h.finish.map
      dense := h.finish.dense
      right := h.finish.right
      inner := h.finish.inner
      action := h.finish.action
      grading := h.finish.grading
      representation := h.finish.representation
      operator := h.finish.operator }

end Bost.Analytic

namespace Bost.Almost

open OAI.WeakPureInfiniteness

variable {G : Type*} [Group G] [TopologicalSpace G]
    {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

local notation "α" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance : (α).PreservesStar := ⟨fun _ _ => rfl⟩
local notation "β" => minimalAction (α) ν
local notation "E" => rawScalarCoefficientEquiv N

universe w

theorem scalarExterior_quotient_map
    {c d : ContinuousKasparovCycle.{_,0,_,_,w} (β) (β)}
    (h : Relation.EqvGen (fun c d => Nonempty (ContinuousKasparovHomotopy c d)) c d) :
    Quotient.mk (continuousKasparovHomotopySetoid ν ν) (shrinkCycle.{0} (scalarExteriorTransport ν c)) =
      Quotient.mk _ (shrinkCycle.{0} (scalarExteriorTransport ν d)) := by
  induction h with
  | rel _ _ h =>
      exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨smallHomotopy (transportHomotopy (E) (rawScalarCoefficientEquiv_equivariant N ν)
        (rawScalarUnit N) (rawScalarUnit_equivariant N ν) h.some)⟩)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem gradedScalarExterior_class_eq
    {c d : GradedKasparovCycle.{w} (CoefficientGrading.trivial (β)) (CoefficientGrading.trivial (β))}
    (h : GradedClassRel c d) :
    Quotient.mk (continuousKasparovHomotopySetoid ν ν)
      (shrinkCycle.{0} (scalarExteriorTransport ν c.toContinuousKasparovCycle)) =
    Quotient.mk _ (shrinkCycle.{0} (scalarExteriorTransport ν d.toContinuousKasparovCycle)) := by
  induction h with
  | rel _ _ h => exact scalarExterior_quotient_map ν (Relation.EqvGen.rel _ _ ⟨h.some.toContinuous⟩)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Bost.Almost
