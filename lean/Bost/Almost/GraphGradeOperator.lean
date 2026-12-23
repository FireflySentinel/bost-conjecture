module

public import Bost.Almost.GradeAction
public import Bost.Almost.GraphCovariance
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.Chart

section Abstract

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (D : Submodule ℂ (X × X)) (G : X →L[ℂ] X) (hG : ∀ x ∈ D, (G x.1,-G x.2) ∈ D)

def graphGrading : D →L[ℂ] D := ((G.prodMap (-G)).comp D.subtypeL).codRestrict D fun x => hG x.val x.property

@[simp] theorem graphGrading_val (x : D) : (graphGrading D G hG x).val = (G x.val.1,-G x.val.2) := rfl

theorem graphGrading_square (h : ∀ x, G (G x) = x) : graphGrading D G hG * graphGrading D G hG = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (G (G x.val.1),-G (-G x.val.2)) = x.val
  rw [map_neg,neg_neg,h,h]

theorem graphGrading_d (hD : ∀ x ∈ D, (x.2,0) ∈ D) :
    graphGrading D G hG * graphDifferential D hD = -(graphDifferential D hD * graphGrading D G hG) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (G x.val.2,-G 0) = -(-G x.val.2,(0:X))
  rw [map_zero,neg_zero]
  exact Prod.ext (neg_neg _).symm (neg_zero : -(0 : X) = 0).symm

theorem graphGrading_J (J : X →L[ℂ] X) (hJ : ∀ x ∈ D, (J x.1,x.1-J x.2) ∈ D)
    (h : ∀ x, J (G x) = -G (J x)) :
    graphGrading D G hG * graphContraction D J hJ = -(graphContraction D J hJ * graphGrading D G hG) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (G (J x.val.1),-G (x.val.1-J x.val.2)) = -(J (G x.val.1),G x.val.1-J (-G x.val.2))
  rw [map_sub,map_neg,h,h]
  apply Prod.ext
  · exact (neg_neg _).symm
  · change -(G x.val.1-G (J x.val.2)) = -(G x.val.1- - -G (J x.val.2))
    rw [neg_neg]

theorem odd_triple {R : Type*} [Ring R] (g d j : R)
    (hd : g*d = -(d*g)) (hj : g*j = -(j*g)) : g*(d+j*d*j) = -((d+j*d*j)*g) := by
  calc
    g*(d+j*d*j) = g*d + ((g*j)*d)*j := by noncomm_ring
    _ = -(d*g) + ((-(j*g))*d)*j := by rw [hd,hj]
    _ = -(d*g) - j*(g*d)*j := by noncomm_ring
    _ = -(d*g) - j*(-(d*g))*j := by rw [hd]
    _ = -(d*g) + (j*d)*(g*j) := by noncomm_ring
    _ = -(d*g) + (j*d)*(-(j*g)) := by rw [hj]
    _ = -((d+j*d*j)*g) := by noncomm_ring

theorem graphGrading_F (hD : ∀ x ∈ D, (x.2,0) ∈ D) (J : X →L[ℂ] X)
    (hJ : ∀ x ∈ D, (J x.1,x.1-J x.2) ∈ D) (h : ∀ x, J (G x) = -G (J x)) :
    graphGrading D G hG * graphFredholm D J hD hJ = -(graphFredholm D J hD hJ * graphGrading D G hG) := by
  let g := graphGrading D G hG
  let d := graphDifferential D hD
  let j := graphContraction D J hJ
  change g*(d+j*d*j) = -((d+j*d*j)*g)
  have hd : g*d = -(d*g) := graphGrading_d D G hG hD
  have hj : g*j = -(j*g) := graphGrading_J D G hG J hJ h
  exact odd_triple g d j hd hj

end Abstract

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.regionA s 0 p)

local notation "hr" => C.region_of_regionA_zero hz

include hz in
theorem augmentedRightGrade_mem (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) (hx : x ∈ C.EhatA s 0 p) :
    (C.hatGrading s p x.1,-C.hatGrading s p x.2) ∈ C.EhatA s 0 p :=
  (C.mem_EhatA_zero_iff _).2 (C.hatGrading_Ehat hr x ((C.mem_EhatA_zero_iff _).1 hx))

def augmentedRightGrade : C.EhatA s 0 p →L[ℂ] C.EhatA s 0 p :=
  graphGrading _ (C.hatGrading s p) (C.augmentedRightGrade_mem hz)

def augmentedLeftGrade : C.EhatLA s 0 p q →L[ℂ] C.EhatLA s 0 p q :=
  graphGrading _ (C.hatGrading (-s) q) (C.hatGrading_EhatLA hr)

def augmentedGrade : (C.augmentedPair (q := q) hz).Operator := by
  change (C.EhatLA s 0 p q →L[ℂ] C.EhatLA s 0 p q) × (C.EhatA s 0 p →L[ℂ] C.EhatA s 0 p)
  exact (C.augmentedLeftGrade hz,C.augmentedRightGrade hz)

set_option backward.isDefEq.respectTransparency false in
theorem augmentedGrade_module : (C.augmentedPair (q := q) hz).IsModuleOperator (C.augmentedGrade hz) := by
  constructor
  · intro a y
    change C.augmentedLeftGrade hz (a • y) = a • C.augmentedLeftGrade hz y
    exact map_smul _ _ _
  · intro a x
    change C.augmentedRightGrade hz (a • x) = a • C.augmentedRightGrade hz x
    exact map_smul _ _ _
  · intro (y : C.EhatLA s 0 p q) (x : C.EhatA s 0 p)
    change (1/2 : ℂ) * C.hatPair (C.hatGrading (-s) q y.val.1) x.val.1 =
      (1/2 : ℂ) * C.hatPair y.val.1 (C.hatGrading s p x.val.1)
    exact congrArg ((1/2 : ℂ) * ·) (C.hatGrading_pair y.val.1 x.val.1)

end Bost.Lafforgue.Chart
