module

public import Bost.Amenable.HigsonKasparovFieldDirac
public import Bost.Amenable.HigsonKasparovDualDiracMorphism
public import Bost.Amenable.Asymptotic.FamilyAction

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace OAI.WeakPureInfiniteness
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open ContinuousField FockSpace Bost.Analytic Bost.Asymptotic Statement
open Deformation (Time zeroFilter)

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (A : AffineData H G)
  (hlinear : ∀ x,Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

def motionHomeomorph : AffineMotion A ≃ₜ H × G where
  __ := motionCoordinates A
  continuous_toFun := continuous_motionCoordinates A
  continuous_invFun := continuous_induced_rng.mpr continuous_id

include hlinear in
omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] in
theorem continuous_motionLinear (x : H) :
    Continuous fun p : AffineMotion A => (motionAffineData A).linear p x :=
  (hlinear x).comp (continuous_motionCoordinates A).snd

omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] in
theorem continuous_motionCocycle : Continuous (motionAffineData A).cocycle :=
  (continuous_motionCoordinates A).fst

omit [CompleteSpace H] [SeparableSpace H] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem fockRep_scaled (s : ℝ) (t : Time) (g : G) :
    fockRep (scaleCocycle A s) t g=fockRep (motionAffineData A) t (scaledMotion A s g) := by
  have h₁ : (motionAffineData A).cocycle (scaledMotion A s g)=(scaleCocycle A s).cocycle g := rfl
  have h₂ : (motionAffineData A).linear (scaledMotion A s g)=(scaleCocycle A s).linear g := rfl
  refine LinearIsometryEquiv.ext fun ξ => ?_
  rw [fockRep_apply,fockRep_apply,h₁,h₂]

omit [CompleteSpace H] [SeparableSpace H] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem fiberAction_scaled (s : ℝ) (t : Time) (g : G) (z : CompactFiber H) :
    fiberAction (scaleCocycle A s) t g z=
      fiberAction (motionAffineData A) t (scaledMotion A s g) z := by
  rw [fiberAction,fiberAction,c0ConjAction_apply,c0ConjAction_apply,fockRep_scaled]

end Bost.Amenable.HigsonKasparov
