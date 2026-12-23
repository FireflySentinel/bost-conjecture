module

public import Bost.KK.Group.Section
public import Bost.LocallyCompact.KasparovHomotopyClasses

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.KK.Group

open Bost.Analytic Bost.Statement

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] {B : Type*} [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

structure CycleEquiv (c d : KasparovCycle α β) where
  map : c.E.hilbert.V ≃L[𝕜] d.E.hilbert.V
  right (x : c.E.hilbert.V) (b : B) : map (c.E.hilbert.right b x) = d.E.hilbert.right b (map x)
  inner (x y : c.E.hilbert.V) : d.E.hilbert.inner (map x) (map y) = c.E.hilbert.inner x y
  action (g : G) (x : c.E.hilbert.V) : map (c.E.act g x) = d.E.act g (map x)
  grading (x : c.E.hilbert.V) : map (c.grading.val x) = d.grading.val (map x)
  representation (a : A) (x : c.E.hilbert.V) :
    map (c.representation a x) = d.representation a (map x)
  operator (x : c.E.hilbert.V) : map (c.operator.val x) = d.operator.val (map x)

def postcomposeCycleEquiv {P : KasparovCycle α (sectionAction (J := I) β)} {t : I}
    {c d : KasparovCycle α β} (e : KasparovFiberEvaluation P t c) (u : CycleEquiv c d) :
    KasparovFiberEvaluation P t d where
  map := u.map.toContinuousLinearMap.comp e.map
  dense := u.map.surjective.denseRange.comp e.dense u.map.continuous
  right x b := (congrArg u.map (e.right x b)).trans (u.right (e.map x) (b t))
  inner x y := (u.inner (e.map x) (e.map y)).trans (e.inner x y)
  action g x := (congrArg u.map (e.action g x)).trans (u.action g (e.map x))
  grading x := (congrArg u.map (e.grading x)).trans (u.grading (e.map x))
  representation a x :=
    (congrArg u.map (e.representation a x)).trans (u.representation a (e.map x))
  operator x := (congrArg u.map (e.operator x)).trans (u.operator (e.map x))

variable [TopologicalSpace G] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)]

def CycleEquiv.continuousHomotopy {c d : ContinuousKasparovCycle α β}
    (u : CycleEquiv c.toKasparovCycle d.toKasparovCycle) : ContinuousKasparovHomotopy c d :=
  let h := constantHomotopy c
  ⟨h.pathCycle, h.start, postcomposeCycleEquiv h.finish u⟩

omit [CStarRing A] in
theorem CycleEquiv.mk_eq {c d : ContinuousKasparovCycle α β}
    (u : CycleEquiv c.toKasparovCycle d.toKasparovCycle) :
    (Quotient.mk (continuousKasparovHomotopySetoid α β) c : ContinuousKasparovHomotopyClasses α β) =
      Quotient.mk (continuousKasparovHomotopySetoid α β) d :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨u.continuousHomotopy⟩)

end Bost.KK.Group
