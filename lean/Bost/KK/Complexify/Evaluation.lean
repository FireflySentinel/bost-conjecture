module

public import Bost.KK.Complexify.Cycle
public import Bost.KK.Complexify.ModuleMap
public import Bost.KK.Complexify.PathData
public import Bost.LocallyCompact.KasparovHomotopyClasses

@[expose] public noncomputable section

open scoped Classical unitInterval
open Set Topology TopologicalSpace

namespace Bost.KK.Complexify

open Analytic

universe u v w



open Existence

variable {G : Type v} [Group G] {A B : Type u}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B] [StarModule ℝ B]
  {A' B' : Type u} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B']
  {DA : CplxData A A'} {R : RealForm B B'}
  {α : IsometricAction ℝ G A} {β : IsometricAction ℝ G B}
  {α' : IsometricAction ℂ G A'} {β' : IsometricAction ℂ G B'}
  (hα : IsCompat DA α α') (hβ : IsCompat (asData R) β β')

omit [StarModule ℝ B] in
include hβ in
theorem pathCompat :
    IsCompat (pathData R) (sectionAction (J := I) β) (sectionAction (J := I) β') :=
  fun g b => ContinuousMap.ext fun t => hβ g (b t)

def evaluation {P : KasparovCycle.{w} α (sectionAction (J := I) β)}
    {t : I} {c : KasparovCycle.{w} α β} (e : KasparovFiberEvaluation P t c) :
    KasparovFiberEvaluation (KCycle.complexify hα (pathCompat hβ) P) t
      (KCycle.complexify hα hβ c) where
  map := moduleMap (pathData R) (asData R) e.map
  dense := denseRange_moduleMap _ _ e.map e.dense
  right x b := by
    change (hilbert (pathData R) P.E.hilbert).V at x
    change moduleMap (pathData R) (asData R) e.map
      ((hilbert (pathData R) P.E.hilbert).right b x) =
        (hilbert (asData R) c.E.hilbert).right (b t) (moduleMap (pathData R) (asData R) e.map x)
    apply hext <;> simp only [hre_moduleMap, him_moduleMap, hre_right, him_right, map_sub, map_add,
      e.right] <;> rfl
  inner x y := by
    change (hilbert (pathData R) P.E.hilbert).V at x y
    change (hilbert (asData R) c.E.hilbert).inner
      (moduleMap (pathData R) (asData R) e.map x) (moduleMap (pathData R) (asData R) e.map y) =
        (hilbert (pathData R) P.E.hilbert).inner x y t
    simp only [hinner_def, hre_moduleMap, him_moduleMap, e.inner]
    rfl
  action g x := by
    change (hilbert (pathData R) P.E.hilbert).V at x
    exact hext (D := asData R) (M := c.E.hilbert) (e.action g (hre x)) (e.action g (him x))
  grading x := by
    change (hilbert (pathData R) P.E.hilbert).V at x
    exact hext (D := asData R) (M := c.E.hilbert) (e.grading (hre x)) (e.grading (him x))
  representation a x := by
    change (hilbert (pathData R) P.E.hilbert).V at x
    change moduleMap (pathData R) (asData R) e.map
      (crep (D := pathData R) DA P.representation a x) =
        crep (D := asData R) DA c.representation a (moduleMap (pathData R) (asData R) e.map x)
    apply hext <;> simp [e.representation]
  operator x := by
    change (hilbert (pathData R) P.E.hilbert).V at x
    exact hext (D := asData R) (M := c.E.hilbert) (e.operator (hre x)) (e.operator (him x))


variable [TopologicalSpace G] {c d : ContinuousKasparovCycle.{v,0,u,u,w} α β}

def homotopy (P : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (CKCycle.complexify hα hβ c) (CKCycle.complexify hα hβ d) where
  pathCycle := CKCycle.complexify hα (pathCompat hβ) P.pathCycle
  start := evaluation hα hβ P.start
  finish := evaluation hα hβ P.finish

omit [CStarRing A] in
theorem complexify_eq
    (h :Quotient.mk (continuousKasparovHomotopySetoid α β) c = Quotient.mk _ d) :
    Quotient.mk (continuousKasparovHomotopySetoid α' β') (CKCycle.complexify hα hβ c) =
      Quotient.mk _ (CKCycle.complexify hα hβ d) := by
  have h' : Relation.EqvGen (fun x y : ContinuousKasparovCycle α β =>
      Nonempty (ContinuousKasparovHomotopy x y)) c d := Quotient.exact h
  clear h
  induction h' with
  | refl => rfl
  | rel _ _ p => exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨homotopy hα hβ p.some⟩)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₀ ih₁ => exact ih₀.trans ih₁

end Bost.KK.Complexify
