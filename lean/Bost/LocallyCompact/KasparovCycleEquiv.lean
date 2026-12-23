module

public import Bost.LocallyCompact.KasparovDirectSumHomotopy

@[expose] public section

noncomputable section
open scoped unitInterval
open TopologicalSpace

namespace Bost.Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

structure KasparovCycleEquiv (c d : KasparovCycle α β) where
  map : c.E.hilbert.V ≃L[ℂ] d.E.hilbert.V
  right (x : c.E.hilbert.V) (b : B) : map (c.E.hilbert.right b x)=d.E.hilbert.right b (map x)
  inner (x y : c.E.hilbert.V) : d.E.hilbert.inner (map x) (map y)=c.E.hilbert.inner x y
  action (g : G) (x : c.E.hilbert.V) : map (c.E.act g x)=d.E.act g (map x)
  grading (x : c.E.hilbert.V) : map (c.grading.val x)=d.grading.val (map x)
  representation (a : A) (x : c.E.hilbert.V) : map (c.representation a x)=d.representation a (map x)
  operator (x : c.E.hilbert.V) : map (c.operator.val x)=d.operator.val (map x)

namespace KasparovFiberEvaluation

def postcomposeCycleEquiv {P : KasparovCycle α (sectionAction (J := I) β)} {t : I}
    {c d : KasparovCycle α β} (e : KasparovFiberEvaluation P t c) (u : KasparovCycleEquiv c d) :
    KasparovFiberEvaluation P t d where
  map := u.map.toContinuousLinearMap.comp e.map
  dense := u.map.surjective.denseRange.comp e.dense u.map.continuous
  right x b := (congrArg u.map (e.right x b)).trans (u.right (e.map x) (b t))
  inner x y := (u.inner (e.map x) (e.map y)).trans (e.inner x y)
  action g x := (congrArg u.map (e.action g x)).trans (u.action g (e.map x))
  grading x := (congrArg u.map (e.grading x)).trans (u.grading (e.map x))
  representation a x := (congrArg u.map (e.representation a x)).trans (u.representation a (e.map x))
  operator x := (congrArg u.map (e.operator x)).trans (u.operator (e.map x))

end KasparovFiberEvaluation

namespace KasparovCycleEquiv

variable [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]

def continuousHomotopy {c d : ContinuousKasparovCycle α β}
    (u : KasparovCycleEquiv c.toKasparovCycle d.toKasparovCycle) : ContinuousKasparovHomotopy c d :=
  let h := ContinuousKasparovHomotopy.constantHomotopy c
  ⟨h.pathCycle,h.start,h.finish.postcomposeCycleEquiv u⟩

variable (c d : KasparovCycle α β)

local notation "M" => c.E.hilbert
local notation "N" => d.E.hilbert
local notation "C₁" => HilbertModule.directSumCoordinates (M) (N)
local notation "C₂" => HilbertModule.directSumCoordinates (N) (M)

def diagonalSwap : KasparovCycleEquiv (c.diagonalCycle d) (d.diagonalCycle c) where
  map := ((WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := (M).V × (N).V)).trans
    (ContinuousLinearEquiv.prodComm ℂ (M).V (N).V)).trans
    (WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := (N).V × (M).V)).symm
  right _ _ := (C₂).injective rfl
  inner x y := add_comm ((N).inner ((C₁) x).2 ((C₁) y).2) ((M).inner ((C₁) x).1 ((C₁) y).1)
  action _ _ := (C₂).injective rfl
  grading _ := (C₂).injective rfl
  representation _ _ := (C₂).injective rfl
  operator _ := (C₂).injective rfl

variable (e : KasparovCycle α β)

local notation "P" => e.E.hilbert
local notation "L" => HilbertModule.directSum (M) (N)
local notation "R" => HilbertModule.directSum (N) (P)
local notation "C₃" => HilbertModule.directSumCoordinates (L) (P)
local notation "C₄" => HilbertModule.directSumCoordinates (M) (R)

def diagonalAssoc : KasparovCycleEquiv ((c.diagonalCycle d).diagonalCycle e) (c.diagonalCycle (d.diagonalCycle e)) where
  map :=
    let unnestLeft := WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := (M).V × (N).V)
    let nestRight := (WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := (N).V × (P).V)).symm
    let left := WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := (L).V × (P).V)
    let right := WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := (M).V × (R).V)
    (((left.trans (unnestLeft.prodCongr (ContinuousLinearEquiv.refl ℂ (P).V))).trans
      (ContinuousLinearEquiv.prodAssoc ℂ (M).V (N).V (P).V)).trans
      ((ContinuousLinearEquiv.refl ℂ (M).V).prodCongr nestRight)).trans right.symm
  right _ _ := (C₄).injective rfl
  inner x y := by
    let p := (C₃) x
    let q := (C₃) y
    exact (add_assoc ((M).inner ((C₁) p.1).1 ((C₁) q.1).1)
      ((N).inner ((C₁) p.1).2 ((C₁) q.1).2) ((P).inner p.2 q.2)).symm
  action _ _ := (C₄).injective rfl
  grading _ := (C₄).injective rfl
  representation _ _ := (C₄).injective rfl
  operator _ := (C₄).injective rfl

end KasparovCycleEquiv

end Bost.Analytic
