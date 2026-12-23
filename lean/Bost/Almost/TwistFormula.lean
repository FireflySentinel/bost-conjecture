module

public import Bost.Almost.UntwistedDerivative
public import Bost.Almost.DeRhamHilbert
public import Bost.Lafforgue.Poincare.EquivariantGraphCompact

@[expose] public section

noncomputable section
open Set Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ}

local instance twistFormulaExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol

def hilbertRadialWedge : L2 →L[ℂ] L2 :=
  (C.wLpToLp 0 2).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((C.rhoWedgeOp 0 2).comp (C.wLpToLp 0 2).symm.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem shiftPair {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A B : X →L[ℂ] Y)
    (hA : ∀ x, A x = B x) (x y u : X) (v : Y) (h : B u = v) (s : ℝ) :
    (A x,A (y+(((-s:ℝ):ℂ) • u))) = (B x,B y-(s:ℂ) • v) := by
  rw [hA x, hA (y+_), B.map_add, B.map_smul, h, Complex.ofReal_neg, neg_smul, sub_eq_add_neg]

private theorem memGraph_of_inverse {X Y : Type*} {D : Set X} {W : Set Y}
    {A : X → Y} {B : Y → X} (hA : MapsTo A D W) (hB : MapsTo B W D)
    (hInv : Function.LeftInverse B A) (x : X) : x ∈ D ↔ A x ∈ W :=
  ⟨fun h => hA h, fun h => hInv x ▸ hB h⟩

theorem thetaExteriorGraphMap (x y : C.wLp s 2) :
    C.thetaDerivGraphMap (t := s) (s := 0) (p := 2) (-s) (add_neg_cancel s).symm (x,y) =
      (C.thetaLpEquiv s x,C.thetaLpEquiv s y-(s:ℂ) • C.rhoWedgeOp 0 2 (C.thetaLpEquiv s x)) := by
  let A : C.wLp s 2 →L[ℂ] C.wLp 0 2 := C.thetaFormOp (-(-s)) (by ring)
  let B : C.wLp s 2 →L[ℂ] C.wLp 0 2 := (C.thetaLpEquiv s).toContinuousLinearMap
  let u : C.wLp s 2 := C.rhoWedgeOp s 2 x
  let v : C.wLp 0 2 := C.rhoWedgeOp 0 2 (B x)
  have hA (z : C.wLp s 2) : A z = B z := by
    apply Subtype.ext
    change C.thetaAmb (-(-s)) z.val = C.thetaAmb s z.val
    rw [neg_neg]
  have hB : B u = v :=
    C.thetaFormOp_commute_rhoWedgeOp (t := s) (s := 0) (p := 2) s (sub_self s).symm x
  calc
    _ = (A x,A (y+(((-s:ℝ):ℂ) • u))) := rfl
    _ = (B x,B y-(s:ℂ) • v) := shiftPair A B hA x y u v hB s

theorem thetaExteriorGraph (x y : C.wLp s 2) :
    (x,y) ∈ C.Edom s 2 ↔
      (C.thetaLpEquiv s x,C.thetaLpEquiv s y-(s:ℂ) • C.rhoWedgeOp 0 2 (C.thetaLpEquiv s x)) ∈ C.Edom 0 2 := by
  let A := C.thetaDerivGraphMap (t := s) (s := 0) (p := 2) (-s) (add_neg_cancel s).symm
  let B := C.thetaDerivGraphMap (t := 0) (s := s) (p := 2) (-(-s)) (by ring)
  have hA : MapsTo A (C.Edom s 2 : Set (C.wLp s 2 × C.wLp s 2)) (C.Edom 0 2) := fun z hz =>
    C.thetaGraphMap_mem (t := s) (s := 0) (p := 2) (-s) (add_neg_cancel s).symm z hz
  have hB : MapsTo B (C.Edom 0 2 : Set (C.wLp 0 2 × C.wLp 0 2)) (C.Edom s 2) := fun z hz =>
    C.thetaGraphMap_mem (t := 0) (s := s) (p := 2) (-(-s)) (by ring) z hz
  have hBA : Function.LeftInverse B A := C.thetaDerivGraphMap_inverse (t := s) (s := 0) (p := 2)
    (-s) (add_neg_cancel s).symm
  exact (memGraph_of_inverse hA hB hBA (x,y)).trans
    (Iff.of_eq (congrArg (· ∈ C.Edom 0 2) (C.thetaExteriorGraphMap x y)))

theorem twistedEdom_iff_unweighted (x y : L2) :
    (x,y) ∈ C.twistedEdom s ↔ (x,y-(s:ℂ) • C.hilbertRadialWedge x) ∈ C.unweightedEdom := by
  let f := C.thetaLpEquiv s
  let g := C.wLpToLp 0 2
  let e := C.twistLpEquiv s
  rw [C.twistedEdom_mem,C.unweightedEdom_mem,C.thetaExteriorGraph]
  have he (a : L2) : f (e.symm a) = g.symm a := by
    apply g.injective
    exact (e.apply_symm_apply a).trans (g.apply_symm_apply a).symm
  have hw : g.symm (y-(s:ℂ) • C.hilbertRadialWedge x) =
      g.symm y-(s:ℂ) • C.rhoWedgeOp 0 2 (g.symm x) := by
    let a := C.rhoWedgeOp 0 2 (g.symm x)
    let t := g.symm.toLinearEquiv.toLinearMap
    change t (y-(s:ℂ) • g a) = t y-(s:ℂ) • a
    have h₁ := t.map_sub y ((s:ℂ) • g a)
    have h₂ := t.map_smul (s:ℂ) (g a)
    have h₃ : t (g a) = a := g.symm_apply_apply a
    exact h₁.trans (congrArg (t y - ·) (h₂.trans (congrArg ((s:ℂ) • ·) h₃)))
  change (f (e.symm x), f (e.symm y)-(s:ℂ) • C.rhoWedgeOp 0 2 (f (e.symm x))) ∈ C.Edom 0 2 ↔
    (g.symm x,g.symm (y-(s:ℂ) • C.hilbertRadialWedge x)) ∈ C.Edom 0 2
  have h₂ := congrArg₂ (fun r v : C.wLp 0 2 => r-(s:ℂ) • C.rhoWedgeOp 0 2 v) (he y) (he x)
  exact Iff.of_eq (congrArg (· ∈ C.Edom 0 2) (Prod.ext (he x) (h₂.trans hw.symm)))

theorem unweightedEdom_act (g : Q) (x y : L2) (h : (x,y) ∈ C.unweightedEdom) :
    (C.deRhamHilbertAct g x,C.deRhamHilbertAct g y) ∈ C.unweightedEdom := by
  let e := C.wLpToLp 0 2
  have he (a : L2) : e.symm (C.deRhamHilbertAct g a) = C.chartAct 0 2 g (e.symm a) := by
    change e.symm (e (C.chartAct 0 2 g (e.symm a))) = _
    rw [e.symm_apply_apply]
  apply (C.unweightedEdom_mem _ _).mpr
  rw [he,he]
  have ha := C.actOp_mem_Edom (s := 0) (p := 2) (le_refl 0) g (e.symm x,e.symm y)
    ((C.unweightedEdom_mem x y).mp h)
  exact ha

end Bost.Lafforgue.Chart
