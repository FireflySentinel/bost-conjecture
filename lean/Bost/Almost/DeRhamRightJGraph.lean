module

public import Bost.Almost.DeRhamCorrectedDifferential
public import Bost.Almost.DeRhamRightJContinuity
public import Bost.Almost.DeRhamCorrectedBounds

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : ℝ)

def deRhamThetaJForm : C.wLp t p →L[ℂ] C.wLp t p :=
  (ContinuousLinearMap.snd ℂ ℂ (C.wLp t p)).comp
    ((C.JAop t a p).comp (ContinuousLinearMap.inr ℂ ℂ (C.wLp t p)))

def deRhamThetaAugCoeff : C.wLp t p →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (C.wLp t p)).comp
    ((C.JAop t a p).comp (ContinuousLinearMap.inr ℂ ℂ (C.wLp t p)))

variable (hz : C.regionA t a p)

include hz in
theorem deRhamThetaJForm_raw (f : C.wLp t p) :
    (C.deRhamThetaJForm a f : C.Amb) = (C.JAAmb a (0,f.val)).2 :=
  (C.JAop_apply hz (0,f)).2

include hz in
theorem deRhamThetaAugCoeff_raw (f : C.wLp t p) :
    C.deRhamThetaAugCoeff a f = (C.JAAmb a (0,f.val)).1 :=
  (C.JAop_apply hz (0,f)).1

include hz in
theorem deRhamThetaJForm_conj (f : C.wLp t p) :
    C.deRhamThetaJForm a f =
      C.thetaFormOp (p := p) a (by ring : t=t+a-a)
        (C.deRhamHomotopyRight (s := t+a) (C.thetaFormOp (p := p) (-a) (by ring : t+a=t- -a) f)) := by
  have h := C.th_JAop_eq hz (0,f)
  exact congrArg Prod.snd h

include hz in
theorem deRhamThetaAugCoeff_conj (f : C.wLp t p) :
    C.deRhamThetaAugCoeff a f =
      C.deRhamAugmentationCoefficient (s := t+a) (C.thetaFormOp (p := p) (-a) (by ring : t+a=t- -a) f) := by
  have h := C.th_JAop_eq hz (0,f)
  exact congrArg Prod.fst h

abbrev deRhamThetaJ : C.Edom t p →L[ℂ] C.Edom t p :=
  C.thetaRightContraction hz.2.2 (rfl : t+a=t+a)

def deRhamThetaP : C.Edom t p →L[ℂ] C.Edom t p :=
  let e := C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a)
  e.symm.toContinuousLinearMap.comp ((C.deRhamRightCohomologyProjection hz.2.2).comp e.toContinuousLinearMap)

def deRhamThetaOne : C.wLp t p :=
  C.thetaFormOp (p := p) a (by ring : t=t+a-a) (C.oneW hz.2.2)

set_option backward.isDefEq.respectTransparency false in
theorem deRhamThetaJ_first (x : C.Edom t p) :
    (C.deRhamThetaJ a hz x).val.1 = C.deRhamThetaJForm a x.val.1 := by
  let e := C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a)
  let y := C.deRhamRightContraction hz.2.2 (e x)
  change (e.symm y).val.1 = _
  have hy : y.val.1 = C.deRhamHomotopyRight (e x).val.1 := (congrArg Prod.fst (C.deRhamRightContraction_val hz.2.2 (e x)))
  exact (C.thetaGraphEquiv_symm_first a y).trans
    ((congrArg (C.thetaFormOp (p := p) a (by ring : t=t+a-a)) (hy.trans
      (congrArg C.deRhamHomotopyRight (C.thetaGraphEquiv_first a x)))).trans (C.deRhamThetaJForm_conj a hz x.val.1).symm)

set_option backward.isDefEq.respectTransparency false in
theorem deRhamThetaP_first (x : C.Edom t p) :
    (C.deRhamThetaP a hz x).val.1 = C.deRhamThetaAugCoeff a x.val.1 • C.deRhamThetaOne a hz := by
  let e := C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a)
  let y := C.deRhamRightCohomologyProjection hz.2.2 (e x)
  let θ := C.thetaFormOp (p := p) a (by ring : t=t+a-a)
  change (e.symm y).val.1 = _
  have hy : y.val.1 = C.deRhamAugmentationCoefficient (e x).val.1 • C.oneW hz.2.2 :=
    congrArg Prod.fst (C.deRhamRightCohomologyProjection_val hz.2.2 (e x))
  calc
    _ = θ y.val.1 := C.thetaGraphEquiv_symm_first a y
    _ = C.deRhamAugmentationCoefficient (e x).val.1 • θ (C.oneW hz.2.2) := (congrArg θ hy).trans (θ.map_smul _ _)
    _ = _ := congrArg (fun c : ℂ => c • θ (C.oneW hz.2.2))
      ((congrArg C.deRhamAugmentationCoefficient (C.thetaGraphEquiv_first a x)).trans (C.deRhamThetaAugCoeff_conj a hz x.val.1).symm)

theorem equivConj_chain_projection {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (d j P : Y →L[ℂ] Y)
    (h : d*j+j*d = 1-P) :
    let D := e.symm.toContinuousLinearMap.comp (d.comp e.toContinuousLinearMap)
    let J := e.symm.toContinuousLinearMap.comp (j.comp e.toContinuousLinearMap)
    D*J+J*D = 1-e.symm.toContinuousLinearMap.comp (P.comp e.toContinuousLinearMap) := by
  dsimp only
  rw [equivConj_chain] 
  congr 2
  rw [h,sub_sub_cancel]

theorem deRhamThetaJ_identity :
    C.thetaGraphDifferential (t := t) (p := p) a*C.deRhamThetaJ a hz +
      C.deRhamThetaJ a hz*C.thetaGraphDifferential (t := t) (p := p) a = 1-C.deRhamThetaP a hz :=
  equivConj_chain_projection (C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a))
    (C.deRhamRightGraphDifferential (s := t+a)) (C.deRhamRightContraction hz.2.2)
    (C.deRhamRightCohomologyProjection hz.2.2) (C.deRhamRightContraction_identity hz.2.2)

theorem thetaContraction_val_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (A J : D →L[ℂ] D) (W j : X →L[ℂ] X) (P : D →L[ℂ] D)
    (hA : ∀ x, (A x).val.1 = x.val.2+W x.val.1) (hJ : ∀ x, (J x).val.1 = j x.val.1)
    (hP : A*J+J*A=1-P) (x : D) :
    (J x).val.2 = x.val.1-j (x.val.2+W x.val.1)-(P x).val.1-W (j x.val.1) := by
  have h := congrArg (fun T : D →L[ℂ] D => (T x).val.1) hP
  change (A (J x)).val.1+(J (A x)).val.1 = x.val.1-(P x).val.1 at h
  rw [hA (J x),hJ x,hJ (A x),hA x] at h
  calc
    _ = ((J x).val.2+W (j x.val.1)+j (x.val.2+W x.val.1))-j (x.val.2+W x.val.1)-W (j x.val.1) := by abel
    _ = _ := by rw [h]; abel

theorem deRhamThetaJ_val (x : C.Edom t p) :
    (C.deRhamThetaJ a hz x).val =
      (C.deRhamThetaJForm a x.val.1,
      x.val.1-C.deRhamThetaJForm a (x.val.2+(a:ℂ) • C.rhoWedgeOp t p x.val.1)-
        C.deRhamThetaAugCoeff a x.val.1 • C.deRhamThetaOne a hz-
        (a:ℂ) • C.rhoWedgeOp t p (C.deRhamThetaJForm a x.val.1)) := by
  have h := thetaContraction_val_aux (C.Edom t p) (C.thetaGraphDifferential (t := t) (p := p) a)
    (C.deRhamThetaJ a hz) ((a:ℂ) • C.rhoWedgeOp t p) (C.deRhamThetaJForm a) (C.deRhamThetaP a hz)
    (C.thetaGraphDifferential_first a) (C.deRhamThetaJ_first a hz) (C.deRhamThetaJ_identity a hz) x
  have hP := C.deRhamThetaP_first a hz x
  refine Prod.ext (C.deRhamThetaJ_first a hz x) ?_
  exact h.trans (congrArg (fun v : C.wLp t p => x.val.1-C.deRhamThetaJForm a (x.val.2+(a:ℂ) • C.rhoWedgeOp t p x.val.1)-v-(a:ℂ) • C.rhoWedgeOp t p (C.deRhamThetaJForm a x.val.1)) hP)

end Bost.Lafforgue.Chart
