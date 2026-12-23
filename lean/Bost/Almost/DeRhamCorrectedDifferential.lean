module

public import Bost.Almost.DeRhamLocalChain
public import Bost.Almost.DeRhamBanachHomotopy
public import Bost.Almost.GraphPartial
public import Bost.Almost.GraphFiniteRank
public import Bost.Almost.DeRhamParameters

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp : p ≠ ∞)

omit [MeasurableSpace V] [BorelSpace V] [Fact (1 ≤ p)] in
include hp₁ hp in
theorem exists_larger_region : ∃ s : ℝ, C.region s p := by
  let κ : ℝ := ((Module.finrank ℝ V : ℝ)-1)*Real.sqrt C.curv
  let β := |κ|+1
  have hpReal : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp hp₁.le
  have hβ : 0 < β := by dsimp [β]; positivity
  exact ⟨β,hp₁,hp,hβ,(le_abs_self κ).trans_lt ((lt_add_one _).trans_le (le_mul_of_one_le_right hβ.le hpReal))⟩

theorem Edom_vertical_zero_transport {s : ℝ} (hs : C.region s p) (a : ℝ) (ha : s=t+a)
    (x : C.wLp t p) (hx : (0,x) ∈ C.Edom t p) : x = 0 := by
  let A := C.thetaFormOp (p := p) (-a) (show s=t- -a by linarith)
  have h := C.thetaGraphMap_mem (p := p) a ha (0,x) hx
  have he : C.thetaDerivGraphMap (p := p) a ha (0,x) = (0,A x) := by
    exact Prod.ext (A.map_zero) (congrArg A ((congrArg (x+·) ((a:ℂ) • C.rhoWedgeOp t p).map_zero).trans (add_zero _)))
  have hz := C.Edom_vertical_zero hs (A x) (he ▸ h)
  let B : C.wLp s p →L[ℂ] C.wLp t p := C.thetaFormOp (p := p) a (show t=s-a by linarith)
  have hh : B (A x) = x := by
    apply Subtype.ext
    change C.thetaAmb a (C.thetaAmb (-a) x) = x.val
    simpa only [neg_neg] using C.thetaAmb_neg (-a) x.val
  exact hh.symm.trans ((congrArg B hz).trans B.map_zero)

include hp₁ hp in
theorem Edom_vertical_zero_all (x : C.wLp t p) (hx : (0,x) ∈ C.Edom t p) : x = 0 := by
  obtain ⟨s,hs⟩ := C.exists_larger_region hp₁ hp
  exact C.Edom_vertical_zero_transport hs (s-t) (by ring) x hx

include hp₁ hp in
theorem Edom_first_injective_all : Function.Injective (fun x : C.Edom t p => x.val.1) :=
  graph_first_injective (C.Edom t p) (C.Edom_vertical_zero_all hp₁ hp)

variable (a : ℝ)

def thetaGraphDifferential : C.Edom t p →L[ℂ] C.Edom t p :=
  let e := C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a)
  e.symm.toContinuousLinearMap.comp ((C.deRhamRightGraphDifferential (s := t+a) (p := p)).comp e.toContinuousLinearMap)

theorem thetaGraphEquiv_first (x : C.Edom t p) :
    (C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a) x).val.1 =
      C.thetaFormOp (-a) (by ring : t+a=t- -a) x.val.1 := rfl

theorem thetaGraphEquiv_symm_first (x : C.Edom (t+a) p) :
    ((C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a)).symm x).val.1 =
      C.thetaFormOp (p := p) a (by ring : t=t+a-a) x.val.1 := by
  let e := C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a)
  have he := congrArg (fun z : C.Edom (t+a) p => z.val.1) (e.apply_symm_apply x)
  have h := (C.thetaGraphEquiv_first (p := p) a (e.symm x)).symm.trans he
  let A := C.thetaFormOp (p := p) (-a) (by ring : t+a=t- -a)
  let B := C.thetaFormOp (p := p) a (by ring : t=t+a-a)
  have hi : B (A (e.symm x).val.1) = (e.symm x).val.1 := by
    apply Subtype.ext
    change C.thetaAmb a (C.thetaAmb (-a) (e.symm x).val.1) = (e.symm x).val.1.val
    simpa only [neg_neg] using C.thetaAmb_neg (-a) (e.symm x).val.1
  exact hi.symm.trans (congrArg B h)

theorem thetaGraphDifferential_first (x : C.Edom t p) :
    (C.thetaGraphDifferential (t := t) (p := p) a x).val.1 = x.val.2+(a:ℂ) • C.rhoWedgeOp t p x.val.1 := by
  let e := C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a)
  let y := C.deRhamRightGraphDifferential (s := t+a) (p := p) (e x)
  have h₂ : y.val.1 = C.thetaFormOp (-a) (by ring : t+a=t- -a) (x.val.2+(a:ℂ) • C.rhoWedgeOp t p x.val.1) := rfl
  let u := x.val.2+(a:ℂ) • C.rhoWedgeOp t p x.val.1
  let A := C.thetaFormOp (p := p) (-a) (by ring : t+a=t- -a)
  let B := C.thetaFormOp (p := p) a (by ring : t=t+a-a)
  have hi : B (A u) = u := by
    apply Subtype.ext
    change C.thetaAmb a (C.thetaAmb (-a) u) = u.val
    simpa only [neg_neg] using C.thetaAmb_neg (-a) u
  exact (C.thetaGraphEquiv_symm_first a y).trans ((congrArg B h₂).trans hi)

theorem equivConj_square_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (d : Y →L[ℂ] Y) (hd : d*d = 0) :
    (e.symm.toContinuousLinearMap.comp (d.comp e.toContinuousLinearMap))*
      (e.symm.toContinuousLinearMap.comp (d.comp e.toContinuousLinearMap)) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change e.symm (d (e (e.symm (d (e x))))) = 0
  rw [e.apply_symm_apply]
  exact (congrArg e.symm (congrArg (fun T : Y →L[ℂ] Y => T (e x)) hd)).trans (map_zero e.symm)

theorem thetaGraphDifferential_square : C.thetaGraphDifferential (t := t) (p := p) a * C.thetaGraphDifferential (t := t) (p := p) a = 0 :=
  equivConj_square_zero (C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a))
    (C.deRhamRightGraphDifferential (s := t+a) (p := p)) (graphDifferential_square (C.Edom (t+a) p) (fun _ h => C.mem_Edom_d h))

def rhoWedgeGraph : C.Edom t p →L[ℂ] C.Edom t p :=
  C.thetaGraphDifferential (t := t) (p := p) 1-C.deRhamRightGraphDifferential (s := t) (p := p)

theorem wedgeGraph_first_aux {X : Type*} [AddCommGroup X] [Module ℂ X] (u v w : X)
    (h : u = v+((1:ℝ):ℂ) • w) : u-v = w := by
  rw [h,Complex.ofReal_one,one_smul,add_sub_cancel_left]

theorem rhoWedgeGraph_first (x : C.Edom t p) : (C.rhoWedgeGraph (t := t) (p := p) x).val.1 = C.rhoWedgeOp t p x.val.1 := by
  change (C.thetaGraphDifferential (t := t) (p := p) 1 x).val.1-x.val.2 = _
  exact wedgeGraph_first_aux _ _ _ (C.thetaGraphDifferential_first (t := t) (p := p) 1 x)

include hp₁ hp in
theorem thetaGraphDifferential_formula : C.thetaGraphDifferential (t := t) (p := p) a =
    C.deRhamRightGraphDifferential (s := t) (p := p)+(a:ℂ) • C.rhoWedgeGraph (t := t) (p := p) := by
  apply ContinuousLinearMap.ext
  intro x
  apply C.Edom_first_injective_all hp₁ hp
  change (C.thetaGraphDifferential (t := t) (p := p) a x).val.1 = x.val.2+(a:ℂ) • (C.rhoWedgeGraph (t := t) (p := p) x).val.1
  exact (C.thetaGraphDifferential_first (t := t) (p := p) a x).trans
    (congrArg (fun u => x.val.2+(a:ℂ) • u) (C.rhoWedgeGraph_first x).symm)

def thetaLocalKGraph (a : ℝ) : C.Edom t p →L[ℂ] C.Edom t p :=
  let e := C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a)
  e.symm.toContinuousLinearMap.comp ((C.localKGraph (s := t+a) hp).comp e.toContinuousLinearMap)

def localEGraph : C.Edom t p →L[ℂ] C.Edom t p :=
  let d : C.Edom t p →L[ℂ] C.Edom t p := C.deRhamRightGraphDifferential (s := t) (p := p)
  let k : C.Edom t p →L[ℂ] C.Edom t p := C.localKGraph (s := t) (p := p) hp
  (1 : C.Edom t p →L[ℂ] C.Edom t p)-(d*k+k*d)

def thetaLocalEGraph (a : ℝ) : C.Edom t p →L[ℂ] C.Edom t p :=
  let e := C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a)
  e.symm.toContinuousLinearMap.comp ((C.localEGraph (t := t+a) hp).comp e.toContinuousLinearMap)

theorem equivConj_chain {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (d k : Y →L[ℂ] Y) :
    (e.symm.toContinuousLinearMap.comp (d.comp e.toContinuousLinearMap))*(e.symm.toContinuousLinearMap.comp (k.comp e.toContinuousLinearMap)) +
      (e.symm.toContinuousLinearMap.comp (k.comp e.toContinuousLinearMap))*(e.symm.toContinuousLinearMap.comp (d.comp e.toContinuousLinearMap)) =
      1-e.symm.toContinuousLinearMap.comp ((1-(d*k+k*d)).comp e.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro x
  change e.symm (d (e (e.symm (k (e x))))) + e.symm (k (e (e.symm (d (e x))))) =
    x-e.symm (e x-(d (k (e x))+k (d (e x))))
  rw [e.apply_symm_apply,e.apply_symm_apply,map_sub,map_add,e.symm_apply_apply,sub_sub_cancel]

theorem thetaLocalChain_identity : C.thetaGraphDifferential (t := t) (p := p) a * C.thetaLocalKGraph (t := t) (p := p) hp a +
    C.thetaLocalKGraph (t := t) (p := p) hp a * C.thetaGraphDifferential (t := t) (p := p) a = 1-C.thetaLocalEGraph (t := t) (p := p) hp a :=
  equivConj_chain (C.thetaDerivGraphEquiv (p := p) a (rfl : t+a=t+a))
    (C.deRhamRightGraphDifferential (s := t+a) (p := p)) (C.localKGraph (s := t+a) hp)

end Bost.Lafforgue.Chart
