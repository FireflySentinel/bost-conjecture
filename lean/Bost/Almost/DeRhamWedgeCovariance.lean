module
public import Bost.Almost.DeRhamDeltaCompact
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem deltaWedgeOp_coe (g : Q) (f : C.wLp s p) :
    ((C.deltaWedgeOp g f : C.Amb) : V → Lam V) =ᵐ[C.vol]
      fun x => C.wedgeField (fderiv ℝ (C.weightDelta g)) x ((f : C.Amb) x) :=
  C.pointFieldOp_coe _ _ _ _ f

theorem chartAct_rhoWedge_coe (g : Q) (f : C.wLp s p) :
    ((C.chartAct s p g (C.rhoWedgeOp s p f) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      C.wedgeRaw (fun y => (fderiv ℝ rhoP (g⁻¹ • y)).comp (fderiv ℝ (fun z : V => g⁻¹ • z) y)) (C.actRaw g (f : C.Amb)) :=
  ((C.chartAct_coe g (C.rhoWedgeOp s p f)).trans (C.pt_actRaw_congr g (C.wedgeMulOp_coe _ _ _ _ f))).trans
    (Eventually.of_forall (congrFun (C.actRaw_wedgeRaw g _ _)))

theorem rhoWedge_delta_coe (g : Q) (f : C.wLp s p) :
    (((C.rhoWedgeOp s p f+C.deltaWedgeOp g f : C.wLp s p) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      fun x => C.wedgeField (fderiv ℝ rhoP) x ((f : C.Amb) x)+C.wedgeField (fderiv ℝ (C.weightDelta g)) x ((f : C.Amb) x) :=
  (AEEqFun.coeFn_add (C.rhoWedgeOp s p f : C.Amb) (C.deltaWedgeOp g f : C.Amb)).trans
    ((C.rhoWedgeOp_coe f).add (C.deltaWedgeOp_coe g f))

theorem wedge_delta_raw_act (g : Q) (f : C.wLp s p) :
    C.wedgeRaw (fun y => (fderiv ℝ rhoP (g⁻¹ • y)).comp (fderiv ℝ (fun z : V => g⁻¹ • z) y))
      (C.actRaw g (f : C.Amb)) =ᵐ[C.vol]
      fun x => C.wedgeField (fderiv ℝ rhoP) x ((C.chartAct s p g f : C.Amb) x)+
        C.wedgeField (fderiv ℝ (C.weightDelta g)) x ((C.chartAct s p g f : C.Amb) x) := by
  filter_upwards [C.chartAct_coe g f] with x hx
  exact (C.wedge_delta_pointwise g x (C.actRaw g (f : C.Amb))).trans
    (congrArg (fun u : Lam V => C.wedgeField (fderiv ℝ rhoP) x u+C.wedgeField (fderiv ℝ (C.weightDelta g)) x u) hx.symm)

theorem chartAct_W_conj_apply (g : Q) (f : C.wLp s p) :
    C.chartAct s p g (C.rhoWedgeOp s p f) =
      (C.rhoWedgeOp s p+C.deltaWedgeOp (s := s) (p := p) g) (C.chartAct s p g f) :=
  Subtype.ext (AEEqFun.ext ((C.chartAct_rhoWedge_coe g f).trans
    ((C.wedge_delta_raw_act g f).trans (C.rhoWedge_delta_coe g (C.chartAct s p g f)).symm)))

theorem chartAct_W_conj (g : Q) :
    C.chartAct s p g*C.rhoWedgeOp s p =
      (C.rhoWedgeOp s p+C.deltaWedgeOp g)*C.chartAct s p g :=
  ContinuousLinearMap.ext (C.chartAct_W_conj_apply g)

end Bost.Lafforgue.Chart
