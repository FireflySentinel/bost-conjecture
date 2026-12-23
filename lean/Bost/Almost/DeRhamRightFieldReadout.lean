module

public import Bost.Almost.DeRhamRightField

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
theorem weightedRaw_add_ae {u v : C.wLp t p} {f g : V → Lam V}
    (hu : ((u : C.Amb) : V → Lam V) =ᵐ[C.vol] f) (hv : ((v : C.Amb) : V → Lam V) =ᵐ[C.vol] g) :
    (((u+v : C.wLp t p) : C.Amb) : V → Lam V) =ᵐ[C.vol] f+g :=
  (AEEqFun.coeFn_add (u : C.Amb) (v : C.Amb)).trans (hu.add hv)

omit [Fact (1 ≤ p)] in
theorem weightedRaw_sub_ae {u v : C.wLp t p} {f g : V → Lam V}
    (hu : ((u : C.Amb) : V → Lam V) =ᵐ[C.vol] f) (hv : ((v : C.Amb) : V → Lam V) =ᵐ[C.vol] g) :
    (((u-v : C.wLp t p) : C.Amb) : V → Lam V) =ᵐ[C.vol] f-g :=
  (AEEqFun.coeFn_sub (u : C.Amb) (v : C.Amb)).trans (hu.sub hv)

omit [Fact (1 ≤ p)] in
theorem weightedRaw_smul_ae (a : ℂ) {u : C.wLp t p} {f : V → Lam V}
    (hu : ((u : C.Amb) : V → Lam V) =ᵐ[C.vol] f) :
    (((a • u : C.wLp t p) : C.Amb) : V → Lam V) =ᵐ[C.vol] a • f :=
  (AEEqFun.coeFn_smul a (u : C.Amb)).trans (hu.const_smul a)

theorem weightedRaw_norm {u : C.wLp t p} {f : V → Lam V}
    (hu : ((u : C.Amb) : V → Lam V) =ᵐ[C.vol] f) :
    ‖u‖ = (eLpNorm (fun x => wt t x • f x) p C.vol).toReal := by
  rw [C.norm_wLp,eLpNorm_congr_ae (hu.mono fun x hx => congrArg (fun v : Lam V => wt t x • v) hx)]

omit [Fact (1 ≤ p)] in
theorem testWeighted_coe (ω : testFormSubmodule (V := V)) :
    ((C.testFormWeighted (s := t) (p := p) ω : C.Amb) : V → Lam V) =ᵐ[C.vol] C.frmT ω.val :=
  C.pt_coe_ambOf (C.pt_isTest_continuous ω.val ω.property).aestronglyMeasurable

theorem rhoWedgeOp_test_eq (ω : testFormSubmodule (V := V)) :
    C.rhoWedgeOp t p (C.testFormWeighted ω) = C.testFormWeighted ⟨rhoWedgeForm ω.val,rhoWedgeForm_isTest ω.property⟩ :=
  Subtype.ext (C.rhoWedgeOp_test ω.val ω.property (C.testFormWeighted ω) rfl)

variable {a : ℝ} (h : C.regionA t a p)

theorem deRhamThetaJ_test_first (ω : testFormSubmodule (V := V)) :
    ((((C.deRhamThetaJ a h (C.testFormGraphEmb ω)).val.1 : C.wLp t p) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (C.JAraw a (0,C.frmT ω.val)).2 := by
  rw [C.deRhamThetaJ_first a h]
  exact C.deRhamThetaJForm_test_raw h ω.val ω.property

theorem thetaSecond_split_aux {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (f u v w P e : Y) (a b : ℂ) (hu : u = v+w) (ha : a=b) :
    f-u-a • P-e = f-v-w-b • P-e := by rw [hu,ha,sub_add_eq_sub_sub]

theorem deRhamThetaJ_test_second (ω : testFormSubmodule (V := V)) :
    ((((C.deRhamThetaJ a h (C.testFormGraphEmb ω)).val.2 : C.wLp t p) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      C.frmT ω.val - (C.JAraw a (0,C.frmT ω.val.d)).2 -
      (a:ℂ) • (C.JAraw a (0,C.frmT (rhoWedgeForm ω.val))).2 -
      (C.JAraw a (0,C.frmT ω.val)).1 • thetaRaw a (C.oneAmb : V → Lam V) -
      (a:ℂ) • pointFieldRaw (C.wedgeField (fderiv ℝ rhoP)) (C.JAraw a (0,C.frmT ω.val)).2 := by
  let J := C.deRhamThetaJForm (t := t) (p := p) a
  let W := C.rhoWedgeOp t p
  let f := C.testFormWeighted (s := t) (p := p) ω
  let g := C.testFormWeighted (s := t) (p := p) (testFormDerivative ω)
  have hW : W f = C.testFormWeighted ⟨rhoWedgeForm ω.val,rhoWedgeForm_isTest ω.property⟩ := C.rhoWedgeOp_test_eq ω
  have hcomb : J (g+(a:ℂ) • W f) = J g+(a:ℂ) • J (W f) :=
    (J.map_add _ _).trans (congrArg (J g+·) (J.map_smul _ _))
  have hj := C.deRhamThetaJForm_test_raw h ω.val ω.property
  have hg := C.deRhamThetaJForm_test_raw h ω.val.d (GraphCutoff.isTest_d ω.property)
  have hjw : ((J (W f) : C.Amb) : V → Lam V) =ᵐ[C.vol] (C.JAraw a (0,C.frmT (rhoWedgeForm ω.val))).2 :=
    (congrArg (fun u : C.wLp t p => ((J u : C.Amb) : V → Lam V)) hW) ▸ C.deRhamThetaJForm_test_raw h _ (rhoWedgeForm_isTest ω.property)
  have hwj : ((W (J f) : C.Amb) : V → Lam V) =ᵐ[C.vol] pointFieldRaw
      (C.wedgeField (fderiv ℝ rhoP)) (C.JAraw a (0,C.frmT ω.val)).2 :=
    (C.rhoWedgeOp_coe (J f)).trans (hj.mono fun x hx => congrArg (C.wedgeField (fderiv ℝ rhoP) x) hx)
  have hℓ := C.deRhamThetaAugCoeff_test_raw h ω.val ω.property
  have hOne := C.deRhamThetaOne_coe h
  have hEq : (C.deRhamThetaJ a h (C.testFormGraphEmb ω)).val.2 =
      f-J g-(a:ℂ) • J (W f)-(C.JAraw a (0,C.frmT ω.val)).1 • C.deRhamThetaOne a h-(a:ℂ) • W (J f) := by
    have hv := congrArg Prod.snd (C.deRhamThetaJ_val a h (C.testFormGraphEmb ω))
    change _ = f-J (g+(a:ℂ) • W f)-C.deRhamThetaAugCoeff a f • C.deRhamThetaOne a h-(a:ℂ) • W (J f) at hv
    exact hv.trans (thetaSecond_split_aux f _ _ _ (C.deRhamThetaOne a h) _ _ _ hcomb hℓ)
  have hEqAe : ((((C.deRhamThetaJ a h (C.testFormGraphEmb ω)).val.2 : C.wLp t p) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (((f-J g-(a:ℂ) • J (W f)-(C.JAraw a (0,C.frmT ω.val)).1 • C.deRhamThetaOne a h-(a:ℂ) • W (J f) : C.wLp t p) : C.Amb) : V → Lam V) :=
    Eventually.of_forall (congrFun (congrArg (fun u : C.wLp t p => ((u : C.Amb) : V → Lam V)) hEq))
  exact hEqAe.trans (C.weightedRaw_sub_ae (C.weightedRaw_sub_ae (C.weightedRaw_sub_ae (C.weightedRaw_sub_ae (C.testWeighted_coe ω) hg)
    (C.weightedRaw_smul_ae (a:ℂ) hjw)) (C.weightedRaw_smul_ae _ hOne)) (C.weightedRaw_smul_ae (a:ℂ) hwj))

end Bost.Lafforgue.Chart
