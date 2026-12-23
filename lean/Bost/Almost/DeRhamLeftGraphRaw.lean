module

public import Bost.Almost.DeRhamLeftJField
public import Bost.Almost.DeRhamLeftWedge
public import Bost.Almost.DeRhamLeftPField
public import Bost.Almost.DeRhamDualCore
public import Bost.Almost.DeRhamRightFieldReadout

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

variable {s a : ℝ} {p₀ q₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ q₀)] [p₀.HolderConjugate q₀]

private theorem leftJ_test_rep (y : ℂ × (V → Lam V)) (hy : C.IsTestF y.2) :
    (C.JAtAmb s a p₀ q₀ (C.ambOf' y)).2 = ((C.JAtop s a p₀ q₀ (C.hatTest (-s) q₀ y hy)).2 : C.Amb) :=
  congrArg Prod.snd (C.JAtAmb_apply (C.hatTest (-s) q₀ y hy))

private theorem leftWedge_test_rep (ω : testFormSubmodule (V := V)) :
    ((C.rhoWedgeAdjointOp (-s) q₀ (C.testFormAmbientEmb (-s) q₀ ω)) : C.Amb) =
      C.ambOf (fun x => C.rhoWedgeAdjointField x (C.frmT ω.val x)) := by
  apply AEEqFun.ext
  refine (C.rhoWedgeAdjointOp_coe (C.testFormAmbientEmb (-s) q₀ ω)).trans ?_
  have hraw : C.IsTestF (C.frmT ω.val) := ⟨ω.val,ω.property,rfl⟩
  have hw := C.rhoWedgeAdjointField_test hraw
  filter_upwards [C.pt_coe_ambOf (C.testF_aesm hw),C.pt_coe_ambOf (C.testF_aesm hraw)] with x hx hy
  exact (congrArg (C.rhoWedgeAdjointField x) hy).trans hx.symm

private theorem JAtAmb_one_eq : (C.JAtAmb s a p₀ q₀ (C.ambOf' (1,0))).2 =
    ((C.JAtop s a p₀ q₀ (1,0)).2 : C.Amb) := by
  let f : V → Lam V := 0
  let hf : C.IsTestF f := (C.isTestF_iff_contDiff_hasCompactSupport _).mpr ⟨contDiff_const,HasCompactSupport.zero⟩
  have h0 : (C.hatTest (-s) q₀ (1,f) hf).2 = 0 := Subtype.ext C.pt_ambOf_zero
  have hh : C.hatTest (-s) q₀ (1,f) hf = (1,0) := Prod.ext rfl h0
  exact (C.leftJ_test_rep (s := s) (a := a) (p₀ := p₀) (q₀ := q₀) (1,f) hf).trans
    (congrArg (fun y : ℂ × C.wLp (-s) q₀ => ((C.JAtop s a p₀ q₀ y).2 : C.Amb)) hh)

private theorem leftRawPRep_aux (h : C.regionA s a p₀) (ω : testFormSubmodule (V := V)) :
    (((C.formTranspose (s := s) (p := p₀) (q := q₀) h.2.2.1 h.2.2.2.1 (C.thetaRightPForm h))
      (C.testFormAmbientEmb (-s) q₀ ω) : C.Amb) : V → Lam V) =ᵐ[C.vol]
        C.thetaLeftPScalar a ω • ((C.JAtAmb s a p₀ q₀ (C.ambOf' (1,0))).2 : V → Lam V) := by
  let y := C.testFormAmbientEmb (-s) q₀ ω
  let c := C.thetaLeftPScalar a ω
  let v := (C.JAtop s a p₀ q₀ (1,0)).2
  let T := C.formTranspose (s := s) (p := p₀) (q := q₀) h.2.2.1 h.2.2.2.1 (C.thetaRightPForm h)
  have e : T y = c • v := (C.thetaLeftPForm_JAtop h y).trans
    (congrArg (fun w : ℂ => w • v) (C.thetaLeftPScalar_eq h ω))
  have ee : (T y : C.Amb) = c • (v : C.Amb) := congrArg Subtype.val e
  change (⇑(T y : C.Amb)) =ᵐ[C.vol] _
  rw [ee]
  have h0 := C.JAtAmb_one_eq (s := s) (a := a) (p₀ := p₀) (q₀ := q₀)
  refine (AEEqFun.coeFn_smul c (v : C.Amb)).trans (Eventually.of_forall fun x => ?_)
  exact congrArg (fun w : C.Amb => c • w x) h0.symm

private theorem thetaLeftContraction_snd_wedge (h : C.regionA s a p₀)
    (y : C.EdomDual (s := s) (p := p₀) (q := q₀)) :
    let J := C.formTranspose (s := s) (p := p₀) (q := q₀) h.2.2.1 h.2.2.2.1 (C.deRhamThetaJForm (t := s) (p := p₀) a)
    let P := C.formTranspose (s := s) (p := p₀) (q := q₀) h.2.2.1 h.2.2.2.1 (C.thetaRightPForm h)
    let W := C.rhoWedgeAdjointOp (-s) q₀
    (C.thetaLeftContraction h y).val.2 = y.val.1-J y.val.2-(a:ℂ) • W (J y.val.1)-P y.val.1-(a:ℂ) • J (W y.val.1) := by
  let J := C.formTranspose (s := s) (p := p₀) (q := q₀) h.2.2.1 h.2.2.2.1 (C.deRhamThetaJForm (t := s) (p := p₀) a)
  let P := C.formTranspose (s := s) (p := p₀) (q := q₀) h.2.2.1 h.2.2.2.1 (C.thetaRightPForm h)
  let W := C.formTranspose (s := s) (p := p₀) (q := q₀) h.2.2.1 h.2.2.2.1 (C.rhoWedgeOp s p₀)
  let W' := C.rhoWedgeAdjointOp (-s) q₀
  have e₁ : W (J y.val.1) = W' (J y.val.1) := C.formTranspose_rhoWedgeOp h.2.2.1 h.2.2.2.1 _
  have e₂ : W y.val.1 = W' y.val.1 := C.formTranspose_rhoWedgeOp h.2.2.1 h.2.2.2.1 _
  have hh : (C.thetaLeftContraction h y).val.2 = y.val.1-J y.val.2-(a:ℂ) • W (J y.val.1)-P y.val.1-(a:ℂ) • J (W y.val.1) := congrArg Prod.snd (C.thetaLeftContraction_val h y)
  exact hh.trans (congrArg₂ (fun x z => y.val.1-J y.val.2-(a:ℂ) • x-P y.val.1-(a:ℂ) • J z) e₁ e₂)

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

local notation "P" => fun z => ENNReal.ofReal (p z)
local notation "Q₀" => fun z => ENNReal.ofReal (q z)
local notation "σ" => leftJWeight t q hq1
local notation "hσ" => continuous_leftJWeight t q ht hq hq1
local notation "hQ" => fun z => le_of_lt (hq1 z)
local notation "Y" => fun z => C.wLp (-(t z)) (Q₀ z)
local notation "D" => fun z => C.EdomDual (s := t z) (p := P z) (q := Q₀ z)
local notation "Jt" => fun z => C.formTranspose (s := t z) (p := P z) (q := Q₀ z) (And.left (And.right (And.right (hz z)))) (And.left (And.right (And.right (And.right (hz z))))) (C.deRhamThetaJForm (t := t z) (p := P z) (a z))
local notation "Wt" => fun z => C.rhoWedgeAdjointOp (-(t z)) (Q₀ z)
local notation "Pt" => fun z => C.formTranspose (s := t z) (p := P z) (q := Q₀ z) (And.left (And.right (And.right (hz z)))) (And.left (And.right (And.right (And.right (hz z))))) (C.thetaRightPForm (hz z))

def rawTestConstant (ω : testFormSubmodule (V := V)) : C.WeightedRawSection σ :=
  WeightedRawSection.const (C.frmT ω.val) (fun _ => ⟨univ,isOpen_univ,mem_univ _,
    fun w _ _ => C.pt_test_memLp ω.val ω.property (w.1/w.2) (ENNReal.ofReal w.2)⟩)

include ht ha hp hq hp1 hz in
noncomputable def leftRawJTest (ω : testFormSubmodule (V := V)) : C.WeightedRawSection σ :=
  C.deRhamLeftJRawSection t a p q ht ha hp hq hp1 hq1 hz (0,C.frmT ω.val) ⟨ω.val,ω.property,rfl⟩

include ht ha hp hq hp1 hz in
noncomputable def leftRawJWedge (ω : testFormSubmodule (V := V)) : C.WeightedRawSection σ :=
  C.deRhamLeftJRawSection t a p q ht ha hp hq hp1 hq1 hz (0,fun x => C.rhoWedgeAdjointField x (C.frmT ω.val x))
    (C.rhoWedgeAdjointField_test ⟨ω.val,ω.property,rfl⟩)

include ht ha hp hq hp1 hz in
noncomputable def leftRawPTest (ω : testFormSubmodule (V := V)) : C.WeightedRawSection σ :=
  let F := C.deRhamLeftJRawSection t a p q ht ha hp hq hp1 hq1 hz (1,0)
    ((C.isTestF_iff_contDiff_hasCompactSupport _).mpr ⟨contDiff_const,HasCompactSupport.zero⟩)
  F.smul (fun z => C.thetaLeftPScalar (a z) ω) (C.continuous_thetaLeftPScalar a ha ω) hσ hQ

include ht ha hp hq hp1 hz in
noncomputable def leftRawGraphSnd (y : C.testDualCore) : C.WeightedRawSection σ :=
  let Fu := C.rawTestConstant t q hq1 y.val.1
  let Jv := C.leftRawJTest t a p q ht ha hp hq hp1 hq1 hz y.val.2
  let Ju := C.leftRawJTest t a p q ht ha hp hq hp1 hq1 hz y.val.1
  let WJu := Ju.pointMap C.rhoWedgeAdjointField C.rhoWedgeAdjointField_smooth.continuous
    C.rhoWedgeAdjointBound_nonneg C.rhoWedgeAdjointField_bound hσ
  let Pu := C.leftRawPTest t a p q ht ha hp hq hp1 hq1 hz y.val.1
  let JWu := C.leftRawJWedge t a p q ht ha hp hq hp1 hq1 hz y.val.1
  let c (z : Z) := (a z : ℂ)
  let hc : Continuous c := Complex.continuous_ofReal.comp ha
  (((Fu.sub Jv hσ hQ).sub (WJu.smul c hc hσ hQ) hσ hQ).sub Pu hσ hQ).sub (JWu.smul c hc hσ hQ) hσ hQ

include ht ha hp hq hp1 hz in
theorem leftRawJTest_rep (ω : testFormSubmodule (V := V)) (z : Z) :
    (((Jt z) (C.testFormAmbientEmb (-(t z)) (Q₀ z) ω) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (C.leftRawJTest t a p q ht ha hp hq hp1 hq1 hz ω).raw z := by
  rw [C.thetaLeftJForm_JAtop (hz z)]
  have h := C.leftJ_test_rep (s := t z) (a := a z) (p₀ := P z) (q₀ := Q₀ z) (0,C.frmT ω.val) ⟨ω.val,ω.property,rfl⟩
  exact Filter.EventuallyEq.of_eq (congrArg (fun u : C.Amb => (u : V → Lam V)) h.symm)

include ht ha hp hq hp1 hz in
theorem leftRawJWedge_rep (ω : testFormSubmodule (V := V)) (z : Z) :
    (((Jt z) ((Wt z) (C.testFormAmbientEmb (-(t z)) (Q₀ z) ω)) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (C.leftRawJWedge t a p q ht ha hp hq hp1 hq1 hz ω).raw z := by
  let f := fun x => C.rhoWedgeAdjointField x (C.frmT ω.val x)
  let hf : C.IsTestF f := C.rhoWedgeAdjointField_test ⟨ω.val,ω.property,rfl⟩
  have he : (Wt z) (C.testFormAmbientEmb (-(t z)) (Q₀ z) ω) = (C.hatTest (-(t z)) (Q₀ z) (0,f) hf).2 :=
    Subtype.ext (C.leftWedge_test_rep (s := t z) (q₀ := Q₀ z) ω)
  rw [he,C.thetaLeftJForm_JAtop (hz z)]
  have h := C.leftJ_test_rep (s := t z) (a := a z) (p₀ := P z) (q₀ := Q₀ z) (0,f) hf
  exact Filter.EventuallyEq.of_eq (congrArg (fun u : C.Amb => (u : V → Lam V)) h.symm)

include ht ha hp hq hp1 hz in
theorem leftRawPTest_rep (ω : testFormSubmodule (V := V)) (z : Z) :
    (((Pt z) (C.testFormAmbientEmb (-(t z)) (Q₀ z) ω) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (C.leftRawPTest t a p q ht ha hp hq hp1 hq1 hz ω).raw z := by
  exact C.leftRawPRep_aux (hz z) ω

omit [CompactSpace Z] in
theorem raw_sub_eq_aux {ρ : Z → ℝ × Ioi (0:ℝ)} (F G : C.WeightedRawSection ρ) (hρ : Continuous ρ)
    (hp : ∀ z, 1 ≤ (ρ z).2.val) (z : Z) : (F.sub G hρ hp).raw z = F.raw z-G.raw z := (sub_eq_add_neg _ _).symm

include ht ha hp hq hp1 hz in
theorem leftRawGraphSnd_eq (y : C.testDualCore) (z : Z) :
    (C.leftRawGraphSnd t a p q ht ha hp hq hp1 hq1 hz y).raw z = C.frmT y.val.1.val -
      (C.leftRawJTest t a p q ht ha hp hq hp1 hq1 hz y.val.2).raw z -
      (a z:ℂ) • pointFieldRaw C.rhoWedgeAdjointField ((C.leftRawJTest t a p q ht ha hp hq hp1 hq1 hz y.val.1).raw z) -
      (C.leftRawPTest t a p q ht ha hp hq hp1 hq1 hz y.val.1).raw z -
      (a z:ℂ) • (C.leftRawJWedge t a p q ht ha hp hq hp1 hq1 hz y.val.1).raw z := by
  simp only [leftRawGraphSnd,raw_sub_eq_aux]
  rfl

include ht ha hp hq hp1 hz in
theorem leftRawGraphSnd_rep (y : C.testDualCore) (z : Z) :
    (((C.thetaLeftContraction (hz z) (C.testDualGraphEmb (s := t z) (p := P z) (q := Q₀ z) y)).val.2 : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (C.leftRawGraphSnd t a p q ht ha hp hq hp1 hq1 hz y).raw z := by
  let u := C.testFormAmbientEmb (-(t z)) (Q₀ z) y.val.1
  let v := C.testFormAmbientEmb (-(t z)) (Q₀ z) y.val.2
  let J := Jt z
  let W := Wt z
  let P₁ := Pt z
  let c : ℂ := a z
  have hval := C.thetaLeftContraction_snd_wedge (hz z) (C.testDualGraphEmb (s := t z) (p := P z) (q := Q₀ z) y)
  change (C.thetaLeftContraction (hz z) (C.testDualGraphEmb (s := t z) (p := P z) (q := Q₀ z) y)).val.2 = u-J v-c • W (J u)-P₁ u-c • J (W u) at hval
  have hEqAe : ((((C.thetaLeftContraction (hz z) (C.testDualGraphEmb (s := t z) (p := P z) (q := Q₀ z) y)).val.2 : Y z) : C.Amb) : V → Lam V) =ᵐ[C.vol]
      (((u-J v-c • W (J u)-P₁ u-c • J (W u) : Y z) : C.Amb) : V → Lam V) :=
    Eventually.of_forall (congrFun (congrArg (fun u : Y z => ((u : C.Amb) : V → Lam V)) hval))
  have hu : ((u : C.Amb) : V → Lam V) =ᵐ[C.vol] C.frmT y.val.1.val := C.testWeighted_coe y.val.1
  have hJu := C.leftRawJTest_rep t a p q ht ha hp hq hp1 hq1 hz y.val.1 z
  have hJv := C.leftRawJTest_rep t a p q ht ha hp hq hp1 hq1 hz y.val.2 z
  have hWJu : ((W (J u) : C.Amb) : V → Lam V) =ᵐ[C.vol] pointFieldRaw C.rhoWedgeAdjointField ((C.leftRawJTest t a p q ht ha hp hq hp1 hq1 hz y.val.1).raw z) :=
    (C.rhoWedgeAdjointOp_coe (J u)).trans (hJu.mono fun x hx => congrArg (C.rhoWedgeAdjointField x) hx)
  have hPu := C.leftRawPTest_rep t a p q ht ha hp hq hp1 hq1 hz y.val.1 z
  have hJWu := C.leftRawJWedge_rep t a p q ht ha hp hq hp1 hq1 hz y.val.1 z
  have hf := C.weightedRaw_sub_ae (C.weightedRaw_sub_ae (C.weightedRaw_sub_ae (C.weightedRaw_sub_ae hu hJv)
    (C.weightedRaw_smul_ae c hWJu)) hPu) (C.weightedRaw_smul_ae c hJWu)
  exact (hEqAe.trans hf).trans (Eventually.of_forall (congrFun (C.leftRawGraphSnd_eq t a p q ht ha hp hq hp1 hq1 hz y z).symm))


end Bost.Lafforgue.Chart
