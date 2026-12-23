module

public import Bost.Almost.DeRhamRightFieldReadout

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (ρ : Z → ℝ × Ioi (0:ℝ)) (α : Z → ℝ) (hρ : Continuous ρ) (hα : Continuous α)
    (hz : ∀ z, C.regionA (ρ z).1 (α z) (ENNReal.ofReal (ρ z).2.val))
    [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)]

omit [CompactSpace Z] [∀ (z : Z), Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)] in
theorem WeightedRawSection.raw_sub' (F G : C.WeightedRawSection ρ) (hc : Continuous ρ) (hp : ∀ z, 1 ≤ (ρ z).2.val) (z : Z) :
    (F.sub G hc hp).raw z = F.raw z-G.raw z := (sub_eq_add_neg _ _).symm

omit [∀ (z : Z), Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)] in
theorem rawRightJFirst_eq (ω : TForm V) (hω : ω.IsTest) (z : Z) :
    (C.rawRightJFirst ρ α hρ hα hz ω hω).raw z = (C.JAraw (α z) (0,C.frmT ω)).2 := rfl

omit [∀ (z : Z), Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)] in
theorem rawRightJSecond_eq (ω : TForm V) (hω : ω.IsTest) (z : Z) :
    (C.rawRightJSecond ρ α hρ hα hz ω hω).raw z =
      C.frmT ω - (C.JAraw (α z) (0,C.frmT ω.d)).2 -
      (α z:ℂ) • (C.JAraw (α z) (0,C.frmT (rhoWedgeForm ω))).2 -
      (C.JAraw (α z) (0,C.frmT ω)).1 • thetaRaw (α z) (C.oneAmb : V → Lam V) -
      (α z:ℂ) • pointFieldRaw (C.wedgeField (fderiv ℝ rhoP)) (C.JAraw (α z) (0,C.frmT ω)).2 := by
  simp only [rawRightJSecond,WeightedRawSection.raw_sub']
  rfl

local notation "F" => C.deRhamRightField ρ hρ

abbrev deRhamRightJFiber (z : Z) : (F).Fiber z →L[ℂ] (F).Fiber z := C.deRhamThetaJ (α z) (hz z)

theorem deRhamRightJFiber_norm_core (ω η : testFormSubmodule (V := V)) (z : Z) :
    ‖C.deRhamRightJFiber ρ α hρ hz z ((F).emb z ω)-(F).emb z η‖ =
      max (C.testWeightedNorm ((C.rawRightJFirst ρ α hρ hα hz ω.val ω.property).raw z-C.frmT η.val) (ρ z))
        (C.testWeightedNorm ((C.rawRightJSecond ρ α hρ hα hz ω.val ω.property).raw z-C.frmT η.val.d) (ρ z)) := by
  let j := C.deRhamRightJFiber ρ α hρ hz z ((F).emb z ω)
  let x := (F).emb z η
  have h₁ := C.deRhamThetaJ_test_first (hz z) ω
  have h₂ := C.deRhamThetaJ_test_second (hz z) ω
  change max ‖j.val.1-x.val.1‖ ‖j.val.2-x.val.2‖ = _
  have he₁ := C.weightedRaw_norm (C.weightedRaw_sub_ae h₁ (C.testWeighted_coe η))
  have he₂ := C.weightedRaw_norm (C.weightedRaw_sub_ae h₂ (C.testWeighted_coe (testFormDerivative η)))
  exact congrArg₂ max (he₁.trans (congrArg (fun f => C.testWeightedNorm (f-C.frmT η.val) (ρ z)) (C.rawRightJFirst_eq ρ α hρ hα hz ω.val ω.property z).symm))
    (he₂.trans (congrArg (fun f => C.testWeightedNorm (f-C.frmT η.val.d) (ρ z)) (C.rawRightJSecond_eq ρ α hρ hα hz ω.val ω.property z).symm))


theorem rightField_core_approx_aux {Y : Type*} [TopologicalSpace Y] (E : BanachField Y)
    (T : ∀ z, E.Fiber z → E.Fiber z) (hd : ∀ z, DenseRange (E.emb z))
    (hn : ∀ c d z₀, Tendsto (fun z => ‖T z (E.emb z c)-E.emb z d‖) (𝓝 z₀)
      (𝓝 ‖T z₀ (E.emb z₀ c)-E.emb z₀ d‖)) (c : E.Core) (z₀ : Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : E.Core, ∀ᶠ z in 𝓝 z₀, ‖T z (E.emb z c)-E.emb z d‖ < ε := by
  obtain ⟨_,⟨d,rfl⟩,hd'⟩ := Metric.mem_closure_iff.mp (hd z₀ (T z₀ (E.emb z₀ c))) ε hε
  exact ⟨d,(hn c d z₀).eventually_lt_const (by simpa only [dist_eq_norm] using hd')⟩

include hα in
theorem deRhamRightJFiber_core_continuous (ω η : testFormSubmodule (V := V)) (z₀ : Z) :
    Tendsto (fun z => ‖C.deRhamRightJFiber ρ α hρ hz z ((F).emb z ω)-(F).emb z η‖) (𝓝 z₀)
      (𝓝 ‖C.deRhamRightJFiber ρ α hρ hz z₀ ((F).emb z₀ ω)-(F).emb z₀ η‖) := by
  let A := C.rawRightJFirst ρ α hρ hα hz ω.val ω.property
  let B := C.rawRightJSecond ρ α hρ hα hz ω.val ω.property
  let U := C.rawTestSection ρ η.val η.property
  let V' := C.rawTestSection ρ η.val.d (GraphCutoff.isTest_d η.property)
  let R := A.sub U hρ (C.rightExponent_one_le ρ α hz)
  let S := B.sub V' hρ (C.rightExponent_one_le ρ α hz)
  have hR := R.norm_tendsto hρ (C.rightExponent_one_le ρ α hz) z₀
  have hS := S.norm_tendsto hρ (C.rightExponent_one_le ρ α hz) z₀
  have heq (z : Z) : ‖C.deRhamRightJFiber ρ α hρ hz z ((F).emb z ω)-(F).emb z η‖ =
      max (C.testWeightedNorm (R.raw z) (ρ z)) (C.testWeightedNorm (S.raw z) (ρ z)) := by
    have h₁ := WeightedRawSection.raw_sub' C ρ A U hρ (C.rightExponent_one_le ρ α hz) z
    have h₂ := WeightedRawSection.raw_sub' C ρ B V' hρ (C.rightExponent_one_le ρ α hz) z
    exact (C.deRhamRightJFiber_norm_core ρ α hρ hα hz ω η z).trans (congrArg₂ max
      (congrArg (fun f => C.testWeightedNorm f (ρ z)) h₁.symm)
      (congrArg (fun f => C.testWeightedNorm f (ρ z)) h₂.symm))
  have ht := hR.max hS
  have ht' := ht.congr' (Eventually.of_forall (fun z => (heq z).symm))
  exact (heq z₀).symm ▸ ht'

include hα in
theorem deRhamRightJFiber_core_approx (ω : testFormSubmodule (V := V)) (z₀ : Z) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : testFormSubmodule (V := V), ∀ᶠ z in 𝓝 z₀,
      ‖C.deRhamRightJFiber ρ α hρ hz z ((F).emb z ω)-(F).emb z η‖ < ε :=
  rightField_core_approx_aux (F) (fun z => C.deRhamRightJFiber ρ α hρ hz z)
    (fun z => C.testFormGraphEmb_dense (s := (ρ z).1) (p := ENNReal.ofReal (ρ z).2.val))
    (C.deRhamRightJFiber_core_continuous ρ α hρ hα hz) ω z₀ ε hε

end Bost.Lafforgue.Chart
