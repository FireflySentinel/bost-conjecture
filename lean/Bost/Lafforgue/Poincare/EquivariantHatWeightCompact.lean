module

public import Bost.Lafforgue.Poincare.EquivariantWeightCompact

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem Jop_snd_eq_Jform {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (x : ℂ × C.wLp s p) :
    (C.Jop s p x).2 = C.JformOp hz x.2 := congrArg Prod.snd (C.Jop_ignore_scalar hz x)

noncomputable def hatFormLift {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (F : C.wLp s p →L[ℂ] C.wLp s p) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)).comp (F.comp (ContinuousLinearMap.snd ℂ _ _))

theorem hatFormLift_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : C.wLp s p →L[ℂ] C.wLp s p}
    (hF : IsCompactOperator F) : IsCompactOperator (C.hatFormLift F) :=
  (hF.comp_clm (ContinuousLinearMap.snd ℂ ℂ (C.wLp s p))).clm_comp (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p))

theorem hatFormLift_comp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (F G : C.wLp s p →L[ℂ] C.wLp s p) :
    (C.hatFormLift F).comp (C.hatFormLift G) = C.hatFormLift (F.comp G) := by
  ext x <;> rfl

noncomputable def hatJscalar {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (ContinuousLinearMap.inl ℂ ℂ (C.wLp s p)).comp ((ContinuousLinearMap.fst ℂ _ _).comp (C.Jop s p))

theorem hatJscalar_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] : IsCompactOperator (C.hatJscalar (s := s) (p := p)) :=
  (isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℂ ℂ (C.wLp s p))).comp_clm (C.Jop s p) |>.clm_comp (ContinuousLinearMap.inl ℂ ℂ (C.wLp s p))

theorem Jop_decompose {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    C.Jop s p = C.hatJscalar + C.hatFormLift (C.JformOp hz) := by
  apply ContinuousLinearMap.ext
  intro x
  exact Prod.ext (by simp [hatJscalar,hatFormLift]) (by simpa [hatJscalar,hatFormLift] using C.Jop_snd_eq_Jform hz x)

noncomputable def weightWedgeOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : ℝ) (g : Q) : C.wLp s p →L[ℂ] C.wLp s p :=
  C.wedgeMulOp (fderiv ℝ (C.realWeightRatio α g)) ((C.realWeightRatio_smooth α g).continuous_fderiv (by simp))
    (weightRatioD_nonneg (V := V) α g) (C.realWeightRatio_deriv_bound α g)

noncomputable def hatWeightScalarDefect {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)).comp (((ContinuousLinearMap.id ℂ ℂ).smulRight
    (C.oneW hz-C.weightFormOp α g (C.oneW hz))).comp (ContinuousLinearMap.fst ℂ _ _))

theorem hatWeightScalarDefect_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    IsCompactOperator (C.hatWeightScalarDefect hz α g) := by
  unfold hatWeightScalarDefect
  exact ((isCompactOperator_of_locallyCompactSpace_rng ((ContinuousLinearMap.id ℂ ℂ).smulRight
    (C.oneW hz-C.weightFormOp α g (C.oneW hz)))).comp_clm (ContinuousLinearMap.fst ℂ ℂ (C.wLp s p))).clm_comp (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p))

theorem hatWeightDefect_decompose {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    C.hatWeightDefect hz α g = C.hatWeightScalarDefect hz α g + C.hatFormLift (C.weightWedgeOp α g) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Prod.ext
  · simp [hatWeightDefect,hatMultiplierDefect,hatWeightScalarDefect,hatFormLift]
  · simp [hatWeightDefect,hatMultiplierDefect,hatWeightScalarDefect,hatFormLift,weightWedgeOp,weightFormOp,add_comm]

theorem hatWeightDefect_Jop_compact_left {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    IsCompactOperator ((C.hatWeightDefect hz α g).comp (C.Jop s p)) := by
  let J := C.Jop s p
  let D := C.hatWeightDefect hz α g
  let A := C.hatWeightScalarDefect hz α g
  let W := C.hatFormLift (C.weightWedgeOp (s := s) (p := p) α g)
  let B := C.hatJscalar (s := s) (p := p)
  let K := C.hatFormLift (C.JformOp hz)
  have hA := C.hatWeightScalarDefect_compact hz α g
  have hB := C.hatJscalar_compact (s := s) (p := p)
  have hW : IsCompactOperator (W.comp K) := by
    dsimp [W,K]
    rw [C.hatFormLift_comp]
    exact C.hatFormLift_compact (C.wedgeMulOp_Jform_compact_left hz _ _ _ _ (C.realWeightRatio_deriv_far α g))
  have he : D.comp J = A.comp J + W.comp B + W.comp K := by
    rw [show D = A+W from C.hatWeightDefect_decompose hz α g,show J = B+K from C.Jop_decompose hz]
    apply ContinuousLinearMap.ext
    intro x
    simp only [add_apply,ContinuousLinearMap.comp_apply,map_add]
    abel
  change IsCompactOperator (D.comp J)
  rw [he]
  exact ((hA.comp_clm J).add (hB.clm_comp W)).add hW

theorem hatWeightDefect_Jop_compact_right {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    IsCompactOperator ((C.Jop s p).comp (C.hatWeightDefect hz α g)) := by
  let J := C.Jop s p
  let D := C.hatWeightDefect hz α g
  let A := C.hatWeightScalarDefect hz α g
  let W := C.hatFormLift (C.weightWedgeOp (s := s) (p := p) α g)
  let B := C.hatJscalar (s := s) (p := p)
  let K := C.hatFormLift (C.JformOp hz)
  have hA := C.hatWeightScalarDefect_compact hz α g
  have hB := C.hatJscalar_compact (s := s) (p := p)
  have hW : IsCompactOperator (K.comp W) := by
    dsimp [W,K]
    rw [C.hatFormLift_comp]
    exact C.hatFormLift_compact (C.wedgeMulOp_Jform_compact_right hz _ _ _ _ (C.realWeightRatio_deriv_far α g))
  have he : J.comp D = J.comp A + B.comp W + K.comp W := by
    rw [show D = A+W from C.hatWeightDefect_decompose hz α g,show J = B+K from C.Jop_decompose hz]
    apply ContinuousLinearMap.ext
    intro x
    simp only [add_apply,ContinuousLinearMap.comp_apply,map_add]
    abel
  change IsCompactOperator (J.comp D)
  rw [he]
  exact ((hA.clm_comp J).add (hB.comp_clm W)).add hW

noncomputable def hatWeightJComm {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : ℝ) (g : Q) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (C.Jop s p).comp (C.hatWeightOp α g)-(C.hatWeightOp α g).comp (C.Jop s p)

theorem hatWeightJComm_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q) :
    IsCompactOperator (C.hatWeightJComm (s := s) (p := p) α g) := by
  let F := (C.weightJformComm hz α g).comp (ContinuousLinearMap.snd ℂ ℂ (C.wLp s p))
  apply compact_of_snd_aux _ F ((C.weightJformComm_compact hz α g).comp_clm _)
  intro x
  change (C.Jop s p (C.hatWeightOp α g x)).2 - C.weightFormOp α g (C.Jop s p x).2 = _
  rw [C.Jop_snd_eq_Jform hz,C.Jop_snd_eq_Jform hz]
  rfl

end Chart

end Bost.Lafforgue
