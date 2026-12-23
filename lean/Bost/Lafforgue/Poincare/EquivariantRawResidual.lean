module

public import Bost.Lafforgue.Poincare.EquivariantParameterResidual
public import Bost.Lafforgue.Poincare.EquivariantThetaGraph

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def multiplierAmb (m : V → ℝ) (f : C.Amb) : C.Amb :=
  C.ambOf (fun y => (m y:ℂ) • f y)

noncomputable def hatMultiplierAmb (m : V → ℝ) (x : ℂ × C.Amb) : ℂ × C.Amb :=
  (x.1,C.multiplierAmb m x.2)

noncomputable def hatMultiplierDefectAmb (m : V → ℝ) (x : ℂ × C.Amb) : ℂ × C.Amb :=
  (0,C.ambOf (C.wedgeRaw (fderiv ℝ m) (x.2 : V → Lam V))+x.1 • (C.oneAmb-C.multiplierAmb m C.oneAmb))

theorem scalarMulOp_amb_raw {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (m : V → ℝ) (hm : Continuous m) {A : ℝ} (hA : 0 ≤ A) (hAb : ∀ x, |m x| ≤ A) (f : C.wLp s p) :
    (C.scalarMulOp m hm hA hAb f : C.Amb) = C.multiplierAmb m f := rfl

theorem wedgeMulOp_amb_raw {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (β : V → V →L[ℝ] ℝ) (hβ : Continuous β) {B : ℝ} (hB : 0 ≤ B)
    (hBb : ∀ x, ‖(β x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ B) (f : C.wLp s p) :
    (C.wedgeMulOp β hβ hB hBb f : C.Amb) = C.ambOf (C.wedgeRaw β (f : C.Amb)) := by
  change C.ambOf (pointFieldRaw (C.wedgeField β) (f : C.Amb)) = _
  exact congrArg C.ambOf (funext fun x => C.wedgeField_apply β x (f : C.Amb))

theorem hatScalarMulOp_embed_raw {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (m : V → ℝ) (hm : Continuous m) {A : ℝ} (hA : 0 ≤ A) (hAb : ∀ x, |m x| ≤ A) (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.hatScalarMulOp m hm hA hAb x) = C.hatMultiplierAmb m (C.hatEmbed s p x) := rfl

theorem hatMultiplierDefect_embed_raw {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (m : V → ℝ) (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAb : ∀ x, |m x| ≤ A)
    (hBb : ∀ x, ‖(fderiv ℝ m x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ B)
    (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.hatMultiplierDefect hz m hm hA hB hAb hBb x) = C.hatMultiplierDefectAmb m (C.hatEmbed s p x) := by
  apply Prod.ext
  · rfl
  · change ((C.wedgeMulOp (fderiv ℝ m) (hm.continuous_fderiv (by simp)) hB hBb x.2 +
        x.1 • (C.oneW hz-C.scalarMulOp m hm.continuous hA hAb (C.oneW hz)) : C.wLp s p) : C.Amb) = _
    rw [Submodule.coe_add,Submodule.coe_smul,Submodule.coe_sub,C.coe_oneW,C.wedgeMulOp_amb_raw,C.scalarMulOp_amb_raw,C.coe_oneW]
    rfl

noncomputable def weightResidualAmb (α : ℝ) (g : Q) (x : ℂ × C.Amb) : ℂ × C.Amb :=
  C.hatMultiplierAmb (C.realWeightRatio (-α) g)
    (C.conjOp C.JAmb g (C.hatMultiplierAmb (C.realWeightRatio α g) x))-C.JAmb x

noncomputable def weightResidualDefectAmb (α : ℝ) (g : Q) (x : ℂ × C.Amb) : ℂ × C.Amb :=
  C.hatMultiplierDefectAmb (C.realWeightRatio (-α) g)
    (C.conjOp C.JAmb g (C.hatMultiplierAmb (C.realWeightRatio α g) x)) -
  C.hatMultiplierAmb (C.realWeightRatio (-α) g)
    (C.conjOp C.JAmb g (C.hatMultiplierDefectAmb (C.realWeightRatio α g) x))

theorem hatConjugateJ_embed {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q)
    (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.hatConjugateJ hz g x) = C.conjOp C.JAmb g (C.hatEmbed s p x) := by
  exact C.hatConjEmbed (C.Jop s p).toLinearMap C.JAmb (fun y => Prod.ext (C.Jop_apply hz y).1 (C.Jop_apply hz y).2) g x

theorem weightedResidual_embed {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q)
    (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.weightedResidualOp hz α g x) = C.weightResidualAmb α g (C.hatEmbed s p x) := by
  unfold weightedResidualOp weightResidualAmb
  rw [sub_apply,map_sub]
  simp only [comp_apply]
  rw [show C.hatEmbed s p (C.Jop s p x) = C.JAmb (C.hatEmbed s p x) from Prod.ext (C.Jop_apply hz x).1 (C.Jop_apply hz x).2]
  have hM (a : ℝ) (u : ℂ × C.wLp s p) : C.hatEmbed s p (C.hatWeightOp a g u) =
      C.hatMultiplierAmb (C.realWeightRatio a g) (C.hatEmbed s p u) := rfl
  rw [hM,C.hatConjugateJ_embed,hM]

theorem weightedResidualDefect_embed {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (α : ℝ) (g : Q)
    (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.weightedResidualDefect hz α g x) = C.weightResidualDefectAmb α g (C.hatEmbed s p x) := by
  unfold weightedResidualDefect weightResidualDefectAmb
  rw [sub_apply,map_sub]
  simp only [comp_apply]
  have hM (a : ℝ) (u : ℂ × C.wLp s p) : C.hatEmbed s p (C.hatWeightOp a g u) =
      C.hatMultiplierAmb (C.realWeightRatio a g) (C.hatEmbed s p u) := rfl
  have hD (a : ℝ) (u : ℂ × C.wLp s p) : C.hatEmbed s p (C.hatWeightDefect hz a g u) =
      C.hatMultiplierDefectAmb (C.realWeightRatio a g) (C.hatEmbed s p u) :=
    C.hatMultiplierDefect_embed_raw hz _ _ _ _ _ _ _
  rw [hD,hM,C.hatConjugateJ_embed,C.hatConjugateJ_embed,hM,hD]

end Chart

end Bost.Lafforgue
