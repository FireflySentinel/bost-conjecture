module

public import Bost.Almost.GradeAmbientAction
public import Bost.Almost.GradeContraction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem injective_comm {X Y : Type*} (e : X → Y) (he : Function.Injective e) (A G : X → X) (A' G' : Y → Y)
    (hA : ∀ x, e (A x) = A' (e x)) (hG : ∀ x, e (G x) = G' (e x))
    (hh : ∀ x, A' (G' (e x)) = G' (A' (e x))) (x : X) : A (G x) = G (A x) := by
  apply he
  rw [hA,hG,hG,hA,hh]

def hatActAmb (g : Q) (x : ℂ × C.Amb) := (x.1,C.actAmb g x.2)

theorem hatActAmb_grade (g : Q) (x : ℂ × C.Amb) :
    C.hatActAmb g (C.hatGradingAmb x) = C.hatGradingAmb (C.hatActAmb g x) :=
  Prod.ext rfl (C.lamGradingAmb_act g x.2)

theorem hatFormAct_embed {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : Q) (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.hatFormAct s p g x) = C.hatActAmb g (C.hatEmbed s p x) := rfl

theorem hatGrading_act {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : Q) (x : ℂ × C.wLp s p) :
    C.hatFormAct s p g (C.hatGrading s p x) = C.hatGrading s p (C.hatFormAct s p g x) :=
  injective_comm (C.hatEmbed s p) (C.hatEmbed_injective s p) (C.hatFormAct s p g) (C.hatGrading s p)
    (C.hatActAmb g) C.hatGradingAmb (C.hatFormAct_embed g) (C.hatGrading_embed (s := s) (p := p))
    (fun y => C.hatActAmb_grade g (C.hatEmbed s p y)) x

end Bost.Lafforgue.Chart
