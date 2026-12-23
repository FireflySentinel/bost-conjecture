module

public import Bost.Almost.GradeRaw
public import Bost.Almost.GraphOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem lamGradingAmb_act (g : Q) (f : C.Amb) :
    C.actAmb g (C.lamGradingAmb f) = C.lamGradingAmb (C.actAmb g f) := by
  apply AEEqFun.ext
  have h := (C.pt_coe_actAmb g (C.lamGradingAmb f)).trans (C.pt_actRaw_congr g (C.lamGradingAmb_ae f))
  have h1 := C.lamGradingAmb_ae (C.actAmb g f)
  have h2 := C.pt_coe_actAmb g f
  filter_upwards [h,h1,h2] with x hx h1x h2x
  rw [hx,h1x,h2x,C.actRaw_grade]


end Bost.Lafforgue.Chart
