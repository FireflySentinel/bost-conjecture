module

public import Bost.Lafforgue.Poincare.WeilAct
public import Bost.Lafforgue.Poincare.WeilFubiniMain

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem isTest_Kloc (ω : TForm V) (hω : ω.IsTest) : (C.Kloc ω).IsTest :=
  C.isTest_Kloc' hω

theorem isTest_Eloc (ω : TForm V) (hω : ω.IsTest) : (C.Eloc ω).IsTest :=
  C.isTest_Eloc' hω

theorem Kloc_homotopy (ω : TForm V) (hω : ω.IsTest) :
    (C.Kloc ω).d + C.Kloc ω.d = ω - C.Eloc ω :=
  C.Kloc_homotopy' hω

theorem Jaug_homotopy (c : ℂ) (ω : TForm V) (hω : ω.IsTest) :
    C.Jaug (daug (c, ω)) + daug (C.Jaug (c, ω)) = (c, ω) :=
  C.Jaug_homotopy' c hω

theorem act_Kloc (g : Q) (ω : TForm V) : TForm.act g (C.Kloc ω) = C.Kloc (TForm.act g ω) :=
  C.act_Kloc' g ω

theorem act_Eloc (g : Q) (ω : TForm V) : TForm.act g (C.Eloc ω) = C.Eloc (TForm.act g ω) :=
  C.act_Eloc' g ω

end Chart

end Bost.Lafforgue
