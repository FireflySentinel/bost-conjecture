module

public import Bost.Lafforgue.Poincare.Graph
public import Bost.Lafforgue.Poincare.Action

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def pairing (b : V → Lam V) (f : C.Amb) : ℂ :=
  ∫ z, Lam.bil V (b z) ((f : V → Lam V) z) ∂C.vol

noncomputable def pairHat (y x : ℂ × C.Amb) : ℂ := y.1 * x.1 + C.pairing (y.2 : V → Lam V) x.2

noncomputable def ambOf' (y : ℂ × (V → Lam V)) : ℂ × C.Amb := (y.1, C.ambOf y.2)

def IsTestF (b : V → Lam V) : Prop := ∃ ω : TForm V, ω.IsTest ∧ b = C.frmT ω

noncomputable def conjOp (T : ℂ × C.Amb → ℂ × C.Amb) (g : Q) (x : ℂ × C.Amb) : ℂ × C.Amb :=
  ((T (x.1, C.actAmb g⁻¹ x.2)).1, C.actAmb g (T (x.1, C.actAmb g⁻¹ x.2)).2)

noncomputable def finRankOp {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (x : ℂ × C.Amb) :
    ℂ × C.Amb :=
  (∑ i, ((b i).1 * x.1 + C.pairing (b i).2 x.2) * (a i).1,
    ∑ i, ((b i).1 * x.1 + C.pairing (b i).2 x.2) • C.ambOf (a i).2)

noncomputable def daugF (y : ℂ × (V → Lam V)) : ℂ × (V → Lam V) :=
  (0, C.frmT (daug (y.1, C.unfrm y.2)).2)

end Chart

end Bost.Lafforgue
