module

public import Bost.Lafforgue.Poincare.WeilSmoothK

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem contDiff_epsAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ω : P → TForm V}
    (hΩ : TForm.JSmooth Ω) : ContDiff ℝ (⊤ : ℕ∞) (fun q : P × V => C.epsAt q.2 (Ω q.1)) :=
  C.contDiff_epsAt' hΩ

theorem jsmooth_chain' (m : ℕ) {ω : TForm V} (hω : ω.Smooth) :
    TForm.JSmooth (fun xs : Fin m → V => C.chain' m xs ω) :=
  C.jsmooth_chain'' m hω

theorem smooth_chain' (m : ℕ) (xs : Fin m → V) {ω : TForm V} (hω : ω.Smooth) :
    (C.chain' m xs ω).Smooth :=
  (C.jsmooth_chain'' m hω).smooth xs

theorem avgHom_add (x : V) {ω η : TForm V} (hω : ω.Smooth) (hη : η.Smooth) :
    C.avgHom x (ω + η) = C.avgHom x ω + C.avgHom x η :=
  C.avgHom_add' x hω hη

theorem avgHom_smul (x : V) (c : ℝ) (ω : TForm V) : C.avgHom x (c • ω) = c • C.avgHom x ω :=
  C.avgHom_smul' x c ω

theorem avgHom_add_constForm (x : V) (c : ℂ) (ω : TForm V) :
    C.avgHom x (ω + constForm c) = C.avgHom x ω :=
  C.avgHom_add_constForm' x c ω

theorem isTest_Kloc' {ω : TForm V} (hω : ω.IsTest) : (C.Kloc ω).IsTest :=
  C.weilSmooth_isTest_Kloc hω

theorem isTest_Eloc' {ω : TForm V} (hω : ω.IsTest) : (C.Eloc ω).IsTest :=
  C.weilSmooth_isTest_Eloc hω

theorem d_Kloc {ω : TForm V} (hω : ω.IsTest) :
    (C.Kloc ω).d = fun k y => ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
      ((-1 : ℝ) ^ j) • ∫ xs, (C.termK j xs ω).d k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
  C.weilSmooth_d_Kloc hω

end Chart

end Bost.Lafforgue
