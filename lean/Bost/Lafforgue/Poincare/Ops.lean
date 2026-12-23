module

public import Bost.Lafforgue.Poincare.Spaces
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable def evalZero (a : Alt V 0) : ℂ := a Fin.elim0

noncomputable def constForm (c : ℂ) : TForm V
  | 0 => fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c
  | _ + 1 => 0

noncomputable def daug (x : ℂ × TForm V) : ℂ × TForm V :=
  (0, x.2.d + constForm x.1)

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def radialAt (u : V) (ω : TForm V) : TForm V := fun k x =>
  ∫ t in (0 : ℝ)..1, ((ω (k + 1) (C.geod u t x)).curryLeft
      (fderiv ℝ (fun s => C.geod u s x) t 1)).compContinuousLinearMap
    (fderiv ℝ (fun y => C.geod u t y) x)

noncomputable def bumpR (x y : V) : ℝ := Real.smoothTransition (2 - C.dist x y ^ 2)

noncomputable def bumpMass : ℝ := ∫ x, C.bumpR x 0 ∂C.vol

noncomputable def tauW (x y : V) : ℝ := C.bumpR x y / C.bumpMass

noncomputable def dtau (x y : V) : V →L[ℝ] ℝ := fderiv ℝ (C.tauW x) y

noncomputable def avgHom (x : V) (ω : TForm V) : TForm V := fun k y =>
  ∫ u, C.tauW x u • C.radialAt u ω k y ∂C.vol

noncomputable def epsAt (x : V) (ω : TForm V) : ℂ :=
  ∫ u, C.tauW x u • evalZero (ω 0 u) ∂C.vol

noncomputable def chain : (j : ℕ) → (Fin (j + 1) → V) → TForm V → TForm V
  | 0, xs => C.avgHom (xs 0)
  | j + 1, xs => C.avgHom (xs (Fin.last (j + 1))) ∘ chain j (Fin.init xs)

noncomputable def wedges : (j : ℕ) → (Fin (j + 1) → V) → TForm V → TForm V
  | 0, _ => id
  | j + 1, xs => wedges j (Fin.init xs) ∘ TForm.wedge (C.dtau (xs (Fin.last (j + 1))))

noncomputable def termK (j : ℕ) (xs : Fin (j + 1) → V) (ω : TForm V) : TForm V :=
  TForm.smulFun (C.tauW (xs 0)) (C.wedges j xs (C.chain j xs ω))

noncomputable def termE : (j : ℕ) → (Fin (j + 1) → V) → TForm V → TForm V
  | 0, xs => fun ω => TForm.smulFun (C.tauW (xs 0)) (constForm (C.epsAt (xs 0) ω))
  | j + 1, xs => fun ω => TForm.smulFun (C.tauW (xs 0)) (C.wedges (j + 1) xs
      (constForm (C.epsAt (xs (Fin.last (j + 1))) (C.chain j (Fin.init xs) ω))))

noncomputable def Kloc (ω : TForm V) : TForm V := fun k y =>
  ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), ((-1 : ℝ) ^ j) •
    ∫ xs, C.termK j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)

noncomputable def Eloc (ω : TForm V) : TForm V := fun k y =>
  ∑ j ∈ Finset.range (Module.finrank ℝ V + 1),
    ∫ xs, C.termE j xs ω k y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)

noncomputable def Jaug (x : ℂ × TForm V) : ℂ × TForm V :=
  (evalZero (C.Eloc x.2 0 0), C.Kloc x.2 + C.radialAt 0 (C.Eloc x.2))

noncomputable def unfrm (f : V → Lam V) : TForm V := fun k A =>
  if hk : k < Module.finrank ℝ V + 1 then
    ((toFib V k).symm (WithLp.ofLp (f A) ⟨k, hk⟩)).compContinuousLinearMap
      (C.frame A : V →L[ℝ] V)
  else 0

noncomputable def Kraw (f : V → Lam V) : V → Lam V := C.frmT (C.Kloc (C.unfrm f))

noncomputable def Eraw (f : V → Lam V) : V → Lam V := C.frmT (C.Eloc (C.unfrm f))

noncomputable def Iraw (f : V → Lam V) : V → Lam V := C.frmT (C.radialAt 0 (C.unfrm f))

noncomputable def E0raw (f : V → Lam V) : ℂ := evalZero (C.Eloc (C.unfrm f) 0 0)

def region (s : ℝ) (p : ℝ≥0∞) : Prop :=
  1 < p ∧ p ≠ ∞ ∧ 0 < s ∧ ((Module.finrank ℝ V : ℝ) - 1) * Real.sqrt C.curv < s * p.toReal

noncomputable def Jraw (x : ℂ × (V → Lam V)) : ℂ × (V → Lam V) :=
  ((C.Jaug (x.1, C.unfrm x.2)).1, C.frmT (C.Jaug (x.1, C.unfrm x.2)).2)

noncomputable def JAmb (x : ℂ × C.Amb) : ℂ × C.Amb :=
  ((C.Jraw (x.1, (x.2 : V → Lam V))).1, C.ambOf (C.Jraw (x.1, (x.2 : V → Lam V))).2)

noncomputable def actRaw (g : Q) (f : V → Lam V) : V → Lam V :=
  C.frmT (TForm.act g (C.unfrm f))

noncomputable def actAmb (g : Q) (f : C.Amb) : C.Amb :=
  C.ambOf (C.actRaw g (f : V → Lam V))

end Chart

end Bost.Lafforgue
