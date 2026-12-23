module

public import Bost.Almost.CliffordRepresentationCore

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac ContinuousLinearMap MeasureTheory
open scoped ENNReal ZeroAtInfty InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

local notation "L2" => Lp (Lam V) 2 C.vol
local notation "CS" => C₀(V, CliffordFibre V)
local instance cliffordRepresentationEquivLamNormedAdd : NormedAddCommGroup (Lam V) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordRepresentationEquivLamComplex : NormedSpace ℂ (Lam V) :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordRepresentationEquivLamInner : InnerProductSpace ℂ (Lam V) := instInnerProductSpaceLam
local instance cliffordRepresentationEquivLamComplete : CompleteSpace (Lam V) := instCompleteSpaceLam
local instance cliffordRepresentationEquivExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordRepresentationEquivInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordRepresentationEquivComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

def cliffordTranslatedSection [IsTopologicalGroup Q] (g : Q) (f : CS) : CS := C.cliffordAction g f

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordTranslatedSection_apply [IsTopologicalGroup Q] (g : Q) (f : CS) (x : V) :
    C.cliffordTranslatedSection g f x = C.cliffordTransport g x (f (g⁻¹ • x)) := rfl

private theorem cliffordAct_lam_coe (g : Q) (u : L2) :
    (C.deRhamHilbertAct g u : V → Lam V) =ᵐ[C.vol]
      fun x => C.lamTransport g x (u (g⁻¹ • x)) := by
  refine (C.deRhamHilbertAct_coe g u).trans (.of_forall fun x => ?_)
  rw [C.pt_actRaw_eq]
  have h := C.lamTransport_apply g x (u (g⁻¹ • x))
  rw [C.pt_actRaw_eq] at h
  exact h.symm

omit [MeasurableSpace V] [BorelSpace V] in
private theorem cliffordTransport_point [IsTopologicalGroup Q] (g : Q) (f : CS) (x : V) (z : Lam V) :
    C.lamTransport g x ((f (g⁻¹ • x)).val z) =
      (C.cliffordTranslatedSection g f x).val (C.lamTransport g x z) := by
  rw [C.cliffordTranslatedSection_apply]
  change C.lamTransport g x ((f (g⁻¹ • x)).val z) =
    (C.lamTransport g x).conjStarAlgEquiv (f (g⁻¹ • x)).val (C.lamTransport g x z)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]

theorem cliffordRepresentation_equivariant [IsTopologicalGroup Q] (g : Q) (f : CS) (u : L2) :
    C.deRhamHilbertAct g (C.cliffordMultiply f u) =
      C.cliffordMultiply (C.cliffordTranslatedSection g f) (C.deRhamHilbertAct g u) := by
  apply Lp.ext
  have hf := (C.measurePreserving_smul g⁻¹).quasiMeasurePreserving.ae_eq_comp (C.cliffordMultiply_coe f u)
  have ha := C.cliffordAct_lam_coe g (C.cliffordMultiply f u)
  have hb := C.cliffordMultiply_coe (C.cliffordTranslatedSection g f) (C.deRhamHilbertAct g u)
  have hu := C.cliffordAct_lam_coe g u
  filter_upwards [ha,hb,hu,hf] with x ha' hb' hu' hf'
  rw [ha',hb',hu']
  rw [show C.cliffordMultiply f u (g⁻¹ • x) = (f (g⁻¹ • x)).val (u (g⁻¹ • x)) from hf']
  exact C.cliffordTransport_point g f x _

end Bost.Lafforgue.Chart
