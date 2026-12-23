module

public import Bost.MeyerNest.DeRhamStabilizerCommute
public import Bost.Almost.DeRhamHilbertCycle
public import Bost.Almost.DeRhamHilbertCutoff
public import Bost.Lafforgue.Poincare.EquivariantGraphCompact
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public noncomputable section

open Set MeasureTheory ContinuousLinearMap LinearPMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance stabilizerExponentV : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance stabilizerInnerV : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance stabilizerCompleteV : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem twistedCohomologyVector_fixed (g : Q) (hg : g • (0 : V) = 0) :
    C.deRhamHilbertAct g (C.twistedCohomologyVector hs) = C.twistedCohomologyVector hs := by
  let f := (C.oneW hs).val
  let a (x : V) : ℂ := Real.exp (-(s*rhoP x))
  let v := C.twistedCohomologyVector hs
  have hv : (v : V → Lam V) =ᵐ[C.vol] fun x => a x • f x := C.twistLpEquiv_coe s (C.oneW hs)
  have hf : C.actRaw g (f : V → Lam V) =ᵐ[C.vol] (f : V → Lam V) := by
    have h := C.pt_coe_actAmb g f
    rw [show C.actAmb g f = f from C.actAmb_oneAmb g] at h
    exact h.symm
  have hρ (x : V) : rhoP (g⁻¹ • x) = rhoP x := by
    have h := C.rhoCenter_eq g x
    rw [hg] at h
    have h' := C.rhoCenter_eq (1:Q) x
    simpa only [one_smul,inv_one] using h.symm.trans (by simpa only [one_smul,inv_one] using h')
  have he (x : V) : C.actRaw g (fun t => a t • f t) x = a x • C.actRaw g (f : V → Lam V) x := by
    rw [C.pt_actRaw_eq, C.pt_actRaw_eq,pt_trL_smul]
    rw [show a (g⁻¹ • x) = a x by simp only [a,hρ]]
  apply Lp.ext
  filter_upwards [(C.deRhamHilbertAct_coe g v).trans (C.pt_actRaw_congr g hv),hf,hv] with x hx hf' hv'
  rw [hx,he,hf',hv']

end Bost.Lafforgue.Chart
