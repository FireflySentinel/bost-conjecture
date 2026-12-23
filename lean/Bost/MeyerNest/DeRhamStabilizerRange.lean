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

local instance stabilizerExponentR : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance stabilizerInnerR : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance stabilizerCompleteR : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem twistedDerivativeRange_act (g : Q) (hg : g • (0 : V) = 0)
    (x : L2) (hx : x ∈ (C.twistedExteriorDerivative hs).toFun.range) :
    C.deRhamHilbertAct g x ∈ (C.twistedExteriorDerivative hs).toFun.range := by
  let d := C.twistedExteriorDerivative hs
  obtain ⟨w,rfl⟩ := hx
  have hw : ((w:L2),d w) ∈ d.graph := d.mem_graph_iff.mpr ⟨w,rfl,rfl⟩
  have h := C.deRhamHilbertGroupOperator_d_graph hs g hw
  rw [C.twistedExteriorGroupDefect_eq_zero g hg,_root_.zero_apply,add_zero] at h
  obtain ⟨w',_,hw'⟩ := d.mem_graph_iff.mp h
  exact ⟨w',hw'⟩

theorem twistedDerivativeRange_parity (x : L2) (hx : x ∈ (C.twistedExteriorDerivative hs).toFun.range) :
    C.deRhamHilbertParity x ∈ (C.twistedExteriorDerivative hs).toFun.range := by
  let d := C.twistedExteriorDerivative hs
  obtain ⟨w,rfl⟩ := hx
  have hw : ((w:L2),d w) ∈ d.graph := d.mem_graph_iff.mpr ⟨w,rfl,rfl⟩
  have he (a b : L2) : (a,b) ∈ d.graph ↔ (a,b) ∈ C.twistedEdom s :=
    graphPartial_mem (C.twistedEdom s) (C.twistedEdom_vertical_zero hs)
  have h := (he _ _).mpr (C.deRhamHilbertParity_twistedGraph _ _ ((he _ _).mp hw))
  obtain ⟨w',_,hw'⟩ := d.mem_graph_iff.mp h
  exact ⟨-w',(_root_.map_neg _ w').trans ((congrArg Neg.neg hw').trans (neg_neg _))⟩

end Bost.Lafforgue.Chart
