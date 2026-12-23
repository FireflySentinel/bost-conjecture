module

public import Bost.Almost.DeRhamHilbertCycle
public import Bost.Almost.DiracGraphGroup
public import Bost.Almost.GraphShiftEquiv
public import Bost.Almost.UnitaryCorrectionCompact
public import Bost.Lafforgue.Poincare.EquivariantGraphCompact

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap MeasureTheory Bost.Analytic
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q)

local instance hilbertGraphGroupExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance hilbertGraphGroupInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance hilbertGraphGroupComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

abbrev hilbertLinearRep : Q →* (L2 →L[ℂ] L2) where
  toFun := C.deRhamHilbertGroupOperator
  map_one' := ContinuousLinearMap.ext fun x => C.deRhamHilbertAct_one x
  map_mul' g h := ContinuousLinearMap.ext fun x => C.deRhamHilbertAct_mul g h x

omit [IsTopologicalGroup Q] in
theorem hilbertLinearRep_unitary (g : Q) : star (C.hilbertLinearRep g⁻¹)=C.hilbertLinearRep g := by
  change star (C.deRhamHilbertGroupOperator g⁻¹)=C.deRhamHilbertGroupOperator g
  rw [C.deRhamHilbertGroupOperator_star,inv_inv]

omit [IsTopologicalGroup Q] in
theorem hilbertLinearRep_norm (g : Q) : ‖C.hilbertLinearRep g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖C.deRhamHilbertAct g x‖ ≤ 1*‖x‖
  rw [one_mul,(C.deRhamHilbertAct g).norm_map]

omit [IsTopologicalGroup Q] in
theorem hilbertLinearRep_strong (x : L2) : Continuous fun g => C.hilbertLinearRep g x := C.deRhamHilbertAct_continuous x

variable {s : ℝ} (hs : C.region s 2)

omit [IsTopologicalGroup Q] in
theorem unweightedGraph_group_mem (g : Q) (x y : L2) (h : (x,y) ∈ (C.unweightedExteriorDerivative hs).graph) :
    (C.hilbertLinearRep g x,C.hilbertLinearRep g y) ∈ (C.unweightedExteriorDerivative hs).graph := by
  let e := C.wLpToLp 0 2
  have hxy : (e.symm x,e.symm y) ∈ C.Edom 0 2 := by
    apply (C.rightGraphToUnweighted_mem hs _ _).mp
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact h
  have hmem := C.actOp_mem_Edom (s:=0) (p:=2) (le_refl (0:ℝ)) g _ hxy
  have h' := (C.rightGraphToUnweighted_mem hs _ _).mpr hmem
  exact h'

theorem deRhamHilbertPhase_group_commutator_continuous : Continuous fun g => C.deRhamHilbertPhase hs*C.hilbertLinearRep g-C.hilbertLinearRep g*C.deRhamHilbertPhase hs := by
  have hk (g : Q) : IsCompactOperator (↑(Dirac.unitaryTranslateDefect C.hilbertLinearRep (C.deRhamHilbertPhase hs) g) : L2 → L2) := by
    exact @Dirac.unitaryTranslateDefect_compact_of_commutator L2 Q (inferInstanceAs (NormedAddCommGroup L2)) (hilbertGraphGroupInner C) _ C.hilbertLinearRep (C.deRhamHilbertPhase hs) g (C.deRhamHilbertPhase_group_commutator_compact hs g)
  have hC : Continuous (Dirac.unitaryTranslateDefect C.hilbertLinearRep (C.deRhamHilbertPhase hs)) :=
    continuous_const.sub (C.deRhamHilbertPhase_translate_continuous hs)
  exact Dirac.unitaryCommutator_continuous C.hilbertLinearRep C.hilbertLinearRep_unitary C.hilbertLinearRep_strong C.hilbertLinearRep_norm _ hk hC

end Bost.Lafforgue.Chart
