module

public import Bost.Almost.DeRhamHilbert
public import Bost.Almost.GradeAmbientAction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamParityExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance deRhamParityInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamParityComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem deRhamHilbert_countablyGenerated : C.deRhamHilbertModule.CountablyGenerated := by
  let e : Lam V ≃L[ℂ] Fin (Module.finrank ℂ (Lam V)) → ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let : SecondCountableTopology (Lam V) := e.toHomeomorph.secondCountableTopology
  let : Fact (2 ≠ (∞ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology L2 := Lp.SecondCountableTopology
  let M := C.deRhamHilbertModule
  let : SeparableSpace M.V := inferInstanceAs (SeparableSpace L2)
  obtain ⟨u,hu⟩ := exists_dense_seq M.V
  refine ⟨u,hu.mono ?_⟩
  rintro _ ⟨n,rfl⟩
  apply Submodule.subset_span
  refine ⟨n,1,?_⟩
  change (1 : ℂ) • (u n : M.V) = u n
  exact one_smul ℂ (u n)

def zeroWeightedGradingEquiv : C.wLp 0 2 ≃ₗᵢ[ℂ] C.wLp 0 2 where
  __ := ContinuousLinearEquiv.equivOfInverse (C.weightedFormGrading 0 2) (C.weightedFormGrading 0 2)
    C.weightedFormGrading_square C.weightedFormGrading_square |>.toLinearEquiv
  norm_map' := C.weightedFormGradeLin_norm 0 2

def deRhamHilbertParity : L2 ≃ₗᵢ[ℂ] L2 :=
  (C.zeroWeightedEquiv.symm.trans C.zeroWeightedGradingEquiv).trans C.zeroWeightedEquiv

theorem deRhamHilbertParity_square (x : L2) : C.deRhamHilbertParity (C.deRhamHilbertParity x) = x := by
  let e := C.zeroWeightedEquiv
  let d := C.weightedFormGrading 0 2
  change e (d (e.symm (e (d (e.symm x))))) = x
  rw [e.symm_apply_apply]
  have h : d (d (e.symm x)) = e.symm x := C.weightedFormGrading_square _
  rw [h,e.apply_symm_apply]

theorem deRhamHilbertParity_selfAdjoint :
    IsSelfAdjoint C.deRhamHilbertParity.toLinearIsometry.toContinuousLinearMap := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪C.deRhamHilbertParity x,y⟫_ℂ = ⟪x,C.deRhamHilbertParity y⟫_ℂ
  rw [← C.deRhamHilbertParity_square y, C.deRhamHilbertParity.inner_map_map, C.deRhamHilbertParity_square]

theorem deRhamHilbertParity_act (g : Q) (x : L2) :
    C.deRhamHilbertParity (C.deRhamHilbertAct g x) = C.deRhamHilbertAct g (C.deRhamHilbertParity x) := by
  let e := C.zeroWeightedEquiv
  let d := C.weightedFormGrading 0 2
  let a := C.chartAct 0 2 g
  change e (d (e.symm (e (a (e.symm x))))) = e (a (e.symm (e (d (e.symm x)))))
  rw [e.symm_apply_apply,e.symm_apply_apply]
  apply congrArg e
  apply Subtype.ext
  exact (C.lamGradingAmb_act g (e.symm x).val).symm

end Bost.Lafforgue.Chart
