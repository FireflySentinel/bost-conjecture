module

public import Bost.Almost.NormalizedGraphData
public import Bost.Almost.CompactActionContinuity

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap Bost.Analytic
open scoped unitInterval

namespace Bost.Lafforgue.Dirac.NormalizedGraphData

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : NormalizedGraphData (E:=E) (G:=G))

local notation "P" => (D.K+D.W*(1-D.K))

def interpolatedOp (t : I) (g : G) : E →L[ℂ] E := graphActionInterp P D.ambientAction D.graphAction t g

def interpCorrection (z : I × G) : E →L[ℂ] E :=
  graphWeightRatio P z.1*(D.graphAction z.2-D.ambientAction z.2)

omit [IsTopologicalGroup G] in
theorem interpCorrection_compact (z : I × G) : IsCompactOperator (D.interpCorrection z) :=
  isCompactOperator_mul_left _ (D.graphDifference_compact z.2)

theorem interpCorrection_continuous : Continuous D.interpCorrection :=
  graphWeightRatio_mul_compact_family_continuous P D.graphWeight_nonneg D.graphWeight_injective _
    D.graphDifference_compact D.graphDifference_continuous

omit [IsTopologicalGroup G] in
theorem interpolatedOp_eq (t : I) (g : G) : D.interpolatedOp t g=D.ambientAction g+D.interpCorrection (t,g) := rfl

theorem interpolatedOp_star_strong (x : E) : Continuous fun z : I × G => star (D.interpolatedOp z.1 z.2) x := by
  have hbase : Continuous fun g => star (D.baseAction g) x := by
    refine ((D.base_strong x).comp continuous_inv).congr fun g => ?_
    change D.baseAction g⁻¹ x=star (D.baseAction g) x
    rw [← D.base_unitary g,star_star]
  have hcorr : Continuous fun z : I × G => star (D.ambientAction z.2-D.baseAction z.2) x :=
    (D.ambientContinuous.comp (continuous_snd : Continuous (Prod.snd : I × G → G))).star.clm_apply (continuous_const (y := x))
  have h₁ := (hbase.comp (continuous_snd : Continuous (Prod.snd : I × G → G))).add hcorr
  have h₂ := D.interpCorrection_continuous.star.clm_apply (continuous_const (y := x))
  refine (h₁.add h₂).congr fun z => ?_
  change star (D.baseAction z.2) x + star (D.ambientAction z.2-D.baseAction z.2) x+star (D.interpCorrection z) x = _
  rw [D.interpolatedOp_eq,star_add,_root_.add_apply,star_sub,_root_.sub_apply]
  rw [show (z.1,z.2)=z from Prod.eta _]
  abel

def interpPhaseCommutator (z : I × G) : E →L[ℂ] E := D.F*D.interpolatedOp z.1 z.2-D.interpolatedOp z.1 z.2*D.F

omit [IsTopologicalGroup G] in
theorem interpPhaseCommutator_eq (z : I × G) : D.interpPhaseCommutator z =
    (D.F*D.ambientAction z.2-D.ambientAction z.2*D.F)+D.F*D.interpCorrection z-D.interpCorrection z*D.F := by
  rw [interpPhaseCommutator,D.interpolatedOp_eq]
  noncomm_ring

omit [IsTopologicalGroup G] in
theorem interpPhaseCommutator_compact (z : I × G) : IsCompactOperator (D.interpPhaseCommutator z) := by
  rw [D.interpPhaseCommutator_eq]
  exact ((D.ambientPhaseDefect_compact z.2).add (isCompactOperator_mul_left D.F (D.interpCorrection_compact z))).sub
    (isCompactOperator_mul_right (D.interpCorrection_compact z) D.F)

theorem interpPhaseCommutator_continuous : Continuous D.interpPhaseCommutator :=
  (((D.ambientPhaseDefect_continuous.comp continuous_snd).add (continuous_const.mul D.interpCorrection_continuous)).sub
    (D.interpCorrection_continuous.mul continuous_const)).congr fun z => (D.interpPhaseCommutator_eq z).symm

def interpPhaseTranslateDefect (z : I × G) : E →L[ℂ] E := D.interpolatedOp z.1 z.2*D.F*D.interpolatedOp z.1 z.2⁻¹-D.F

omit [IsTopologicalGroup G] in
theorem interpPhaseTranslateDefect_eq (z : I × G) : D.interpPhaseTranslateDefect z =
    -D.interpPhaseCommutator z*D.interpolatedOp z.1 z.2⁻¹ := by
  let U := graphActionInterpMonoidHom P D.graphWeight_nonneg D.ambientAction D.graphAction D.weight_covariance D.graphWeight_injective z.1
  have h : D.interpolatedOp z.1 z.2*D.interpolatedOp z.1 z.2⁻¹=1 := by
    change U z.2*U z.2⁻¹=1
    rw [← map_mul,mul_inv_cancel,map_one]
  unfold interpPhaseTranslateDefect interpPhaseCommutator
  rw [neg_sub,sub_mul,mul_assoc D.F _ _,h,mul_one]

omit [IsTopologicalGroup G] in
theorem interpPhaseTranslateDefect_compact (z : I × G) : IsCompactOperator (D.interpPhaseTranslateDefect z) := by
  rw [D.interpPhaseTranslateDefect_eq]
  exact isCompactOperator_mul_right (D.interpPhaseCommutator_compact z).neg _

theorem interpPhaseTranslateDefect_continuous : Continuous D.interpPhaseTranslateDefect := by
  have hc : Continuous fun z : I × G => -D.interpPhaseCommutator z*D.interpolatedOp z.1 z.2⁻¹ :=
    compactFamily_mul_strongStar_continuous (fun z => -D.interpPhaseCommutator z) (fun z => D.interpolatedOp z.1 z.2⁻¹)
      D.interpPhaseCommutator_continuous.neg (fun z => (D.interpPhaseCommutator_compact z).neg) (3*D.C)
      (fun z => (graphActionInterp_norm P D.graphWeight_nonneg D.ambientAction D.graphAction z.1 z.2⁻¹).trans
        (by linarith [D.ambientBound z.2⁻¹,D.graphBound z.2⁻¹]))
      (fun x => (D.interpolatedOp_star_strong x).comp (continuous_fst.prodMk (continuous_inv.comp continuous_snd)))
  exact hc.congr fun z => (D.interpPhaseTranslateDefect_eq z).symm

end Bost.Lafforgue.Dirac.NormalizedGraphData
