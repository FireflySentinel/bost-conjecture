module

public import Bost.Almost.NormalizedGraphEndpoint
public import Bost.Almost.NormalizedGraphDifferentialDefect
public import Bost.Almost.ScalarContractionComparison

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (DL DR : NormalizedGraphData (E:=E) (G:=G))
    (len : ContinuousLength G) (hproper : ∀ r : ℝ, IsCompact {g : G | len g≤r})
    (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1)

local notation "P" => normalizedInterpolationPair DL DR len hproper hD
local notation "A" => InterpolationPair.covariance P
local notation "op" => normalizedFiberOperator DL DR len hproper hD

omit [IsTopologicalGroup G] in
theorem NormalizedGraphData.interpolatedOp_zero (D : NormalizedGraphData (E:=E) (G:=G)) (g : G) : D.interpolatedOp 0 g=D.graphAction g := by
  rw [NormalizedGraphData.interpolatedOp,graphActionInterp,graphWeightRatio_zero _ D.graphWeight_nonneg,one_mul]
  abel

omit [IsTopologicalGroup G] in
theorem NormalizedGraphData.interpolatedOp_one (D : NormalizedGraphData (E:=E) (G:=G)) (g : G) : D.interpolatedOp 1 g=D.ambientAction g := by
  rw [NormalizedGraphData.interpolatedOp,graphActionInterp,graphWeightRatio_one,zero_mul,add_zero]

variable (hW : Commute (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)))
    (hDiff : star DL.differential*(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) 0)=
      (hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) 0)*DR.differential)

local notation "d" => op DL.differential DR.differential 0
local notation "K" g => op (DL.differential_graphTranslateDefect g) (DR.differential_graphTranslateDefect g) 0

theorem normalizedDifferentialTranslate_eq (g : G) : ((A).fiberGroup (P).fieldPair 0).translate g d-d=K g := by
  rw [normalizedFiberOperator_translate,normalizedFiberOperator_sub]
  simp only [NormalizedGraphData.interpolatedOp_zero,NormalizedGraphData.differential_graphTranslateDefect]

include hDiff hW in
theorem normalizedDifferentialTranslate_compact (g : G) : op (DL.differential_graphTranslateDefect g) (DR.differential_graphTranslateDefect g) 0 ∈ ((P).fieldPair.fiberPair 0).compactOperators := by
  have h := normalizedWeight_translate_compatible DL DR hD 0 g DL.differential DR.differential hDiff
  simp only [NormalizedGraphData.interpolatedOp_zero] at h
  apply normalizedFiberOperator_compact DL DR len hproper hD _ _ 0 hW
    (DL.differential_graphTranslateDefect_compact g) (DR.differential_graphTranslateDefect_compact g)
  rw [NormalizedGraphData.differential_graphTranslateDefect,NormalizedGraphData.differential_graphTranslateDefect,star_sub,sub_mul,h,hDiff,← mul_sub]

theorem normalizedDifferentialTranslate_continuous : Continuous fun g => K g :=
  ((P).pairOperatorAt 0).continuous.comp ((Conj.continuous_map_eq.comp DL.differential_graphTranslateDefect_continuous).prodMk DR.differential_graphTranslateDefect_continuous)

theorem normalizedFiberOperator_add (L₁ R₁ L₂ R₂ : E→L[ℂ] E) (t : I) :
    op L₁ R₁ t+op L₂ R₂ t=op (L₁+L₂) (R₁+R₂) t := by
  rw [← sub_neg_eq_add,normalizedFiberOperator_neg,normalizedFiberOperator_sub,sub_neg_eq_add,sub_neg_eq_add]

variable (ΓL ΓR : E →L[ℂ] E)
    (hΓ : ∀ t : I, star ΓL*(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)=
      (hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)*ΓR)
    (hΓL : ΓL*ΓL=1) (hΓR : ΓR*ΓR=1)
    (hΓgL : ∀ t g, DL.interpolatedOp t g*ΓL*DL.interpolatedOp t g⁻¹=ΓL)
    (hΓgR : ∀ t g, DR.interpolatedOp t g*ΓR*DR.interpolatedOp t g⁻¹=ΓR)
    (hoddL : DL.F*ΓL= -(ΓL*DL.F)) (hoddR : ΓR*DR.F= -(DR.F*ΓR))
    (hF : ∀ t : I, star DL.F*(hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)=
      (hilbertPairWeight (DL.K+DL.W*(1-DL.K)) (DR.K+DR.W*(1-DR.K)) t)*DR.F)
    (hKL : IsCompactOperator (↑(DL.F*DL.F-1) : E→E)) (hKR : IsCompactOperator (↑(DR.F*DR.F-1) : E→E))

local notation "X" => normalizedGraphFiberCycle DL DR len hproper hD ΓL ΓR hΓ hΓL hΓR hΓgL hΓgR hoddL hoddR hW hF hKL hKR 0

variable (hoddDL : DL.differential*ΓL= -(ΓL*DL.differential)) (hoddDR : ΓR*DR.differential= -(DR.differential*ΓR))

include hDiff hoddDL hoddDR in
theorem normalizedDifferentialInD : (X).InD d where
  module := normalizedFiberOperator_apply_module DL DR len hproper hD _ _ 0 hDiff
  odd := by
    change composeOperator (op ΓL ΓR 0) d = -composeOperator d (op ΓL ΓR 0)
    rw [normalizedFiberOperator_comp,normalizedFiberOperator_comp,normalizedFiberOperator_neg,hoddDL,hoddDR]
  defects := scalarSourceCov_defects _ _ _ _
    (fun g => (normalizedDifferentialTranslate_eq DL DR len hproper hD g).symm ▸ normalizedDifferentialTranslate_compact DL DR len hproper hD hW hDiff g)
    ((normalizedDifferentialTranslate_continuous DL DR len hproper hD).congr fun g => (normalizedDifferentialTranslate_eq DL DR len hproper hD g).symm)

local notation "j" => op DL.contraction DR.contraction 0

theorem normalizedFiberOperator_zero (t : I) : op 0 0 t=0 := by
  have h := normalizedFiberOperator_sub DL DR len hproper hD (1 : E →L[ℂ] E) 1 1 1 t
  simp only [sub_self] at h
  exact h.symm

theorem normalizedGraph_differential_add_contraction :
    (X).op=d+j := by
  change op DL.F DR.F 0 = d+j
  rw [normalizedFiberOperator_add]
  have h (D : NormalizedGraphData (E:=E) (G:=G)) : D.differential+D.contraction=D.F := by
    unfold NormalizedGraphData.differential NormalizedGraphData.contraction
    rw [mul_sub,mul_one,sub_add_cancel]
  rw [h DL,h DR]

theorem normalizedGraph_differential_square
    (hL : DL.differential*DL.differential=0) (hR : DR.differential*DR.differential=0) :
    composeOperator d d=0 := by
  rw [normalizedFiberOperator_comp,hL,hR,normalizedFiberOperator_zero]

theorem normalizedGraph_contraction_square
    (hL : DL.contraction*DL.contraction=0) (hR : DR.contraction*DR.contraction=0) :
    composeOperator j j=0 := by
  rw [normalizedFiberOperator_comp,hL,hR,normalizedFiberOperator_zero]

end Bost.Lafforgue.Dirac
