module

public import Bost.Almost.NormalizedGraphPair
public import Bost.Almost.NormalizedGraphPhase

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic
open scoped unitInterval InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (DL DR : NormalizedGraphData (E:=E) (G:=G))

local notation "PL" => (DL.K+DL.W*(1-DL.K))
local notation "PR" => (DR.K+DR.W*(1-DR.K))
local notation "Q" t => hilbertPairWeight PL PR t

omit [IsTopologicalGroup G] in
theorem normalizedInterpolatedOp_mul_inv (D : NormalizedGraphData (E:=E) (G:=G)) (t : I) (g : G) :
    D.interpolatedOp t g*D.interpolatedOp t g⁻¹=1 := by
  let U := graphActionInterpMonoidHom (D.K+D.W*(1-D.K)) D.graphWeight_nonneg D.ambientAction D.graphAction D.weight_covariance D.graphWeight_injective t
  change U g*U g⁻¹=1
  rw [← map_mul,mul_inv_cancel,map_one]

omit [IsTopologicalGroup G] in
theorem normalizedWeight_covariance (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1) (t : I) (g : G) :
    star (DL.interpolatedOp t g)*(Q t)*DR.interpolatedOp t g=(Q t) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have h := normalizedPairing_action DL DR hD t g (Conj.toConj x) y
  simp only [normalizedPairing,weightedHilbertPairing_apply,Conj.ofConj_toConj] at h
  change ⟪DL.interpolatedOp t g x,(Q t) (DR.interpolatedOp t g y)⟫_ℂ=⟪x,(Q t) y⟫_ℂ at h
  rw [← (DL.interpolatedOp t g).adjoint_inner_right,← star_eq_adjoint,← mul_apply_eq_comp,← mul_apply_eq_comp] at h
  exact h

omit [IsTopologicalGroup G] in
theorem normalizedWeight_transport (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1) (t : I) (g : G) :
    star (DL.interpolatedOp t g)*(Q t)=(Q t)*DR.interpolatedOp t g⁻¹ := by
  have h := normalizedWeight_covariance DL DR hD t g
  have he := congrArg (·*DR.interpolatedOp t g⁻¹) h
  rwa [mul_assoc,normalizedInterpolatedOp_mul_inv,mul_one] at he

omit [IsTopologicalGroup G] in
theorem normalizedWeight_translate_compatible (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1)
    (t : I) (g : G) (S T : E →L[ℂ] E) (h : star S*(Q t)=(Q t)*T) :
    star (DL.interpolatedOp t g*S*DL.interpolatedOp t g⁻¹)*(Q t)=(Q t)*(DR.interpolatedOp t g*T*DR.interpolatedOp t g⁻¹) := by
  rw [star_mul,star_mul]
  calc
    _ = star (DL.interpolatedOp t g⁻¹)*star S*(star (DL.interpolatedOp t g)*(Q t)) := by noncomm_ring
    _ = star (DL.interpolatedOp t g⁻¹)*(star S*(Q t))*DR.interpolatedOp t g⁻¹ := by rw [normalizedWeight_transport DL DR hD]; noncomm_ring
    _ = (star (DL.interpolatedOp t g⁻¹)*(Q t))*T*DR.interpolatedOp t g⁻¹ := by rw [h]; noncomm_ring
    _ = _ := by rw [normalizedWeight_transport DL DR hD,inv_inv]; noncomm_ring

end Bost.Lafforgue.Dirac
