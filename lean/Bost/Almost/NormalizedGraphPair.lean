module

public import Bost.Almost.NormalizedGraphData
public import Bost.Almost.HilbertPairingWeight
public import Bost.Almost.InterpolationConj
public import Bost.Almost.InterpolationPair

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic
open scoped InnerProductSpace unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (DL DR : NormalizedGraphData (E:=E) (G:=G))

local notation "PL" => (DL.K+DL.W*(1-DL.K))
local notation "PR" => (DR.K+DR.W*(1-DR.K))
local notation "c" => (hilbertPairWeightBound PL PR)⁻¹
local notation "QL" t => graphWeightInterp PL t
local notation "QR" t => graphWeightInterp PR t
local notation "Q" t => hilbertPairWeight PL PR t

def normalizedPairing (t : I) : Conj E →L[ℂ] E →L[ℂ] ℂ := weightedHilbertPairing (Q t)

omit [IsTopologicalGroup G] in
theorem normalizedPairing_formula (t : I) (x : Conj E) (y : E) :
    normalizedPairing DL DR t x y = c • ⟪(QL t) (Conj.ofConj x),(QR t) y⟫_ℂ := by
  rw [normalizedPairing,weightedHilbertPairing_apply]
  change ⟪Conj.ofConj x,c • ((QL t) ((QR t) y))⟫_ℂ = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_real_right,sa_inner' (graphWeightInterp_selfAdjoint DL.graphWeight_nonneg t)]

omit [IsTopologicalGroup G] in
theorem normalizedPairing_bound (t : I) (x : Conj E) (y : E) : ‖normalizedPairing DL DR t x y‖ ≤ ‖x‖*‖y‖ :=
  (weightedHilbertPair (Q t) (hilbertPairWeight_norm PL PR t)).pairing_bound x y

omit [IsTopologicalGroup G] in
theorem normalizedPairing_continuous : Continuous (normalizedPairing DL DR) :=
  weightedHilbertPairing_continuous.comp (hilbertPairWeight_continuous PL PR)

omit [IsTopologicalGroup G] in
theorem normalizedPairing_core (t : I) (x : Conj E) (y : E) :
    normalizedPairing DL DR t (Conj.map (graphCoreEmbed PL t) x) (graphCoreEmbed PR t y) = c • ⟪PL (Conj.ofConj x),PR y⟫_ℂ := by
  rw [normalizedPairing_formula,Conj.ofConj_map,← mul_apply_eq_comp,← mul_apply_eq_comp,
    graphCoreEmbed_weight PL DL.graphWeight_nonneg,graphCoreEmbed_weight PR DR.graphWeight_nonneg]

omit [IsTopologicalGroup G] in
theorem normalizedPairing_action (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1) (t : I) (g : G) (x : Conj E) (y : E) :
    normalizedPairing DL DR t (Conj.toConj (DL.interpolationAction t g (Conj.ofConj x))) (DR.interpolationAction t g y) = normalizedPairing DL DR t x y := by
  rw [normalizedPairing_formula,normalizedPairing_formula,Conj.ofConj_toConj]
  have hL : (QL t) (DL.interpolationAction t g (Conj.ofConj x)) = DL.ambientAction g ((QL t) (Conj.ofConj x)) :=
    congrArg (fun T : E →L[ℂ] E => T (Conj.ofConj x)) (graphActionInterp_weight PL DL.graphWeight_nonneg DL.ambientAction DL.graphAction DL.weight_covariance t g)
  have hR : (QR t) (DR.interpolationAction t g y) = DR.ambientAction g ((QR t) y) :=
    congrArg (fun T : E →L[ℂ] E => T y) (graphActionInterp_weight PR DR.graphWeight_nonneg DR.ambientAction DR.graphAction DR.weight_covariance t g)
  rw [hL,hR,← (DL.ambientAction g).adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,← mul_apply_eq_comp,hD,_root_.one_apply_eq_self]

variable (len : ContinuousLength G) (hproper : ∀ R : ℝ, IsCompact {g : G | len g ≤ R})
  (hD : ∀ g, star (DL.ambientAction g)*DR.ambientAction g=1)

def normalizedInterpolationPair : InterpolationPair (DL.toInterpolationSide len hproper).conjugate (DR.toInterpolationSide len hproper) where
  pair := normalizedPairing DL DR
  pair_bound := normalizedPairing_bound DL DR
  corePair x y := c • ⟪PL (Conj.ofConj x),PR y⟫_ℂ
  core_pair := normalizedPairing_core DL DR
  pair_action := normalizedPairing_action DL DR hD

end Bost.Lafforgue.Dirac
