module

public import Bost.Almost.HodgeGraphKernelGrading
public import Bost.Almost.HilbertPairingWeight

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
    (hT : IsSelfAdjoint (d+d†))

local notation "K" => differentialKernelProjection hc
local notation "K'" => differentialKernelProjection (adjointDifferentialClosed hd)
local notation "W" => phaseGraphWeight hT
local notation "PL" => (K'+W*(1-K'))
local notation "PR" => (K+W*(1-K))
local notation "Q" t => hilbertPairWeight PL PR t

include hc hd hsq in
theorem hodgeGraphWeights_commute : Commute PL PR := by
  let hT' : IsSelfAdjoint (d†+(d†)†) := (dualDirac_eq hc hd).symm ▸ hT
  have hpL : 0 ≤ PL := by
    have he := hodgeGraphWeight_nonneg (adjointDifferentialClosed hd) (adjoint_dense hc hd) (adjoint_sq hd hsq) hT'
    simpa only [hodgeGraphWeight,dualDirac_eq hc hd] using he
  have hpR : 0 ≤ PR := hodgeGraphWeight_nonneg hc hd hsq hT
  have h := hodgeGraphWeights_product hc hd hsq hT
  have hW : Commute W (kernelProjection hT) := by
    have hR : Commute (res hT) (kernelProjection hT) := (res_mul_kernelProjection hT).trans (kernelProjection_mul_res hT).symm
    exact (hR.cfcₙ_nnreal NNReal.sqrt).mul_left ((hR.sub_left (Commute.refl _)).cfc_real _)
  have hSA : IsSelfAdjoint (kernelProjection hT+W*(1-kernelProjection hT)) :=
    (kernelProjection_isSelfAdjoint hT).add (((IsSelfAdjoint.of_nonneg (phaseGraphWeight_nonneg hT)).commute_iff
      ((IsSelfAdjoint.one _).sub (kernelProjection_isSelfAdjoint hT))).mp ((Commute.one_right _).sub_right hW))
  have h' := congrArg star h
  rw [star_mul,(IsSelfAdjoint.of_nonneg hpL).star_eq,(IsSelfAdjoint.of_nonneg hpR).star_eq,hSA.star_eq] at h'
  exact h.trans h'.symm

include hc hd hsq in
theorem hodgePairWeight_norm_commute (T : E →L[ℂ] E) (hC : Commute (hodgePairWeight hT) T) (t : I) :
    Commute (Q t) T := by
  unfold hilbertPairWeight
  rw [hodgeInterpWeights_product hc hd hsq hT]
  unfold graphWeightInterp
  exact ((hC.smul_left _).add_left ((Commute.one_left T).smul_left _)).smul_left _

end Bost.Lafforgue.Dirac
