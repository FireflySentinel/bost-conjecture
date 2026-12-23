module

public import Bost.Almost.DiracHodgePairWeight
public import Bost.Almost.DiracPhaseGrading

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

local notation "W" => phaseGraphWeight hT
local notation "P" => kernelProjection hT
local notation "F" => phase hT
local notation "R" => res hT
local notation "A" => sres hT
local notation "N" => phaseNormalizer hT

theorem phaseGraphWeight_commute_phase : Commute W F := by
  have hRP : Commute R P := (res_mul_kernelProjection hT).trans (kernelProjection_mul_res hT).symm
  have hbP : Commute (btr hT) P := (btr_mul_kernelProjection hT).trans (kernelProjection_mul_btr hT).symm
  have hbR := commute_btr_res hT
  have hAP : Commute A P := hRP.cfcₙ_nnreal NNReal.sqrt
  have hAR : Commute A R := (Commute.refl R).cfcₙ_nnreal NNReal.sqrt
  have hAN : Commute A N := ((hAR.sub_right hAP).symm.cfc_real _).symm
  have hNb : Commute N (btr hT) := (hbR.sub_right hbP).symm.cfc_real _
  have hAb : Commute A (btr hT) := hbR.symm.cfcₙ_nnreal NNReal.sqrt
  exact (hAb.mul_right hAN).mul_left (hNb.mul_right (Commute.refl N))

theorem kernelProjection_commute_phase : Commute P F := by
  have hPR : Commute P R := (kernelProjection_mul_res hT).trans (res_mul_kernelProjection hT).symm
  have hPb : Commute P (btr hT) := (kernelProjection_mul_btr hT).trans (btr_mul_kernelProjection hT).symm
  exact hPb.mul_right (((hPR.sub_right (Commute.refl P)).symm.cfc_real _).symm)

theorem hodgePairWeight_commute_phase : Commute (P+W*(1-P)) F :=
  (kernelProjection_commute_phase hT).add_left ((phaseGraphWeight_commute_phase hT).mul_left
    ((Commute.one_left F).sub_left (kernelProjection_commute_phase hT)))

end Bost.Lafforgue.Dirac
