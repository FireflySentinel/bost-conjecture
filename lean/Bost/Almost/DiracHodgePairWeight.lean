module

public import Bost.Almost.DiracHodgeDual
public import Bost.Almost.GraphInterpolationAction

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
  (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
  (hT : IsSelfAdjoint (d+d†))

local notation "K" => differentialKernelProjection hc
local notation "K'" => differentialKernelProjection (adjointDifferentialClosed hd)
local notation "P" => kernelProjection hT
local notation "W" => phaseGraphWeight hT
local notation "R" => (K+W*(1-K))
local notation "L" => (K'+W*(1-K'))

def hodgePairWeight : E →L[ℂ] E := P+W*(1-P)

include hc hd hsq in
theorem hodgeGraphWeights_sum : L+R=1+hodgePairWeight hT := by
  have hprod := differentialKernelProjections_mul hc hd hsq hT
  have h := differentialKernelComplements_orthogonal hc hd hsq
  rw [sub_mul,one_mul,mul_sub,mul_one,hprod] at h
  have hK : K+K'=1+P := by
    calc K+K'=1+P-(1-K'-(K-P)) := by abel
         _ = _ := by rw [h,sub_zero]
  have he : (1-K)+(1-K')=1-P := by
    calc _ = 1+1-(K+K') := by abel
         _ = _ := by rw [hK]; abel
  unfold hodgePairWeight
  calc
    _ = (K+K')+W*((1-K)+(1-K')) := by rw [mul_add]; abel
    _ = _ := by rw [hK,he]; abel

include hc hd hsq in
theorem hodgeInterpWeights_product (t : I) : graphWeightInterp L t*graphWeightInterp R t=graphWeightInterp (hodgePairWeight hT) t := by
  let a := 1-t.val
  let b := t.val
  have hab : a+b=1 := by dsimp [a,b]; ring
  have h := hodgeGraphWeights_product hc hd hsq hT
  change L*R=hodgePairWeight hT at h
  change (a • L+b • (1:E →L[ℂ] E))*(a • R+b • 1)=a • hodgePairWeight hT+b • 1
  rw [mul_add,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,one_mul,mul_smul_comm,mul_one,
    mul_smul_comm,mul_one,h,smul_smul,smul_smul,smul_smul,smul_smul]
  calc
    _ = (a*a) • hodgePairWeight hT+(a*b) • (L+R)+(b*b) • (1:E →L[ℂ] E) := by
      rw [show b*a=a*b by ring]
      simp only [smul_add]
      abel
    _ = (a*a+a*b) • hodgePairWeight hT+(a*b+b*b) • (1:E →L[ℂ] E) := by
      rw [hodgeGraphWeights_sum hc hd hsq hT,smul_add,add_smul,add_smul]; abel
    _ = _ := by rw [← mul_add,← add_mul,hab,mul_one,one_mul]

theorem graphWeightInterp_nonneg {Q : E →L[ℂ] E} (hQ : 0 ≤ Q) (t : I) : 0 ≤ graphWeightInterp Q t := by
  rw [graphWeightInterp_cfc Q hQ t]
  exact cfc_nonneg (fun r hr => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (spectrum_nonneg_of_nonneg hQ hr)) t.property.1)

theorem graphWeightInterp_selfAdjoint {Q : E →L[ℂ] E} (hQ : 0 ≤ Q) (t : I) : IsSelfAdjoint (graphWeightInterp Q t) :=
  IsSelfAdjoint.of_nonneg (graphWeightInterp_nonneg hQ t)

theorem graphWeightInterp_continuous (Q : E →L[ℂ] E) : Continuous (graphWeightInterp Q) :=
  ((continuous_const.sub continuous_subtype_val).smul continuous_const).add (continuous_subtype_val.smul continuous_const)

end Bost.Lafforgue.Dirac
