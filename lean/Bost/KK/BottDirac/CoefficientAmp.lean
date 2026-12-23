module
public import Bost.KK.BottDirac.CoefficientRep
@[expose] public noncomputable section
open ContinuousLinearMap
namespace Bost.KK.BottDirac
open Analytic Statement Criterion.Universal BottTensor
variable {𝕜 : Type} [RCLike 𝕜] (B : Type*)
 [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
 [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=B)
local notation "L" => HilbertTensor.hilb M H
local notation "amp" => scalarAmpCLM' H B M
local notation "cAmp" => coeffAmp H B M
set_option backward.isDefEq.respectTransparency false

theorem amp_commutator_formula (D T : H →L[𝕜] H) (a : (M).adjointable) :
    (amp D).val * ((amp T).val * (cAmp a).val) -
      ((amp T).val * (cAmp a).val) * (amp D).val =
      (amp (D*T-T*D)).val * (cAmp a).val := by
  rw [map_sub,map_mul,map_mul]
  change _ = ((amp D).val * (amp T).val - (amp T).val*(amp D).val)*(cAmp a).val
  rw [mul_assoc (amp T).val (cAmp a).val (amp D).val,coeff_scalar_comm_generic (𝕜:=𝕜) B,
    ← mul_assoc (amp T).val (amp D).val (cAmp a).val,sub_mul]
  simp only [mul_assoc]

theorem amp_square_formula (D T : H →L[𝕜] H) (a : (M).adjointable) :
    ((amp D).val * (amp D).val - 1) * ((amp T).val * (cAmp a).val) =
      (amp ((D*D-1)*T)).val * (cAmp a).val := by
  rw [map_mul,map_sub,map_mul,map_one]
  change _ = (((amp D).val*(amp D).val-1)*(amp T).val)*(cAmp a).val
  rw [mul_assoc]

theorem amp_square_neg_formula (D T : H →L[𝕜] H) (a : (M).adjointable) :
    ((amp (-D)).val * (amp (-D)).val - 1) * ((amp T).val * (cAmp a).val) =
      (amp ((D*D-1)*T)).val * (cAmp a).val := by
  rw [amp_square_formula,neg_mul,mul_neg,neg_neg]

theorem amp_commute_formula (D T : H →L[𝕜] H) (a : (M).adjointable)
    (h : Commute D T) :
    (amp D).val * ((amp T).val * (cAmp a).val) =
      ((amp T).val * (cAmp a).val) * (amp D).val := by
  have hh := congrArg Subtype.val (congrArg amp h.eq)
  rw [map_mul,map_mul] at hh
  change (amp D).val * (amp T).val = (amp T).val * (amp D).val at hh
  rw [← mul_assoc,hh,mul_assoc (amp T).val (cAmp a).val (amp D).val,
    coeff_scalar_comm_generic (𝕜:=𝕜) B,mul_assoc]

end Bost.KK.BottDirac
