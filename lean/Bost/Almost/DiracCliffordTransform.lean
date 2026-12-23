module

public import Bost.Almost.DiracCompactIntertwine
public import Bost.Almost.DiracPhaseGrading
public import Bost.Almost.CliffordRepresentation
public import Bost.Almost.UntwistedDirac

@[expose] public noncomputable section

open Set MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped InnerProductSpace ENNReal ZeroAtInfty

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem mul_grade_compact {F A G : E →L[ℂ] E}
    (hG : G*G=1) (hF : F*G=-(G*F))
    (h : IsCompactOperator (F*(A*G)-(A*G)*F)) : IsCompactOperator (F*A+A*F) := by
  have hGF : G*F=-(F*G) := by simpa only [neg_neg] using (congrArg Neg.neg hF).symm
  have he : (F*(A*G)-(A*G)*F)*G = F*A+A*F := by
    calc
      _ = F*A*(G*G)-A*(G*F)*G := by noncomm_ring
      _ = F*A+A*(F*G)*G := by rw [hG,mul_one,hGF,mul_neg,neg_mul,sub_neg_eq_add]
      _ = F*A+(A*F)*(G*G) := by noncomm_ring
      _ = _ := by rw [hG,mul_one]
  rw [← he]
  exact h.comp_clm G

variable {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T) (G A Z : E →L[ℂ] E)

include hT in
theorem btr_gradedAnticommutator_compact (hG : G*G=1)
    (hGd : ∀ x ∈ T.domain, G x ∈ T.domain ∧ tot T (G x) = -G (tot T x))
    (hAd : ∀ x ∈ T.domain, A x ∈ T.domain ∧ tot T (A x) + A (tot T x) = Z x)
    (hK : IsCompactOperator (Z * res hT)) : IsCompactOperator (btr hT * A + A * btr hT) := by
  have hF : btr hT * G = -(G*btr hT) := btr_anticommute hT G hGd
  have hC : Commute (res hT) G := res_commute_of_anticommute hT G hGd
  have hY (x : E) (hx : x ∈ T.domain) : (A*G) x ∈ T.domain := (hAd _ (hGd x hx).1).1
  have hZ (x : E) (hx : x ∈ T.domain) :
      tot T ((A*G) x) - (A*G) (tot T x) = (Z*G) x := by
    have h := (hAd _ (hGd x hx).1).2
    change tot T (A (G x)) + A (tot T (G x)) = Z (G x) at h
    rw [(hGd x hx).2,A.map_neg,← sub_eq_add_neg] at h
    exact h
  have hL : IsCompactOperator ((Z*G)*res hT) := by
    rw [mul_assoc,← hC.eq,← mul_assoc]
    exact hK.comp_clm G
  exact mul_grade_compact hG hF (btr_intertwine_compact hT hT hY hZ hL)

end Bost.Lafforgue.Dirac
