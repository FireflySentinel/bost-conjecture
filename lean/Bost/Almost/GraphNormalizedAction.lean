module

public import Bost.Almost.DiracHodgeGraph
public import Bost.Lafforgue.Dirac.CompactOrder

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem normalizedGraph_cross_formula (K F W U V : E →L[ℂ] E)
    (hK : K*K=K) (hW : Commute W K) (hF : F*F*(1-K)=1-K)
    (hU : (K+W*(1-K))*V=U*(K+W*(1-K))) :
    (1-K)*U*K = W*F*(F*(1-K)*V-U*(F*(1-K)))*K := by
  let A := 1-K
  have hAK : A*K=0 := by rw [sub_mul,one_mul,hK,sub_self]
  have hKA : K*A=0 := by rw [mul_sub,mul_one,hK,sub_self]
  have hAA : A*A=A := by rw [mul_sub,mul_one,hAK,sub_zero]
  have hAW : Commute A W := (Commute.one_left W).sub_left hW.symm
  change (K+W*A)*V=U*(K+W*A) at hU
  change F*F*A=A at hF
  have hfK : (K+W*A)*K=K := by rw [add_mul,hK,mul_assoc,hAK,mul_zero,add_zero]
  have hAf : A*(K+W*A)=W*A := by rw [mul_add,hAK,zero_add,← mul_assoc,hAW.eq,mul_assoc,hAA]
  change A*U*K = W*F*(F*A*V-U*(F*A))*K
  calc
    _ = A*U*((K+W*A)*K) := by rw [hfK]
    _ = A*(U*(K+W*A))*K := by noncomm_ring
    _ = A*((K+W*A)*V)*K := by rw [hU]
    _ = W*A*V*K := by rw [← mul_assoc A,hAf]
    _ = _ := by
      have hzero : W*F*(U*(F*A))*K=0 := by
        rw [mul_assoc _ _ K,mul_assoc U (F*A) K,mul_assoc F A K,hAK,mul_zero,mul_zero,mul_zero]
      have hmain : W*F*(F*A*V)*K=W*A*V*K := by
        calc
          _ = W*(F*F*A)*V*K := by noncomm_ring
          _ = _ := by rw [hF]
      calc
        _ = W*F*(F*A*V)*K-W*F*(U*(F*A))*K := by rw [hmain,hzero,sub_zero]
        _ = _ := by noncomm_ring

omit [CompleteSpace E] in
theorem normalizedGraph_difference_formula (K F W U V : E →L[ℂ] E)
    (hK : K*K=K) (hW : Commute W K) (hF : F*F*(1-K)=1-K)
    (hU : (K+W*(1-K))*V=U*(K+W*(1-K))) :
    V-U = K*U*(1-K)*(W-1) + F*(F*(1-K)*V-U*(F*(1-K))) + (F*U-U*F)*F*(1-K) +
      K*U*(1-K)-(1-K)*U*K := by
  let A := 1-K
  change F*F*A=A at hF
  change (K+W*A)*V=U*(K+W*A) at hU
  change V-U = K*U*A*(W-1) + F*(F*A*V-U*(F*A)) + (F*U-U*F)*F*A + K*U*A-A*U*K
  have hKA : K*A=0 := by rw [mul_sub,mul_one,hK,sub_self]
  have hWK : K*(W*A)=0 := by rw [← mul_assoc,← hW.eq,mul_assoc,hKA,mul_zero]
  have hWA : Commute W A := (Commute.one_right W).sub_right hW
  have hKf : K*(K+W*A)=K := by rw [mul_add,hK,hWK,add_zero]
  have hKV : K*V = K*U*(K+W*A) := by
    calc
      _ = (K*(K+W*A))*V := by rw [hKf]
      _ = K*((K+W*A)*V) := by rw [mul_assoc]
      _ = K*(U*(K+W*A)) := by rw [hU]
      _ = _ := by rw [mul_assoc]
  have hIA : K+A=1 := by change K+(1-K)=1; abel
  have hKU : K*U*K+K*U*A=K*U := by rw [← mul_add,hIA,mul_one]
  have hKdiff : K*(V-U)=K*U*A*(W-1) := by
    rw [mul_sub,hKV,mul_add,hWA.eq]
    calc
      _ = (K*U*K+K*U*(A*W))-(K*U*K+K*U*A) := by rw [hKU]
      _ = _ := by noncomm_ring
  have hA : A*V=F*(F*A*V) := by rw [← mul_assoc,← mul_assoc,hF]
  have hCross : U*A-A*U=K*U*A-A*U*K := by
    calc
      _ = (K+A)*U*A-A*U*(K+A) := by rw [hIA,one_mul,mul_one]
      _ = _ := by noncomm_ring
  have hADiff : A*(V-U)=F*(F*A*V-U*(F*A))+(F*U-U*F)*F*A+K*U*A-A*U*K := by
    rw [mul_sub,hA]
    have hcancel : U*F*F*A=U*A := by rw [mul_assoc U F F,mul_assoc U (F*F) A,hF]
    calc
      _ = F*(F*A*V-U*(F*A))+(F*U-U*F)*F*A+(U*F*F*A-A*U) := by noncomm_ring
      _ = F*(F*A*V-U*(F*A))+(F*U-U*F)*F*A+(U*A-A*U) := by rw [hcancel]
      _ = _ := by rw [hCross]; abel
  calc
    _ = (K+A)*(V-U) := by rw [hIA,one_mul]
    _ = _ := by rw [add_mul,hKdiff,hADiff]; abel

end Bost.Lafforgue.Dirac
