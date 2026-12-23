module
public import Bost.KK.BottOscillatorActual
public import Bost.KK.BottOscillatorLadder
public import Bost.KK.BottDirac.SpinMatrix
@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace
open ContinuousLinearMap Set
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]

theorem eigenSign_Pop {s : Occupation} {v : SpinSpace 𝕜} (h : eigenSign 𝕜 s v) : eigenSign 𝕜 s (Pop 𝕜 v) := by
  intro i
  have he := congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T v) (Pop_Jop 𝕜 i).symm.eq
  change Jop 𝕜 i (Pop 𝕜 v) = Pop 𝕜 (Jop 𝕜 i v) at he
  rw [he,h i]
  split_ifs <;> simp

theorem actualGrading_core (α : Level) (s : Occupation) :
    actualGrading 𝕜 (actualTensor 𝕜 α (spinVector 𝕜 s)) = actualTensor 𝕜 α (Pop 𝕜 (spinVector 𝕜 s)) := by
  apply (actualEquiv 𝕜).injective
  rw [actualGrading,actualEquiv_transport,actualEquiv_basis,actualEquiv_tensor 𝕜 (eigenSign_Pop 𝕜 (eigenSign_spinVector 𝕜 s))]
  apply lp.ext
  funext n
  rw [grading_apply]
  by_cases hn : n=excitation α s
  · subst n
    rw [oscVector,lp.single_apply_self,lp.single_apply_self]
    rfl
  · rw [oscVector,lp.single_apply_ne _ _ _ hn,lp.single_apply_ne _ _ _ hn,map_zero]

def physicalGrading : ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜 :=
  BottDirac.opMatrix (fun j k => P 𝕜 j k • (1:EuclideanL2 𝕜 →L[𝕜] EuclideanL2 𝕜))

theorem physicalGrading_tensor (α : Level) (v : SpinSpace 𝕜) :
    physicalGrading 𝕜 (actualTensor 𝕜 α v)=actualTensor 𝕜 α (Pop 𝕜 v) := by
  apply PiLp.ext
  intro j
  rw [physicalGrading,BottDirac.opMatrix_apply]
  simp only [smul_apply]
  change (∑ k : SpinPair, P 𝕜 j k • (v k • hermiteLp 𝕜 α)) = Pop 𝕜 v j • hermiteLp 𝕜 α
  have h : Pop 𝕜 v j = ∑ k : SpinPair,P 𝕜 j k * v k := by
    change (Matrix.toEuclideanCLM (n:=SpinPair) (𝕜:=𝕜) (P 𝕜) v).ofLp j = _
    rw [Matrix.ofLp_toEuclideanCLM]
    rfl
  rw [h,Finset.sum_smul]
  simp_rw [smul_smul]

theorem actualGrading_eq_physical : actualGrading 𝕜 = physicalGrading 𝕜 := by
  apply ContinuousLinearMap.ext_on (s:=Set.range (actualBasis 𝕜))
  · rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,(actualBasis 𝕜).dense_span,Submodule.top_coe]
  · rintro _ ⟨⟨α,s⟩,rfl⟩
    rw [actualBasis_apply,actualGrading_core,physicalGrading_tensor]

end Bost.KK.BottOscillator
