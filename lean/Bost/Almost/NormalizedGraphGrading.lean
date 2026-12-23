module

public import Bost.Almost.NormalizedGraphPhase
public import Bost.Almost.NormalizedGraphPairCovariance

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] (D : NormalizedGraphData (E:=E) (G:=G))
    (Γ : E →L[ℂ] E)

local notation "P" => (D.K+D.W*(1-D.K))

theorem normalizedInterpOp_commute_grading (hP : Commute P Γ) (hU : ∀ g, Commute (D.ambientAction g) Γ) (t : I) (g : G) :
    Commute (D.interpolatedOp t g) Γ := by
  let W := graphWeightInterp P t
  have hW : Commute W Γ := by
    rw [show W=(1-t.val) • P+t.val • 1 from rfl]
    exact ((hP.smul_left _).add_left ((Commute.one_left Γ).smul_left _))
  have hA : W*D.interpolatedOp t g=D.ambientAction g*W :=
    graphActionInterp_weight P D.graphWeight_nonneg D.ambientAction D.graphAction D.weight_covariance t g
  apply ContinuousLinearMap.ext
  intro x
  apply graphWeightInterp_injective P D.graphWeight_nonneg D.graphWeight_injective t
  have he : W*(D.interpolatedOp t g*Γ)=W*(Γ*D.interpolatedOp t g) := by
    calc
      _ = (W*D.interpolatedOp t g)*Γ := by rw [mul_assoc]
      _ = (D.ambientAction g*W)*Γ := by rw [hA]
      _ = D.ambientAction g*(W*Γ) := by rw [mul_assoc]
      _ = D.ambientAction g*(Γ*W) := by rw [hW.eq]
      _ = (Γ*D.ambientAction g)*W := by rw [← mul_assoc,(hU g).eq]
      _ = Γ*(W*D.interpolatedOp t g) := by rw [mul_assoc,hA]
      _ = W*(Γ*D.interpolatedOp t g) := by rw [← mul_assoc,← hW.eq,mul_assoc]
  exact congrArg (fun T : E→L[ℂ] E => T x) he

theorem normalizedInterpOp_grading_translate (hP : Commute P Γ) (hU : ∀ g, Commute (D.ambientAction g) Γ) (t : I) (g : G) :
    D.interpolatedOp t g*Γ*D.interpolatedOp t g⁻¹=Γ := by
  rw [(normalizedInterpOp_commute_grading D Γ hP hU t g).eq,mul_assoc,normalizedInterpolatedOp_mul_inv,mul_one]

end Bost.Lafforgue.Dirac
