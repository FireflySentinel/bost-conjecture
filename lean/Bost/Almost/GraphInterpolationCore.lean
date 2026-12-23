module

public import Bost.Almost.GraphInterpolationAction

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (hP : 0 ≤ P)

def graphCoreEmbed (t : I) : E →L[ℂ] E := P+graphWeightRatio P t*(1-P)

include hP in
theorem graphCoreEmbed_weight (t : I) : graphWeightInterp P t*graphCoreEmbed P t=P := by
  let W := graphWeightInterp P t
  let B := graphWeightRatio P t
  have he : W*B=(1-t.val) • P := (graphWeightRatio_commute_interp P hP t).eq.symm.trans (graphWeightRatio_mul_interp P hP t)
  change W*(P+B*(1-P))=P
  rw [mul_add,← mul_assoc W B _,he]
  change ((1-t.val) • P+t.val • 1)*P+((1-t.val) • P)*(1-P)=P
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,smul_mul_assoc,mul_sub,mul_one,smul_sub]
  have h : (1-t.val) • P+t.val • P=P := by rw [← add_smul,sub_add_cancel,one_smul]
  calc _ = (1-t.val) • P+t.val • P := by abel
       _ = _ := h

include hP in
theorem graphCoreEmbed_norm (t : I) : ‖graphCoreEmbed P t‖ ≤ ‖P‖+‖1-P‖ :=
  (norm_add_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (graphWeightRatio_norm P hP t))))

include hP in
theorem graphCoreEmbed_dense (hI : Function.Injective P) (t : I) : DenseRange (graphCoreEmbed P t) := by
  have hSA : IsSelfAdjoint (graphCoreEmbed P t) := by
    have hB : IsSelfAdjoint (graphWeightRatio P t) := cfc_predicate _ _
    have hBP : Commute (graphWeightRatio P t) P := (Commute.refl P).cfc_real _
    have hB' : Commute (graphWeightRatio P t) (1-P) := (Commute.one_right _).sub_right hBP
    exact (IsSelfAdjoint.of_nonneg hP).add (((hB.commute_iff ((IsSelfAdjoint.one _).sub (IsSelfAdjoint.of_nonneg hP))).mp hB'))
  apply denseRange_of_isSelfAdjoint hSA
  intro x y h
  apply hI
  have he := congrArg (graphWeightInterp P t) h
  change (graphWeightInterp P t*graphCoreEmbed P t) x=(graphWeightInterp P t*graphCoreEmbed P t) y at he
  rwa [graphCoreEmbed_weight P hP] at he

include hP in
theorem graphCoreEmbed_zero : graphCoreEmbed P 0=1 := by
  rw [graphCoreEmbed,graphWeightRatio_zero P hP,one_mul]
  abel

theorem graphCoreEmbed_one : graphCoreEmbed P 1=P := by rw [graphCoreEmbed,graphWeightRatio_one,zero_mul,add_zero]

include hP in
theorem graphCoreEmbed_strongContinuous (hI : Function.Injective P) (x : E) :
    Continuous fun t => graphCoreEmbed P t x :=
  continuous_const.add (graphWeightRatio_stronglyContinuous P hP hI ((1-P) x))

variable {Q : Type*} [Group Q] (U V : Q →* (E →L[ℂ] E)) (hUV : ∀ g, P*V g=U g*P)

include hP hUV in
theorem graphCoreEmbed_action (hI : Function.Injective P) (t : I) (g : Q) :
    graphActionInterp P U V t g*graphCoreEmbed P t=graphCoreEmbed P t*V g := by
  apply ContinuousLinearMap.ext
  intro x
  apply graphWeightInterp_injective P hP hI t
  have he : graphWeightInterp P t*(graphActionInterp P U V t g*graphCoreEmbed P t)=
      graphWeightInterp P t*(graphCoreEmbed P t*V g) := by
    rw [← mul_assoc,graphActionInterp_weight P hP U V hUV,mul_assoc,graphCoreEmbed_weight P hP,← mul_assoc,
      graphCoreEmbed_weight P hP,hUV]
  exact congrArg (fun T : E →L[ℂ] E => T x) he

end Bost.Lafforgue.Dirac
