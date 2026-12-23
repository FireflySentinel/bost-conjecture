module

public import Bost.Almost.GraphInterpolationContinuity
public import Bost.Almost.GraphNormalizedCompact

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (hP : 0 ≤ P)

def graphWeightInterpInverse (t : I) : E →L[ℂ] E := cfc (fun r : ℝ => ((1-t.val)*r+t.val)⁻¹) P

include hP in
theorem graphWeightInterpInverse_mul (t : I) (ht : 0 < t.val) : graphWeightInterpInverse P t * graphWeightInterp P t = 1 := by
  have hc : ContinuousOn (fun r : ℝ => (1-t.val)*r+t.val) (spectrum ℝ P) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hn (r : ℝ) (hr : r ∈ spectrum ℝ P) : (1-t.val)*r+t.val ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) (spectrum_nonneg_of_nonneg hP hr)) ht)
  have hc' : ContinuousOn (fun r : ℝ => ((1-t.val)*r+t.val)⁻¹) (spectrum ℝ P) := hc.inv₀ hn
  rw [graphWeightInterp_cfc P hP t,graphWeightInterpInverse,← cfc_mul _ _ _ hc' hc,
    ← cfc_const_one ℝ P (ha := IsSelfAdjoint.of_nonneg hP)]
  exact cfc_congr fun r hr => inv_mul_cancel₀ (hn r hr)

include hP in
theorem graphWeightInterp_injective (hI : Function.Injective P) (t : I) : Function.Injective (graphWeightInterp P t) := by
  by_cases ht : t=0
  · subst t
    rw [graphWeightInterp,show (0:I).val=0 from rfl,sub_zero,one_smul,zero_smul,add_zero]
    exact hI
  · have hpos : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
    intro x y h
    have he := congrArg (graphWeightInterpInverse P t) h
    change ((graphWeightInterpInverse P t)*graphWeightInterp P t) x = ((graphWeightInterpInverse P t)*graphWeightInterp P t) y at he
    rwa [graphWeightInterpInverse_mul P hP t hpos,_root_.one_apply_eq_self,_root_.one_apply_eq_self] at he

variable {Q : Type*} [Group Q] [TopologicalSpace Q] (U V : Q →* (E →L[ℂ] E))
    (hUV : ∀ g, P*V g=U g*P)

def graphActionInterp (t : I) (g : Q) : E →L[ℂ] E := U g+graphWeightRatio P t*(V g-U g)

omit [TopologicalSpace Q] in
include hP hUV in
theorem graphActionInterp_weight (t : I) (g : Q) : graphWeightInterp P t*graphActionInterp P U V t g=U g*graphWeightInterp P t := by
  let W := graphWeightInterp P t
  let B := graphWeightRatio P t
  have he : W*B=(1-t.val) • P := (graphWeightRatio_commute_interp P hP t).eq.symm.trans (graphWeightRatio_mul_interp P hP t)
  change W*(U g+B*(V g-U g))=U g*W
  rw [mul_add,← mul_assoc W B _,he,smul_mul_assoc,mul_sub,hUV]
  change ((1-t.val) • P+t.val • 1)*U g+(1-t.val) • (U g*P-P*U g)=U g*((1-t.val) • P+t.val • 1)
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,mul_add,mul_smul_comm,mul_smul_comm,mul_one,smul_sub]
  abel

include hP hUV in
def graphActionInterpMonoidHom (hI : Function.Injective P) (t : I) : Q →* (E →L[ℂ] E) where
  toFun := graphActionInterp P U V t
  map_one' := by simp [graphActionInterp]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    apply graphWeightInterp_injective P hP hI t
    let W := graphWeightInterp P t
    let V₁ := graphActionInterp P U V t
    have hc : W*V₁ (g*h)=W*(V₁ g*V₁ h) := by
      calc
        _ = U (g*h)*W := graphActionInterp_weight P hP U V hUV t (g*h)
        _ = U g*(U h*W) := by rw [map_mul,mul_assoc]
        _ = U g*(W*V₁ h) := by rw [← graphActionInterp_weight P hP U V hUV t h]
        _ = W*(V₁ g*V₁ h) := by rw [← mul_assoc,← graphActionInterp_weight P hP U V hUV t g,mul_assoc]
    exact congrArg (fun T : E →L[ℂ] E => T x) hc

end Bost.Lafforgue.Dirac
