module

public import Bost.Amenable.HigsonKasparovDeformationScaling

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E]

def c0Product (f g : C₀(E,ℂ)) : C₀(E × E,ℂ) where
  toFun z := f z.1*g z.2
  continuous_toFun := ((map_continuous f).comp continuous_fst).mul ((map_continuous g).comp continuous_snd)
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hf : ∀ᶠ x in cocompact E, ‖f x‖ < ε/(‖g‖+1) :=
      (ZeroAtInftyContinuousMapClass.zero_at_infty f).norm.eventually
        (gt_mem_nhds (show ε/(‖g‖+1)>‖(0:ℂ)‖ by rw [norm_zero]; positivity))
    have hg : ∀ᶠ x in cocompact E, ‖g x‖ < ε/(‖f‖+1) :=
      (ZeroAtInftyContinuousMapClass.zero_at_infty g).norm.eventually
        (gt_mem_nhds (show ε/(‖f‖+1)>‖(0:ℂ)‖ by rw [norm_zero]; positivity))
    obtain ⟨K,hK,hKF⟩ := hasBasis_cocompact.eventually_iff.mp hf
    obtain ⟨L,hL,hLG⟩ := hasBasis_cocompact.eventually_iff.mp hg
    apply hasBasis_cocompact.eventually_iff.mpr
    refine ⟨K ×ˢ L,hK.prod hL,fun z hz => ?_⟩
    change z ∉ K ×ˢ L at hz
    rw [dist_zero_right,norm_mul]
    by_cases h : z.1 ∈ K
    · have hz₂ : z.2 ∉ L := fun hz₂ => hz ⟨h,hz₂⟩
      have hm : ‖f z.1‖ ≤ ‖f‖ := f.toBCF.norm_coe_le_norm _
      calc
        _ ≤ ‖f‖*‖g z.2‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
        _ ≤ (‖f‖+1)*‖g z.2‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < ε := by
          rw [mul_comm]
          exact (lt_div_iff₀ (by positivity)).mp (hLG hz₂)
    · have hm : ‖g z.2‖ ≤ ‖g‖ := g.toBCF.norm_coe_le_norm _
      calc
        _ ≤ ‖f z.1‖*‖g‖ := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
        _ ≤ ‖f z.1‖*(‖g‖+1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < ε := (lt_div_iff₀ (by positivity)).mp (hKF h)

theorem c0Product_apply (f g : C₀(E,ℂ)) (x p : E) :
    c0Product f g (x,p)=f x*g p := rfl

theorem norm_c0Product_le (f g : C₀(E,ℂ)) : ‖c0Product f g‖ ≤ ‖f‖*‖g‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro z
  change ‖f z.1*g z.2‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (f.toBCF.norm_coe_le_norm _) (g.toBCF.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

theorem c0Product_sub_right (f g h : C₀(E,ℂ)) : c0Product f (g-h)=c0Product f g-c0Product f h := by
  apply ZeroAtInftyContinuousMap.ext
  intro z
  change f z.1*(g z.2-h z.2)=f z.1*g z.2-f z.1*h z.2
  rw [mul_sub]

theorem c0Product_star (f g : C₀(E,ℂ)) : star (c0Product f g) = c0Product (star f) (star g) := by
  apply ZeroAtInftyContinuousMap.ext
  intro z
  change star (f z.1*g z.2)=star (f z.1)*star (g z.2)
  rw [star_mul,mul_comm]

theorem c0Product_mul (f g h i : C₀(E,ℂ)) :
    c0Product f g*c0Product h i=c0Product (f*h) (g*i) := by
  apply ZeroAtInftyContinuousMap.ext
  intro z
  change (f z.1*g z.2)*(h z.1*i z.2)=(f z.1*h z.1)*(g z.2*i z.2)
  ring

end Bost.Amenable.HigsonKasparov.Deformation
