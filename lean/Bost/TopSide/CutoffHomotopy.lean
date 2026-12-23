module

public import Bost.TopSide.Cutoff

@[expose] public section

noncomputable section
open scoped Pointwise ZeroAtInfty NNReal
open Filter Set MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic Bost.LocallyCompact

namespace Bost.TopSide.Cutoff

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace Y] [T2Space Y]
  [MulAction G Y] [ProperSMul G Y]
variable {μ : Measure G} [IsHaarMeasure μ]
variable (c d : Cutoff μ Y) (𝕜 : Type*) [RCLike 𝕜]

def blend (t : Set.Icc (0 : ℝ) 1) : Cutoff μ Y := by
  let f : C(Y, ℝ) :=
    ⟨fun y => (1-t.val) * c.function y + t.val * d.function y,
      (continuous_const.mul c.function.continuous).add (continuous_const.mul d.function.continuous)⟩
  have hc : HasCompactSupport f := by
    refine (c.compactSupport.union d.compactSupport).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_closure.union isClosed_closure))
    intro y hy
    by_contra h
    have h₁ : y ∉ tsupport c.function := fun hi => h (Or.inl hi)
    have h₂ : y ∉ tsupport d.function := fun hi => h (Or.inr hi)
    apply hy
    change (1-t.val) * c.function y + t.val * d.function y = 0
    rw [image_eq_zero_of_notMem_tsupport h₁, image_eq_zero_of_notMem_tsupport h₂, mul_zero,
      mul_zero, add_zero]
  refine ⟨f, hc, fun y => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2)
    (c.nonneg y)) (mul_nonneg t.property.1 (d.nonneg y)), fun y => ?_⟩
  change (∫ g, (1-t.val) * c.function (g⁻¹ • y) + t.val * d.function (g⁻¹ • y) ∂μ) = 1
  rw [integral_add ((c.integrable y).const_mul _) ((d.integrable y).const_mul _),
    integral_const_mul, integral_const_mul, c.normalize, d.normalize]
  ring

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Y] in
@[simp] theorem blend_apply (t : Set.Icc (0 : ℝ) 1) (y : Y) :
    (c.blend d t).function y = (1-t.val) * c.function y + t.val * d.function y := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [T2Space Y] [ProperSMul G Y] [μ.IsHaarMeasure] in
@[ext] theorem ext {c d : Cutoff μ Y} (he : ∀ y, c.function y = d.function y) : c = d := by
  have hf : c.function = d.function := ContinuousMap.ext he
  cases c; cases d; congr

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Y] in
@[simp] theorem blend_zero : c.blend d 0 = c := by ext y; simp
omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Y] in
@[simp] theorem blend_one : c.blend d 1 = d := by ext y; simp

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space Y] in
private theorem blend_eq_zero {y : Y} (hy : y ∉ tsupport c.function ∪ tsupport d.function)
    (t : Set.Icc (0 : ℝ) 1) : (c.blend d t).function y = 0 := by
  simp [image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inl h)),
    image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inr h))]

omit [T2Space Y] in
theorem continuous_blend_coefficient (s : ℝ) :
    Continuous fun p : Set.Icc (0 : ℝ) 1 × G => (c.blend d p.1).coefficient 𝕜 s p.2 := by
  let K := tsupport c.function ∪ tsupport d.function
  have hK : IsCompact K := c.compactSupport.union d.compactSupport
  refine continuous_of_compact_support_family _ ?_ hK ?_
  · have hc : Continuous fun z : Set.Icc (0 : ℝ) 1 × Y => (c.blend d z.1).function z.2 := by
      simp only [blend_apply]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (c.function.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (d.function.continuous.comp continuous_snd))
    simp only [coefficient_apply, cutoffCoefficient]
    apply (algebraMap_isometry ℝ 𝕜).continuous.comp
    exact ((continuous_modularPower.comp (continuous_const.prodMk continuous_fst.snd))).mul
      (Real.continuous_sqrt.comp ((hc.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (hc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.inv.smul continuous_snd)))))
  · intro p y hy
    simp [cutoffCoefficient, c.blend_eq_zero d hy p.1]

omit [T2Space Y] in
theorem continuous_blend_projection (s : ℝ) :
    Continuous fun t : Set.Icc (0 : ℝ) 1 => (c.blend d t).projection 𝕜 s := by
  let K := tsupport c.function ∪ tsupport d.function
  let D := {g : G | (g • K ∩ K).Nonempty}
  have hK : IsCompact K := c.compactSupport.union d.compactSupport
  have hD : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty hK hK
  exact continuous_ofIntegrable_family (c.continuous_blend_coefficient d 𝕜 s)
    (fun t => (c.blend d t).integrable_coefficient 𝕜 s) hD (fun t g hg => by
      ext y
      by_cases hy : y ∈ K
      · have hgi : g⁻¹ • y ∉ K := fun h => hg ⟨y, ⟨g⁻¹ • y,h,smul_inv_smul g y⟩,hy⟩
        simp [cutoffCoefficient, c.blend_eq_zero d hgi t]
      · simp [cutoffCoefficient, c.blend_eq_zero d hy t])

end Bost.TopSide.Cutoff
