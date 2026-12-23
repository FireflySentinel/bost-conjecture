module

public import Bost.LocallyCompact.HaarCutoffK
public import Bost.LocallyCompact.HaarCutoffExistence
public import Bost.LocallyCompact.HaarContinuousFamilies

@[expose] public section

noncomputable section
open scoped Pointwise ZeroAtInfty NNReal
open Filter Set MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic

namespace Bost.LocallyCompact.HaarCutoff

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ProperSMul G X]
variable {μ : Measure G} [IsHaarMeasure μ] [SFinite μ]
variable (c d : HaarCutoff (X := X) μ) (𝕜 : Type) [RCLike 𝕜]

def blend (t : Set.Icc (0 : ℝ) 1) : HaarCutoff (X := X) μ := by
  let f : C(X, ℝ) :=
    ⟨fun x => (1-t.val) * c.function x + t.val * d.function x,
      (continuous_const.mul c.function.continuous).add (continuous_const.mul d.function.continuous)⟩
  have hc : HasCompactSupport f := by
    refine (c.compactSupport.union d.compactSupport).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_closure.union isClosed_closure))
    intro x hx
    by_contra h
    have h₁ : x ∉ tsupport c.function := fun hi => h (Or.inl hi)
    have h₂ : x ∉ tsupport d.function := fun hi => h (Or.inr hi)
    apply hx
    change (1-t.val) * c.function x + t.val * d.function x = 0
    rw [image_eq_zero_of_notMem_tsupport h₁, image_eq_zero_of_notMem_tsupport h₂, mul_zero, mul_zero, add_zero]
  refine ⟨f, hc, fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2)
    (c.nonneg x)) (mul_nonneg t.property.1 (d.nonneg x)), LocallyCompact.integrable_orbit μ hc,
    fun x => ?_⟩
  change (∫ g, (1-t.val) * c.function (g⁻¹ • x) + t.val * d.function (g⁻¹ • x) ∂μ) = 1
  rw [integral_add ((c.integrable_orbit x).const_mul _) ((d.integrable_orbit x).const_mul _),
    integral_const_mul, integral_const_mul, c.normalize, d.normalize]
  ring

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space X] [SFinite μ] in
@[simp] theorem blend_apply (t : Set.Icc (0 : ℝ) 1) (x : X) :
    (c.blend d t).function x = (1-t.val) * c.function x + t.val * d.function x := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BorelSpace G] [ProperSMul G X] [μ.IsHaarMeasure] in
@[ext] theorem ext {c d : HaarCutoff (X := X) μ} (he : ∀ x, c.function x = d.function x) : c = d := by
  have hf : c.function = d.function := ContinuousMap.ext he
  cases c; cases d; congr

@[simp] theorem blend_zero : c.blend d 0 = c := by ext x; simp
@[simp] theorem blend_one : c.blend d 1 = d := by ext x; simp

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space X] [SFinite μ] in
private theorem blend_eq_zero {x : X} (hx : x ∉ tsupport c.function ∪ tsupport d.function)
    (t : Set.Icc (0 : ℝ) 1) : (c.blend d t).function x = 0 := by
  simp [image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h)),
    image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h))]

theorem continuous_blend_coefficient :
    Continuous fun p : Set.Icc (0 : ℝ) 1 × G => (c.blend d p.1).coefficient 𝕜 p.2 := by
  let K := tsupport c.function ∪ tsupport d.function
  have hK : IsCompact K := c.compactSupport.union d.compactSupport
  refine continuous_of_compact_support_family _ ?_ hK ?_
  · have hc : Continuous fun z : Set.Icc (0 : ℝ) 1 × X => (c.blend d z.1).function z.2 := by
      simp only [blend_apply]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (c.function.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (d.function.continuous.comp continuous_snd))
    simp only [coefficient_apply, cutoffCoefficient]
    apply (algebraMap_isometry ℝ 𝕜).continuous.comp
    exact (continuous_halfModular.comp continuous_fst.snd).mul
      (Real.continuous_sqrt.comp ((hc.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (hc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.inv.smul continuous_snd)))))
  · intro p x hx
    simp [cutoffCoefficient, c.blend_eq_zero d hx p.1]

theorem continuous_blend_projection : Continuous fun t : Set.Icc (0 : ℝ) 1 => (c.blend d t).projection 𝕜 := by
  let K := tsupport c.function ∪ tsupport d.function
  let D := {g : G | (g • K ∩ K).Nonempty}
  have hK : IsCompact K := c.compactSupport.union d.compactSupport
  have hD : IsCompact D := ProperSMul.isCompact_setOfPred_inter_nonempty hK hK
  exact continuous_ofIntegrable_family (c.continuous_blend_coefficient d 𝕜)
    (fun t => (c.blend d t).integrable_coefficient 𝕜) hD (fun t g hg => by
      ext x
      by_cases hx : x ∈ K
      · have hgi : g⁻¹ • x ∉ K := fun h => hg ⟨x, ⟨g⁻¹ • x,h,smul_inv_smul g x⟩,hx⟩
        simp [cutoffCoefficient, c.blend_eq_zero d hgi t]
      · simp [cutoffCoefficient, c.blend_eq_zero d hx t])

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem cutoffKZero_eq : c.cutoffKZero 𝕜 = d.cutoffKZero 𝕜 := by
  have hp : Continuous (fun t : Set.Icc (0 : ℝ) 1 => ((c.blend d t).projection 𝕜 : CutoffAlgebra 𝕜 X μ)) :=
    c.continuous_blend_projection d 𝕜
  have hi (u : HaarCutoff (X := X) μ) := u.projection_idempotent 𝕜
  have path := idealIdempotentKZero_parameter_path (𝕜 := 𝕜)
    (A := CutoffAlgebra 𝕜 X μ)
    (T := HaarCutoff (X := X) μ) (a := c) (b := d) (fun u => u.projection 𝕜) hi (c.blend d)
    hp (c.blend_zero d) (c.blend_one d)
  apply Subtype.ext
  unfold cutoffKZero
  exact congrArg Subtype.val path

end Bost.LocallyCompact.HaarCutoff
