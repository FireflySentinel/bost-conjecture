module

public import Bost.Amenable.HigsonKasparovScaledDiracStar

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace OAI.WeakPureInfiniteness
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open ContinuousField FockSpace Bost.Analytic Bost.Asymptotic Statement
open Deformation (Time zeroFilter)

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (A : AffineData H G)
  (hlinear : ∀ x,Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

variable {Λ : Type*} [Preorder Λ] [IsDirectedOrder Λ] [Nonempty Λ] {F : Λ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i,F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s,IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
  (hmotion : ∀ (p : AffineMotion A) i x,∃ j y,
    hilbertAlgebraAction (motionAffineData A) p (diracSections τ hc i x).1=
      (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction (motionAffineData A) t p ((diracSections τ hc i x).2 t)-
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))

def kernelFamilyInclusion : C(I,KernelFiber (CompactFiber H)) →⋆ₙₐ[ℂ]
    C(I,DiracExtension τ hc hτ) :=
  compLeftHom (suspensionInclusion (diracSections τ hc) (isBasicFamily_diracSections τ hc hτ))
    (AddMonoidHomClass.isometry_of_norm
      (suspensionInclusion (diracSections τ hc) (isBasicFamily_diracSections τ hc hτ)) fun k =>
        NonUnitalStarAlgHom.norm_map
          (suspensionInclusion (diracSections τ hc) (isBasicFamily_diracSections τ hc hτ))
          (suspensionInclusion_injective _ _) k).continuous

def quotientFamily : C(I,DiracExtension τ hc hτ) →⋆ₙₐ[ℂ] C(I,HilbertAlgebra H) :=
  compLeftHom (diracQuotient τ hc hτ) (continuous_fst.comp continuous_subtype_val)

omit [CompleteSpace H] [SeparableSpace H] in
theorem kernelFamilyInclusion_injective :
    Function.Injective (kernelFamilyInclusion τ hc hτ) := fun _ _ h =>
  ContinuousMap.ext fun s => suspensionInclusion_injective _ _ (DFunLike.congr_fun h s)

omit [CompleteSpace H] [SeparableSpace H] in
theorem quotientFamily_eq_zero_iff (f : C(I,DiracExtension τ hc hτ)) :
    quotientFamily τ hc hτ f=0 ↔ f ∈ range (kernelFamilyInclusion τ hc hτ) := by
  let ι := suspensionInclusion (diracSections τ hc) (isBasicFamily_diracSections τ hc hτ)
  have hι : Isometry ι := AddMonoidHomClass.isometry_of_norm ι fun k =>
    NonUnitalStarAlgHom.norm_map ι (suspensionInclusion_injective _ _) k
  constructor
  · intro h
    have hm (s : I) : f s ∈ range ι :=
      (evaluateZero_eq_zero_iff_mem_range (diracSections τ hc)
        (isBasicFamily_diracSections τ hc hτ) (f s)).mp (DFunLike.congr_fun h s)
    choose k hk using hm
    have hkc : Continuous k := hι.isEmbedding.continuous_iff.mpr
      (f.continuous.congr fun s => (hk s).symm)
    exact ⟨⟨k,hkc⟩,ContinuousMap.ext hk⟩
  · rintro ⟨k,rfl⟩
    exact ContinuousMap.ext fun s =>
      (evaluateZero_eq_zero_iff_mem_range (diracSections τ hc)
        (isBasicFamily_diracSections τ hc hτ) _).mpr ⟨k s,rfl⟩

end Bost.Amenable.HigsonKasparov
