module

public import Bost.Amenable.HigsonKasparovScaledDiracAction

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

theorem extensionFamilyAction_preservesStar :
    (extensionFamilyAction A hlinear hcocycle τ hc hτ hmotion).PreservesStar :=
  familyAction_preservesStar _ _ fun s =>
    diracExtensionAction_preservesStar (scaleCocycle A s.val) hlinear (hcocycle.const_smul s.val)
      τ hc hτ (scaled_equivariant A τ hc hmotion s.val)

theorem kernelFamilyAction_preservesStar :
    (kernelFamilyAction A hlinear hcocycle τ hc hτ hmotion).PreservesStar := by
  refine familyAction_preservesStar _ _ fun s => ⟨fun g f => ?_⟩
  refine suspensionInclusion_injective (diracSections τ hc)
    (isBasicFamily_diracSections τ hc hτ) ?_
  have h := diracExtensionAction_preservesStar (scaleCocycle A s.val) hlinear
    (hcocycle.const_smul s.val) τ hc hτ (scaled_equivariant A τ hc hmotion s.val)
  let ι := suspensionInclusion (diracSections τ hc) (isBasicFamily_diracSections τ hc hτ)
  have hk := suspensionInclusion_scaledKernel A hlinear hcocycle τ hc hτ hmotion s g
  refine (hk (star f)).trans ?_
  refine (congrArg (scaledExtensionAction A hlinear hcocycle τ hc hτ hmotion s g)
    (map_star ι f)).trans ?_
  refine (h.map_star g (ι f)).trans ?_
  exact (congrArg star (hk f)).symm.trans (map_star ι _).symm

end Bost.Amenable.HigsonKasparov
