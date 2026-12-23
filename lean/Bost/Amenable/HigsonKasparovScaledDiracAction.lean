module

public import Bost.Amenable.HigsonKasparovScaledDiracFamily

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

def extensionFamilyAction : IsometricAction ℂ G C(I,DiracExtension τ hc hτ) :=
  familyAction (scaledExtensionAction A hlinear hcocycle τ hc hτ hmotion)
    (continuous_scaledExtension A hlinear hcocycle τ hc hτ hmotion)

def kernelFamilyAction : IsometricAction ℂ G C(I,KernelFiber (CompactFiber H)) :=
  familyAction (scaledKernelAction A hlinear hcocycle)
    (continuous_scaledKernel A hlinear hcocycle τ hc hτ hmotion)

end Bost.Amenable.HigsonKasparov
