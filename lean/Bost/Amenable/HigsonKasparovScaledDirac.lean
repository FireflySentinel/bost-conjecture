module

public import Bost.Amenable.HigsonKasparovScaledFiber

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

abbrev KernelFiber (C : Type*) [NonUnitalCStarAlgebra C] := C₀(OpenTime,C)

variable {Λ : Type*} [Preorder Λ] [IsDirectedOrder Λ] [Nonempty Λ] {F : Λ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i,F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s,IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
  (hmotion : ∀ (p : AffineMotion A) i x,∃ j y,
    hilbertAlgebraAction (motionAffineData A) p (diracSections τ hc i x).1=
      (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction (motionAffineData A) t p ((diracSections τ hc i x).2 t)-
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))

include hmotion in
omit [CompleteSpace H] [SeparableSpace H] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Preorder Λ] [IsDirectedOrder Λ]
  [Nonempty Λ] in
theorem scaled_equivariant (s : ℝ) (g : G) (i : Λ) (x : F i) : ∃ j y,
    hilbertAlgebraAction (scaleCocycle A s) g (diracSections τ hc i x).1=
      (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction (scaleCocycle A s) t g ((diracSections τ hc i x).2 t)-
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0) := by
  obtain ⟨j,y,h₁,h₂⟩ := hmotion (scaledMotion A s g) i x
  refine ⟨j,y,(scaledMotion_action A s g _).symm.trans h₁,h₂.congr fun t => ?_⟩
  rw [fiberAction_scaled]

def scaledExtensionAction (s : I) : IsometricAction ℂ G (DiracExtension τ hc hτ) :=
  diracExtensionAction (scaleCocycle A s.val) hlinear (hcocycle.const_smul s.val) τ hc hτ
    (scaled_equivariant A τ hc hmotion s.val)

def scaledKernelAction (s : I) : IsometricAction ℂ G (KernelFiber (CompactFiber H)) :=
  kernelAction (fiberAction (scaleCocycle A s.val))
    (continuous_fiberAction_path (scaleCocycle A s.val) hlinear (hcocycle.const_smul s.val))

end Bost.Amenable.HigsonKasparov
