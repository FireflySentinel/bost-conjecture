module

public import Bost.Amenable.HigsonKasparovScaledDirac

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

omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] in
theorem scaledExtensionAction_eq (s : I) (g : G) (z : DiracExtension τ hc hτ) :
    scaledExtensionAction A hlinear hcocycle τ hc hτ hmotion s g z=
      diracExtensionAction (motionAffineData A) (continuous_motionLinear A hlinear)
        (continuous_motionCocycle A) τ hc hτ hmotion (scaledMotion A s.val g) z := by
  unfold scaledExtensionAction diracExtensionAction
  refine Subtype.ext (Prod.ext ?_ (BoundedContinuousFunction.ext fun t => ?_))
  · rw [fieldAction_val,fieldAction_val,sectionsAction_fst,sectionsAction_fst,
      scaledMotion_action]
  · rw [fieldAction_val,fieldAction_val,sectionsAction_snd,sectionsAction_snd,fiberAction_scaled]

end Bost.Amenable.HigsonKasparov
