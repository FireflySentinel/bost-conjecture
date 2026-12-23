module

public import Bost.Amenable.HigsonKasparovScaledDiracQuotient
public import Bost.Amenable.Asymptotic.Composition
public import Bost.Amenable.Asymptotic.SuspensionMorphism
public import Bost.Amenable.Asymptotic.UnitizationExtension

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

theorem exists_scaledDiracCentralMorphism :
    ∃ (lift : C(I,HilbertAlgebra H) → C(I,DiracExtension τ hc hτ))
      (w : QuasicentralUnit (kernelFamilyAction A hlinear hcocycle τ hc hτ hmotion)
        ((Unitization.inrNonUnitalStarAlgHom ℂ C(I,DiracExtension τ hc hτ)).comp
          (kernelFamilyInclusion τ hc hτ))
        (range fun a => (lift a : Unitization ℂ C(I,DiracExtension τ hc hτ))))
      (φ : AsymptoticMorphism
        (suspensionAction (homotopyAction A hlinear hcocycle) 1)
        (kernelFamilyAction A hlinear hcocycle τ hc hτ hmotion)),
      (∀ a,quotientFamily τ hc hτ (lift a)=a) ∧
      ∀ (f : C₀(openCube 1,ℂ)) (a : C(I,HilbertAlgebra H)),
        Tendsto (fun t =>
          (Unitization.inrNonUnitalStarAlgHom ℂ C(I,DiracExtension τ hc hτ)).comp
              (kernelFamilyInclusion τ hc hτ) (φ.map t (scalarCoefficientSection f a))-
            cfc (extendZero cubeCoordinate f)
              ((Unitization.inrNonUnitalStarAlgHom ℂ C(I,DiracExtension τ hc hτ)).comp
                (kernelFamilyInclusion τ hc hτ) (w.unit t))*
              (lift a : Unitization ℂ C(I,DiracExtension τ hc hτ))) atTop (𝓝 0) := by
  have : (extensionFamilyAction A hlinear hcocycle τ hc hτ hmotion).StronglyContinuous :=
    familyAction_stronglyContinuous _ _
  have : (extensionFamilyAction A hlinear hcocycle τ hc hτ hmotion).PreservesStar :=
    extensionFamilyAction_preservesStar A hlinear hcocycle τ hc hτ hmotion
  have : (kernelFamilyAction A hlinear hcocycle τ hc hτ hmotion).StronglyContinuous :=
    familyAction_stronglyContinuous _ _
  have : SeparableSpace (DiracExtension τ hc hτ) := diracExtension_separable τ hc hτ
  have : SecondCountableTopology (DiracExtension τ hc hτ) :=
    UniformSpace.secondCountable_of_separable _
  have hi : Isometry (kernelFamilyInclusion τ hc hτ) :=
    AddMonoidHomClass.isometry_of_norm _ fun k =>
      NonUnitalStarAlgHom.norm_map (kernelFamilyInclusion τ hc hτ)
        (kernelFamilyInclusion_injective τ hc hτ) k
  have : SecondCountableTopology C(I,KernelFiber (CompactFiber H)) :=
    hi.isEmbedding.secondCountableTopology
  exact exists_extensionCentralMorphism (kernelFamilyAction A hlinear hcocycle τ hc hτ hmotion)
    (extensionFamilyAction A hlinear hcocycle τ hc hτ hmotion)
    (homotopyAction A hlinear hcocycle) (kernelFamilyInclusion τ hc hτ)
    (kernelFamilyInclusion_injective τ hc hτ) (quotientFamily τ hc hτ)
    (compLeftHom_surjective _ _ (diracQuotient_surjective τ hc hτ))
    (quotientFamily_eq_zero_iff τ hc hτ)
    (fun g k => ContinuousMap.ext fun s =>
      suspensionInclusion_scaledKernel A hlinear hcocycle τ hc hτ hmotion s g (k s))
    (fun g x => ContinuousMap.ext fun s =>
      diracQuotient_equivariant (scaleCocycle A s.val) hlinear (hcocycle.const_smul s.val)
        τ hc hτ (scaled_equivariant A τ hc hmotion s.val) g (x s))

theorem exists_scaledDiracComposite
    (φ : AsymptoticMorphism (suspensionAction (homotopyAction A hlinear hcocycle) 1)
      (kernelFamilyAction A hlinear hcocycle τ hc hτ hmotion)) :
    ∃ (β : AsymptoticMorphism
        (suspensionAction (IsometricAction.trivial : IsometricAction ℂ G C₀(ℝ,ℂ)) 1)
        (suspensionAction (homotopyAction A hlinear hcocycle) 1))
      (d : ℕ → Susp 1 C₀(ℝ,ℂ)) (r₀ : Set.Ici (1:ℝ) → ℝ), DenseRange d ∧ HasContinuousBound r₀ ∧
      (∀ (f : Susp 1 C₀(ℝ,ℂ)),∀ ε > (0:ℝ),∀ᶠ t in atTop,∀ x,
        ‖β.map t f x-(dualDiracHomotopyAsymptotic A hlinear hcocycle).map t (f x)‖<ε) ∧
      ∀ r : Set.Ici (1:ℝ) → Set.Ici (1:ℝ),Continuous r → (∀ t,r₀ t ≤ r t) →
        ∃ χ : AsymptoticMorphism
            (suspensionAction (IsometricAction.trivial : IsometricAction ℂ G C₀(ℝ,ℂ)) 1)
            (kernelFamilyAction A hlinear hcocycle τ hc hτ hmotion),
          ∀ x : StarExpr,Tendsto (fun t => χ.map t (x.eval d)-
            φ.map (r t) (β.map t (x.eval d))) atTop (𝓝 0) := by
  have : (IsometricAction.trivial : IsometricAction ℂ G C₀(ℝ,ℂ)).StronglyContinuous :=
    ⟨fun _ => continuous_const⟩
  have : (homotopyAction A hlinear hcocycle).StronglyContinuous :=
    homotopyAction_stronglyContinuous A hlinear hcocycle
  have : (homotopyAction A hlinear hcocycle).PreservesStar :=
    homotopyAction_preservesStar A hlinear hcocycle
  have : (kernelFamilyAction A hlinear hcocycle τ hc hτ hmotion).StronglyContinuous :=
    familyAction_stronglyContinuous _ _
  have : (kernelFamilyAction A hlinear hcocycle τ hc hτ hmotion).PreservesStar :=
    kernelFamilyAction_preservesStar A hlinear hcocycle τ hc hτ hmotion
  obtain ⟨β,hβ⟩ := exists_suspensionMorphism (dualDiracHomotopyAsymptotic A hlinear hcocycle)
  let d := denseSeq (Susp 1 C₀(ℝ,ℂ))
  obtain ⟨r₀,hr₀,h⟩ := exists_composition_bounded β φ d (denseRange_denseSeq _)
  exact ⟨β,d,r₀,denseRange_denseSeq _,hr₀,hβ,h⟩

end Bost.Amenable.HigsonKasparov
