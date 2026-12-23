module

public import Bost.Amenable.HigsonKasparovScaledDiracEq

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

theorem continuous_scaledExtension :
    Continuous fun p : (I × G) × DiracExtension τ hc hτ =>
      scaledExtensionAction A hlinear hcocycle τ hc hτ hmotion p.1.1 p.1.2 p.2 := by
  have : IsTopologicalGroup (AffineMotion A) := motionTopologicalGroup A hlinear
  have : PolishSpace G := by
    let := IsTopologicalGroup.rightUniformSpace G
    have : IsRightUniformGroup G := { ‹IsTopologicalGroup G› with uniformity_eq := rfl }
    have : CompleteSpace G := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
    have : (uniformity G).IsCountablyGenerated := by
      rw [uniformity_eq_comap_nhds_one']
      infer_instance
    infer_instance
  have : PolishSpace (AffineMotion A) := (motionHomeomorph A).isClosedEmbedding.polishSpace
  let β := diracExtensionAction (motionAffineData A) (continuous_motionLinear A hlinear)
    (continuous_motionCocycle A) τ hc hτ hmotion
  have hβ : β.StronglyContinuous := diracExtensionAction_stronglyContinuous (motionAffineData A)
    (continuous_motionLinear A hlinear) (continuous_motionCocycle A) τ hc hτ hmotion
  have h : Continuous (Function.uncurry fun p z => β p z) :=
    Bost.Analytic.continuous_uncurry_isometric (fun p z => β p z) β.isometry
      fun z => hβ.continuous_orbit z
  exact (h.comp (((continuous_scaledMotion A hcocycle).comp continuous_fst).prodMk
    continuous_snd)).congr fun p =>
      (scaledExtensionAction_eq A hlinear hcocycle τ hc hτ hmotion p.1.1 p.1.2 p.2).symm

omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] in
theorem suspensionInclusion_scaledKernel (s : I) (g : G) (f : KernelFiber (CompactFiber H)) :
    suspensionInclusion (diracSections τ hc) (isBasicFamily_diracSections τ hc hτ)
        (scaledKernelAction A hlinear hcocycle s g f)=
      scaledExtensionAction A hlinear hcocycle τ hc hτ hmotion s g
        (suspensionInclusion (diracSections τ hc) (isBasicFamily_diracSections τ hc hτ) f) :=
  (suspensionInclusion_equivariant _ _ _ _ _
    (diracSections_equivariant (scaleCocycle A s.val) hlinear (hcocycle.const_smul s.val) τ hc hτ
      (scaled_equivariant A τ hc hmotion s.val)) g f).symm

include hτ hmotion in
theorem continuous_scaledKernel :
    Continuous fun p : (I × G) × KernelFiber (CompactFiber H) =>
      scaledKernelAction A hlinear hcocycle p.1.1 p.1.2 p.2 := by
  let ι := suspensionInclusion (diracSections τ hc) (isBasicFamily_diracSections τ hc hτ)
  have hι : Isometry ι := AddMonoidHomClass.isometry_of_norm ι fun f =>
    NonUnitalStarAlgHom.norm_map ι (suspensionInclusion_injective _ _) f
  refine hι.isEmbedding.continuous_iff.mpr ?_
  have h := (continuous_scaledExtension A hlinear hcocycle τ hc hτ hmotion).comp
    (continuous_fst.prodMk (hι.continuous.comp continuous_snd))
  exact h.congr fun p =>
    (suspensionInclusion_scaledKernel A hlinear hcocycle τ hc hτ hmotion p.1.1 p.1.2 p.2).symm

end Bost.Amenable.HigsonKasparov
