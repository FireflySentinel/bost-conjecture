module

public import Bost.Amenable.HigsonKasparovDiracPathSection
public import Bost.Amenable.Asymptotic.CentralUniqueness
public import Bost.Amenable.Asymptotic.EtaModule
public import Bost.Amenable.Asymptotic.QuasicentralExistence

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathMorphismBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [SeparableSpace H]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [BaireSpace Γ]
  (D : AffineData H Γ) (hDl : ∀ x, Continuous fun p => D.linear p x)
  (hDc : Continuous D.cocycle) (μ : I → G →* Γ)
  (hμ : Continuous fun q : I × G => μ q.1 q.2)
  (hmotion : ∀ (p : Γ) i x, ∃ j y,
    hilbertAlgebraAction D p (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction D t p ((diracSections τ hc i x).2 t) -
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle) (hμl : ∀ s g, D.linear (μ s g) = A.linear g)
  (hμc : ∀ s g, D.cocycle (μ s g) = s.val • A.cocycle g)

instance diracPathCompactsCStar : NonUnitalCStarAlgebra
    (diracPathObj D hDl hDc μ hμ).compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra (diracPathObj D hDl hDc μ hμ).compacts.alg

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
include hmotion in
theorem translate_diracPathOp (g : G) (f : C(I, DiracExtension τ hc hτ)) :
    multiplierAction (diracPathObj D hDl hDc μ hμ).module g
        (diracPathOp τ hc hτ D hDl hDc μ hμ f) =
      diracPathOp τ hc hτ D hDl hDc μ hμ
        (pathExtensionAction τ hc hτ D hDl hDc μ hμ hmotion g f) :=
  translate_pathOperatorHom τ hc hτ D hDl hDc μ hμ hmotion g f

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
include hmotion in
theorem continuous_multiplierAction_diracPathSection (a : C(I, HilbertAlgebra H)) :
    Continuous fun g : G => multiplierAction (diracPathObj D hDl hDc μ hμ).module g
      (diracPathSection τ hc hτ D hDl hDc μ hμ a) := by
  have hβ : (pathExtensionAction τ hc hτ D hDl hDc μ hμ hmotion).StronglyContinuous := by
    have := diracExtensionAction_stronglyContinuous D hDl hDc τ hc hτ hmotion
    exact familyAction_stronglyContinuous _ _
  exact ((continuous_diracPathOp τ hc hτ D hDl hDc μ hμ).comp
    (hβ.continuous_orbit (diracPathLift τ hc hτ a))).congr fun g =>
      (translate_pathOperatorHom τ hc hτ D hDl hDc μ hμ hmotion g
        (diracPathLift τ hc hτ a)).symm

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
include hmotion hμl hμc in
theorem multiplierAction_diracPathSection (g : G) (a : C(I, HilbertAlgebra H)) :
    multiplierAction (diracPathObj D hDl hDc μ hμ).module g
          (diracPathSection τ hc hτ D hDl hDc μ hμ a) -
        diracPathSection τ hc hτ D hDl hDc μ hμ (homotopyAction A hlinear hcocycle g a) ∈
      range (diracPathObj D hDl hDc μ hμ).compactsInclusion := by
  have key : diracPathOp τ hc hτ D hDl hDc μ hμ
        (pathExtensionAction τ hc hτ D hDl hDc μ hμ hmotion g (diracPathLift τ hc hτ a)) -
      diracPathSection τ hc hτ D hDl hDc μ hμ (homotopyAction A hlinear hcocycle g a) ∈
        range (diracPathObj D hDl hDc μ hμ).compactsInclusion := by
    refine diracPathOp_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion _ _ fun r => ?_
    refine (congrArg (diracQuotient τ hc hτ) (pathExtensionAction_apply τ hc hτ D hDl hDc μ hμ
      hmotion g (diracPathLift τ hc hτ a) r)).trans ?_
    refine (diracQuotient_equivariant D hDl hDc τ hc hτ hmotion (μ r g)
      (diracPathLift τ hc hτ a r)).trans ?_
    refine (congrArg (hilbertAlgebraAction D (μ r g))
      (diracQuotient_diracPathLift τ hc hτ a r)).trans ?_
    refine (hilbertAlgebraAction_congr D (scaleCocycle A r.val) (hμl r g) (hμc r g) (a r)).trans ?_
    exact (diracQuotient_diracPathLift τ hc hτ (homotopyAction A hlinear hcocycle g a) r).symm
  exact Set.mem_of_eq_of_mem (congrArg
    (fun T : (diracPathObj D hDl hDc μ hμ).module.hilbert.adjointable =>
      T - diracPathSection τ hc hτ D hDl hDc μ hμ (homotopyAction A hlinear hcocycle g a))
    (translate_pathOperatorHom τ hc hτ D hDl hDc μ hμ hmotion g (diracPathLift τ hc hτ a))) key

include hmotion hμl hμc in
theorem exists_diracPathMorphism :
    ∃ (α : AsymptoticMorphism (suspensionAction (homotopyAction A hlinear hcocycle) 1)
        (diracPathObj D hDl hDc μ hμ).compacts.alg.action)
      (w : QuasicentralUnit (diracPathObj D hDl hDc μ hμ).compacts.alg.action
        (diracPathObj D hDl hDc μ hμ).compactsInclusion
        (range (diracPathSection τ hc hτ D hDl hDc μ hμ))),
      IsCentralMorphism (diracPathObj D hDl hDc μ hμ).compactsInclusion w.unit
        (diracPathSection τ hc hτ D hDl hDc μ hμ) α := by
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).path.alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).path.admissible.2.1⟩
  let : CStarAlgebra (diracPathObj D hDl hDc μ hμ).module.hilbert.adjointable :=
    Bost.Analytic.HilbertModule.complexAdjointable _
  have : (diracPathObj D hDl hDc μ hμ).compacts.alg.action.StronglyContinuous :=
    (diracPathObj D hDl hDc μ hμ).compacts.continuous
  have : SeparableSpace (diracPathObj D hDl hDc μ hμ).compacts.alg.carrier :=
    (diracPathObj D hDl hDc μ hμ).compacts.admissible.2.2
  have hsc := continuous_multiplierAction_diracPathSection τ hc hτ D hDl hDc μ hμ hmotion
  obtain ⟨w⟩ := exists_quasicentralUnit (diracPathObj D hDl hDc μ hμ).compacts.alg.action
    (multiplierAction (diracPathObj D hDl hDc μ hμ).module)
    (diracPathObj D hDl hDc μ hμ).compactsInclusion
    (diracPathObj D hDl hDc μ hμ).compactsInclusion_injective
    (diracPathObj D hDl hDc μ hμ).exists_compactsInclusion_mul
    (diracPathObj D hDl hDc μ hμ).compactsInclusion_equivariant
    (range (diracPathSection τ hc hτ D hDl hDc μ hμ))
    (isSeparable_range_diracPathSection τ hc hτ D hDl hDc μ hμ)
    (by
      rintro _ ⟨a, rfl⟩
      exact hsc a)
  obtain ⟨α, hα⟩ := exists_centralAsymptoticMorphism
    (diracPathObj D hDl hDc μ hμ).compacts.alg.action
    (multiplierAction (diracPathObj D hDl hDc μ hμ).module)
    (diracPathObj D hDl hDc μ hμ).compactsInclusion
    (diracPathObj D hDl hDc μ hμ).compactsInclusion_injective
    (diracPathObj D hDl hDc μ hμ).exists_compactsInclusion_mul
    (diracPathObj D hDl hDc μ hμ).compactsInclusion_equivariant
    (diracPathSection τ hc hτ D hDl hDc μ hμ) hsc
    (diracPathSection_mul τ hc hτ D hDl hDc μ hμ hmotion)
    (diracPathSection_add τ hc hτ D hDl hDc μ hμ hmotion)
    (diracPathSection_smul τ hc hτ D hDl hDc μ hμ hmotion)
    (diracPathSection_star τ hc hτ D hDl hDc μ hμ hmotion)
    (homotopyAction A hlinear hcocycle)
    (multiplierAction_diracPathSection τ hc hτ D hDl hDc μ hμ hmotion A hlinear hcocycle hμl hμc) w
  exact ⟨α, w, hα⟩

end Bost.Amenable.HigsonKasparov
