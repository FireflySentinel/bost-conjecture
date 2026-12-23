module

public import Bost.Amenable.HigsonKasparovDiracPathLiftRelations

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathBottBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
  {G : Type v} [Group G] [TopologicalSpace G] [SeparableSpace H]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [BaireSpace Γ]
  (D : AffineData H Γ) (hDl : ∀ x, Continuous fun p => D.linear p x)
  (hDc : Continuous D.cocycle) (μ : I → G →* Γ)
  (hμ : Continuous fun q : I × G => μ q.1 q.2)
  (hmotion : ∀ (p : Γ) i x, ∃ j y,
    hilbertAlgebraAction D p (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction D t p ((diracSections τ hc i x).2 t) -
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))
  (s : I) (S : AffineData H G) (hSl : ∀ x, Continuous fun g => S.linear g x)
  (hSc : Continuous S.cocycle) (hl : ∀ g, D.linear (μ s g) = S.linear g)
  (hcc : ∀ g, D.cocycle (μ s g) = S.cocycle g)
  (q : HilbertAlgebra H → DiracExtension τ hc hτ) (hq : ∀ a, diracQuotient τ hc hτ (q a) = a)

theorem continuous_diracBottOperator :
    Continuous fun x : DiracExtension τ hc hτ => diracBottOperator S hSl hSc τ hc hτ x :=
  continuous_extensionOperatorHom τ hc hτ

include hDl hDc hμ hmotion hl hcc in
theorem continuous_multiplierAction_diracBottOperator (x : DiracExtension τ hc hτ) :
    Continuous fun g : G => multiplierAction (diracBottTarget S hSl hSc).module g
      (diracBottOperator S hSl hSc τ hc hτ x) := by
  have hβ : (diracExtensionAction D hDl hDc τ hc hτ hmotion).StronglyContinuous :=
    diracExtensionAction_stronglyContinuous D hDl hDc τ hc hτ hmotion
  have hμs : Continuous fun g : G => μ s g := hμ.comp (Continuous.prodMk_right s)
  have horbit : Continuous fun g : G =>
      diracExtensionAction D hDl hDc τ hc hτ hmotion (μ s g) x :=
    (hβ.continuous_orbit x).comp hμs
  exact ((continuous_diracBottOperator τ hc hτ S hSl hSc).comp horbit).congr fun g =>
    (multiplierAction_diracBottOperator τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc
      g x).symm

theorem isSeparable_range_diracBottOperator :
    IsSeparable (range fun a => diracBottOperator S hSl hSc τ hc hτ (q a)) := by
  have : SeparableSpace (DiracExtension τ hc hτ) := diracExtension_separable τ hc hτ
  have : SecondCountableTopology (DiracExtension τ hc hτ) :=
    UniformSpace.secondCountable_of_separable _
  refine (isSeparable_range (continuous_diracBottOperator τ hc hτ S hSl hSc)).mono ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨q a, rfl⟩

instance diracBottCompactsCStar : NonUnitalCStarAlgebra
    (diracBottTarget S hSl hSc).compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra (diracBottTarget S hSl hSc).compacts.alg

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [IsTopologicalGroup Γ] [BaireSpace Γ] in
theorem exists_diracBottUnit (K : Set (diracBottTarget S hSl hSc).module.hilbert.adjointable)
    (hK : IsSeparable K)
    (hKc : ∀ m ∈ K, Continuous fun g : G =>
      multiplierAction (diracBottTarget S hSl hSc).module g m) :
    Nonempty (QuasicentralUnit (diracBottTarget S hSl hSc).compacts.alg.action
      (diracBottTarget S hSl hSc).compactsInclusion K) := by
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩
  let : CStarAlgebra (diracBottTarget S hSl hSc).module.hilbert.adjointable :=
    Bost.Analytic.HilbertModule.complexAdjointable _
  have : (diracBottTarget S hSl hSc).compacts.alg.action.StronglyContinuous :=
    (diracBottTarget S hSl hSc).compacts.continuous
  have : SeparableSpace (diracBottTarget S hSl hSc).compacts.alg.carrier :=
    (diracBottTarget S hSl hSc).compacts.admissible.2.2
  exact exists_quasicentralUnit (diracBottTarget S hSl hSc).compacts.alg.action
    (multiplierAction (diracBottTarget S hSl hSc).module)
    (diracBottTarget S hSl hSc).compactsInclusion
    (diracBottTarget S hSl hSc).compactsInclusion_injective
    (diracBottTarget S hSl hSc).exists_compactsInclusion_mul
    (diracBottTarget S hSl hSc).compactsInclusion_equivariant K hK hKc

omit [T2Space G] [SecondCountableTopology G] in
include hDl hDc hμ hmotion hl hcc hq in
theorem exists_diracBottMorphism
    (v : QuasicentralUnit (diracBottTarget S hSl hSc).compacts.alg.action
      (diracBottTarget S hSl hSc).compactsInclusion
      (range fun a => diracBottOperator S hSl hSc τ hc hτ (q a))) :
    ∃ α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction S) 1)
        (diracBottTarget S hSl hSc).compacts.alg.action,
      IsCentralMorphism (diracBottTarget S hSl hSc).compactsInclusion v.unit
        (fun a => diracBottOperator S hSl hSc τ hc hτ (q a)) α := by
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩
  let : CStarAlgebra (diracBottTarget S hSl hSc).module.hilbert.adjointable :=
    Bost.Analytic.HilbertModule.complexAdjointable _
  have : (diracBottTarget S hSl hSc).compacts.alg.action.StronglyContinuous :=
    (diracBottTarget S hSl hSc).compacts.continuous
  exact exists_centralAsymptoticMorphism (diracBottTarget S hSl hSc).compacts.alg.action
    (multiplierAction (diracBottTarget S hSl hSc).module)
    (diracBottTarget S hSl hSc).compactsInclusion
    (diracBottTarget S hSl hSc).compactsInclusion_injective
    (diracBottTarget S hSl hSc).exists_compactsInclusion_mul
    (diracBottTarget S hSl hSc).compactsInclusion_equivariant
    (fun a => diracBottOperator S hSl hSc τ hc hτ (q a))
    (fun a => continuous_multiplierAction_diracBottOperator τ hc hτ D hDl hDc μ hμ hmotion s S
      hSl hSc hl hcc (q a))
    (diracBottLift_mul τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q hq)
    (diracBottLift_add τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q hq)
    (diracBottLift_smul τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q hq)
    (diracBottLift_star τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q hq)
    (hilbertAlgebraAction S)
    (diracBottLift_equivariant τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q hq) v

end Bost.Amenable.HigsonKasparov
