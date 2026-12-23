module

public import Bost.Amenable.HigsonKasparovDiracPathBott
public import Bost.Amenable.Asymptotic.CentralLifts

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathLiftsBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
  {G : Type v} [Group G] [TopologicalSpace G] [SeparableSpace H]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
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

include hDl hDc hμ hmotion hl hcc in
theorem diracBottMorphism_eqvGen_lifts
    (q₁ q₂ : HilbertAlgebra H → DiracExtension τ hc hτ)
    (hq₁ : ∀ a, diracQuotient τ hc hτ (q₁ a) = a) (hq₂ : ∀ a, diracQuotient τ hc hτ (q₂ a) = a)
    (w₁ : QuasicentralUnit (diracBottTarget S hSl hSc).compacts.alg.action
      (diracBottTarget S hSl hSc).compactsInclusion
      (range fun a => diracBottOperator S hSl hSc τ hc hτ (q₁ a)))
    (w₂ : QuasicentralUnit (diracBottTarget S hSl hSc).compacts.alg.action
      (diracBottTarget S hSl hSc).compactsInclusion
      (range fun a => diracBottOperator S hSl hSc τ hc hτ (q₂ a)))
    {α β : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction S) 1)
      (diracBottTarget S hSl hSc).compacts.alg.action}
    (h₁ : IsCentralMorphism (diracBottTarget S hSl hSc).compactsInclusion w₁.unit
      (fun a => diracBottOperator S hSl hSc τ hc hτ (q₁ a)) α)
    (h₂ : IsCentralMorphism (diracBottTarget S hSl hSc).compactsInclusion w₂.unit
      (fun a => diracBottOperator S hSl hSc τ hc hτ (q₂ a)) β) :
    Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y)) α β := by
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩
  let : CStarAlgebra (diracBottTarget S hSl hSc).module.hilbert.adjointable :=
    Bost.Analytic.HilbertModule.complexAdjointable _
  have : (diracBottTarget S hSl hSc).compacts.alg.action.StronglyContinuous :=
    (diracBottTarget S hSl hSc).compacts.continuous
  have : SeparableSpace (diracBottTarget S hSl hSc).compacts.alg.carrier :=
    (diracBottTarget S hSl hSc).compacts.admissible.2.2
  exact IsCentralMorphism.eqvGen_of_lifts (multiplierAction (diracBottTarget S hSl hSc).module)
    (diracBottTarget S hSl hSc).compactsInclusion
    (diracBottTarget S hSl hSc).compactsInclusion_injective
    (diracBottTarget S hSl hSc).exists_compactsInclusion_mul
    (diracBottTarget S hSl hSc).compactsInclusion_equivariant
    (fun a => continuous_multiplierAction_diracBottOperator τ hc hτ D hDl hDc μ hμ hmotion s S
      hSl hSc hl hcc (q₁ a))
    (fun a => continuous_multiplierAction_diracBottOperator τ hc hτ D hDl hDc μ hμ hmotion s S
      hSl hSc hl hcc (q₂ a))
    (diracBottLift_mul τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q₁ hq₁)
    (diracBottLift_mul τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q₂ hq₂)
    (diracBottLift_add τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q₁ hq₁)
    (diracBottLift_add τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q₂ hq₂)
    (diracBottLift_smul τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q₁ hq₁)
    (diracBottLift_smul τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q₂ hq₂)
    (diracBottLift_star τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q₁ hq₁)
    (diracBottLift_star τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q₂ hq₂)
    (diracBottLift_equivariant τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q₁ hq₁)
    (diracBottLift_equivariant τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc q₂ hq₂)
    (fun a => diracBottOperator_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc
      (q₁ a) (q₂ a) ((hq₁ a).trans (hq₂ a).symm))
    ((isSeparable_range_diracBottOperator τ hc hτ S hSl hSc q₁).union
      (isSeparable_range_diracBottOperator τ hc hτ S hSl hSc q₂))
    w₁ w₂ h₁ h₂

end Bost.Amenable.HigsonKasparov
