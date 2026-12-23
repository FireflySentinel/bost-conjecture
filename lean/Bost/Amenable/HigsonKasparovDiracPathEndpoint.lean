module

public import Bost.Amenable.HigsonKasparovDiracPathUnit
public import Bost.Amenable.HigsonKasparovDiracPathPointCentral
public import Bost.Amenable.Asymptotic.FiberCentral
public import Bost.Amenable.Asymptotic.CentralLifts

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathEndpointBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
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
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle) (hμl : ∀ s g, D.linear (μ s g) = A.linear g)
  (hμc : ∀ s g, D.cocycle (μ s g) = s.val • A.cocycle g)
  (s : I) (S : AffineData H G) (hSl : ∀ x, Continuous fun g => S.linear g x)
  (hSc : Continuous S.cocycle) (hl : ∀ g, D.linear (μ s g) = S.linear g)
  (hcc : ∀ g, D.cocycle (μ s g) = S.cocycle g)

omit [T2Space G] [SecondCountableTopology G] in
include hDl hDc hμ hmotion hμl hμc hl hcc in
theorem exists_diracPathEndpoint
    (α : AsymptoticMorphism (suspensionAction (homotopyAction A hlinear hcocycle) 1)
      (diracPathObj D hDl hDc μ hμ).compacts.alg.action)
    (w : QuasicentralUnit (diracPathObj D hDl hDc μ hμ).compacts.alg.action
      (diracPathObj D hDl hDc μ hμ).compactsInclusion
      (range (diracPathSection τ hc hτ D hDl hDc μ hμ)))
    (hα : IsCentralMorphism (diracPathObj D hDl hDc μ hμ).compactsInclusion w.unit
      (diracPathSection τ hc hτ D hDl hDc μ hμ) α) :
    ∃ β : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction S) 1)
        (diracBottTarget S hSl hSc).compacts.alg.action,
      IsDiracMorphism S hSl hSc τ hc hτ β ∧
      Nonempty (Bost.Asymptotic.Homotopy
        ((diracPathFiber D hDl hDc μ hμ s S hSl hSc hl hcc).morphism α)
        (diracEndpointPrecompose D μ A hlinear hcocycle hμl hμc s S hSl hSc hl hcc β)) := by
  let E := diracPathFiber D hDl hDc μ hμ s S hSl hSc hl hcc
  let q := diracEndpointLift τ hc hτ s
  have hq : ∀ a, diracQuotient τ hc hτ (q a) = a := diracQuotient_diracEndpointLift τ hc hτ s
  let v := diracEndpointUnit τ hc hτ D hDl hDc μ hμ s S hSl hSc hl hcc w
  obtain ⟨β, hβ⟩ := exists_diracBottMorphism τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl
    hcc q hq v
  refine ⟨β, ⟨q, hq, v, hβ⟩, ?_⟩
  have hsa (i : Set.Ici (1 : ℝ)) : IsSelfAdjoint (w.unit i) := by
    obtain ⟨b, hb⟩ := w.positive i
    rw [hb]
    exact IsSelfAdjoint.star_mul_self b
  have hβ' := isCentralMorphism_diracEndpointPrecompose D μ A hlinear hcocycle hμl hμc s S hSl
    hSc hl hcc v.unit (fun a => diracBottOperator S hSl hSc τ hc hτ (q a)) β hβ
  have hE := E.isCentralMorphism_compHom w.unit hsa
    (diracPathSection τ hc hτ D hDl hDc μ hμ) α hα
  refine IsCentralMorphism.nonempty_homotopy_of_sub_mem
    (diracBottTarget S hSl hSc).compactsInclusion_injective v rfl hE hβ' fun a => ?_
  have hop : E.operatorHom (diracPathSection τ hc hτ D hDl hDc μ hμ a) =
      diracBottOperator S hSl hSc τ hc hτ (diracPathLift τ hc hτ a s) :=
    operatorHom_diracPathOp τ hc hτ D hDl hDc μ hμ s S hSl hSc hl hcc (diracPathLift τ hc hτ a)
  exact Set.mem_of_eq_of_mem (congrArg
    (fun T : (diracBottTarget S hSl hSc).module.hilbert.adjointable =>
      T - diracBottOperator S hSl hSc τ hc hτ (q (a s))) hop)
    (diracBottOperator_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc
      _ _ ((diracQuotient_diracPathLift τ hc hτ a s).trans (hq (a s)).symm))

end Bost.Amenable.HigsonKasparov
