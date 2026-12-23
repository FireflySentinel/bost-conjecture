module

public import Bost.Amenable.HigsonKasparovDiracPathComposite
public import Bost.Amenable.HigsonKasparovDiracPathEndpoint
public import Bost.Amenable.HigsonKasparovDiracPathUnique
public import Bost.Amenable.HigsonKasparovDiracPathDual
public import Bost.Amenable.Asymptotic.FiberComposite
public import Bost.Amenable.HigsonKasparovDiracDualCompare

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathCompositeEndBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

variable {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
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

include hDl hDc hμ hmotion hμl hμc in
theorem exists_diracPathComposite_endpoint
    (β : AsymptoticMorphism
      (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
      (suspensionAction (homotopyAction A hlinear hcocycle) 1))
    (hβ : ∀ (f : Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)), ∀ ε > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ x, ‖β.map t f x - ContinuousMap.const I
        (dualDiracMorphism H t (pullHom (downSections (f x))))‖ < ε)
    (α : AsymptoticMorphism (suspensionAction (homotopyAction A hlinear hcocycle) 1)
      (diracPathObj D hDl hDc μ hμ).compacts.alg.action)
    (w : QuasicentralUnit (diracPathObj D hDl hDc μ hμ).compacts.alg.action
      (diracPathObj D hDl hDc μ hμ).compactsInclusion
      (range (diracPathSection τ hc hτ D hDl hDc μ hμ)))
    (hα : IsCentralMorphism (diracPathObj D hDl hDc μ hμ).compactsInclusion w.unit
      (diracPathSection τ hc hτ D hDl hDc μ hμ) α)
    (s : I) (S : AffineData H G) (hSl : ∀ x, Continuous fun g => S.linear g x)
    (hSc : Continuous S.cocycle) (hl : ∀ g, D.linear (μ s g) = S.linear g)
    (hcc : ∀ g, D.cocycle (μ s g) = S.cocycle g)
    (αS : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction S) 1)
      (diracBottTarget S hSl hSc).compacts.alg.action)
    (hαS : IsDiracMorphism S hSl hSc τ hc hτ αS)
    (βS : AsymptoticMorphism
      (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
      (suspensionAction (hilbertAlgebraAction S) 1))
    (hβS : IsSuspendedDualDirac S βS)
    (d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)) (hd : DenseRange d) :
    ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧
      ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ), Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ (χ : AsymptoticMorphism
          (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
          (diracBottTarget S hSl hSc).compacts.alg.action)
        (χ' : AsymptoticMorphism
          (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
          (diracPathObj D hDl hDc μ hμ).compacts.alg.action),
        (∀ x : StarExpr, Tendsto (fun t =>
          χ.map t (x.eval d) - αS.map (r t) (βS.map t (x.eval d))) atTop (𝓝 0)) →
        (∀ x : StarExpr, Tendsto (fun t =>
          χ'.map t (x.eval d) - α.map (r t) (β.map t (x.eval d))) atTop (𝓝 0)) →
          Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y)) χ
            ((diracPathFiber D hDl hDc μ hμ s S hSl hSc hl hcc).morphism χ') := by
  obtain ⟨γ, hγ, ⟨hom⟩⟩ := exists_diracPathEndpoint τ hc hτ D hDl hDc μ hμ hmotion A hlinear
    hcocycle hμl hμc s S hSl hSc hl hcc α w hα
  exact diracPathComposite_transfer τ hc hτ D hDl hDc μ hμ hmotion A hlinear hcocycle hμl hμc
    β hβ α s S hSl hSc hl hcc αS hαS βS hβS d hd γ hγ hom

end Bost.Amenable.HigsonKasparov
