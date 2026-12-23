module

public import Bost.Amenable.HigsonKasparovDiracPathPoint
public import Bost.Amenable.Asymptotic.CentralUniqueness
public import Bost.Amenable.HigsonKasparovDualDiracEndpoints

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathPointCentralBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {G : Type v} [Group G] [TopologicalSpace G] [SeparableSpace H] [IsTopologicalGroup G]
  {Γ : Type w} [Group Γ]
  (D : AffineData H Γ) (μ : I → G →* Γ)
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle) (hμl : ∀ s g, D.linear (μ s g) = A.linear g)
  (hμc : ∀ s g, D.cocycle (μ s g) = s.val • A.cocycle g)
  (s : I) (S : AffineData H G) (hSl : ∀ x, Continuous fun g => S.linear g x)
  (hSc : Continuous S.cocycle) (hl : ∀ g, D.linear (μ s g) = S.linear g)
  (hcc : ∀ g, D.cocycle (μ s g) = S.cocycle g)

theorem isCentralMorphism_diracEndpointPrecompose
    (u : Set.Ici (1 : ℝ) → (diracBottTarget S hSl hSc).compacts.alg.carrier)
    (r : HilbertAlgebra H → (diracBottTarget S hSl hSc).module.hilbert.adjointable)
    (β : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction S) 1)
      (diracBottTarget S hSl hSc).compacts.alg.action)
    (hβ : IsCentralMorphism (diracBottTarget S hSl hSc).compactsInclusion u r β) :
    IsCentralMorphism (diracBottTarget S hSl hSc).compactsInclusion u (fun a => r (a s))
      (diracEndpointPrecompose D μ A hlinear hcocycle hμl hμc s S hSl hSc hl hcc β) := by
  intro f a
  have he : suspendedPointEvaluation (HilbertAlgebra H) s (scalarCoefficientSection f a) =
      scalarCoefficientSection f (a s) := ZeroAtInftyContinuousMap.ext fun _ => rfl
  refine (hβ f (a s)).congr fun i => ?_
  change _ = (diracBottTarget S hSl hSc).compactsInclusion (β.map i
    (suspendedPointEvaluation (HilbertAlgebra H) s (scalarCoefficientSection f a))) - _
  rw [he]

end Bost.Amenable.HigsonKasparov
