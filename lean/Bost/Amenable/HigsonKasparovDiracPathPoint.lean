module

public import Bost.Amenable.HigsonKasparovDiracPathBott
public import Bost.Amenable.HigsonKasparovDualDiracEndpoints

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

def suspendedPointEvaluation (A : Type*) [NonUnitalCStarAlgebra A] (s : I) :
    Susp 1 C(I, A) →⋆ₙₐ[ℂ] Susp 1 A where
  toFun f := ⟨⟨fun x => f x s, (continuous_eval_const s).comp f.continuous⟩,
    ((continuous_eval_const s).tendsto (0 : C(I, A))).comp f.zero_at_infty'⟩
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

local instance diracPathPointBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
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

omit [CompleteSpace H] [TopologicalSpace G] [SeparableSpace H] [IsTopologicalGroup G] in
include hμl hμc hl hcc in
theorem hilbertAlgebraAction_scaleCocycle_endpoint (g : G) (a : HilbertAlgebra H) :
    hilbertAlgebraAction (scaleCocycle A s.val) g a = hilbertAlgebraAction S g a :=
  hilbertAlgebraAction_congr (scaleCocycle A s.val) S
    ((hμl s g).symm.trans (hl g)) ((hμc s g).symm.trans (hcc g)) a

omit [CompleteSpace H] [SeparableSpace H] in
include hμl hμc hl hcc in
theorem suspendedPointEvaluation_equivariant (g : G) (f : Susp 1 C(I, HilbertAlgebra H)) :
    suspendedPointEvaluation (HilbertAlgebra H) s
        (suspensionAction (homotopyAction A hlinear hcocycle) 1 g f) =
      suspensionAction (hilbertAlgebraAction S) 1 g
        (suspendedPointEvaluation (HilbertAlgebra H) s f) :=
  ZeroAtInftyContinuousMap.ext fun x =>
    hilbertAlgebraAction_scaleCocycle_endpoint D μ A hμl hμc s S hl hcc g (f x s)

def diracEndpointPrecompose
    (β : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction S) 1)
      (diracBottTarget S hSl hSc).compacts.alg.action) :
    AsymptoticMorphism (suspensionAction (homotopyAction A hlinear hcocycle) 1)
      (diracBottTarget S hSl hSc).compacts.alg.action :=
  AsymptoticMorphism.precompose (A := Susp 1 (HilbertAlgebra H))
    (A' := Susp 1 C(I, HilbertAlgebra H))
    (B := (diracBottTarget S hSl hSc).compacts.alg.carrier)
    (α := suspensionAction (hilbertAlgebraAction S) 1)
    (α' := suspensionAction (homotopyAction A hlinear hcocycle) 1)
    (β := (diracBottTarget S hSl hSc).compacts.alg.action) β
    (suspendedPointEvaluation (HilbertAlgebra H) s)
    (suspendedPointEvaluation_equivariant D μ A hlinear hcocycle hμl hμc s S hl hcc)

end Bost.Amenable.HigsonKasparov
