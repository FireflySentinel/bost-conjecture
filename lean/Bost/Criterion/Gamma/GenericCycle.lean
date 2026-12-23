module

public import Bost.Criterion.Gamma.LiftEquivariant
public import Bost.KK.Descent.Factorization.CompactRepresentation
public import Bost.KK.External.TensorObject
public import Bost.Criterion.Haar.Objects
public import Bost.KK.Category

@[expose] public noncomputable section

open TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement KK KK.External Criterion.Haar

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
  (Y : CocompactSubspace G S) (Q : Obj.{max u v} ℂ G)
  (D : Obj.{max u v} ℂ G)
  (M : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier) (act : G → M.V ≃ₗᵢ[ℂ] M.V)
  (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g*h) x = act g (act h x))
  (act_right : ∀ g x b, act g (M.right b x) = M.right (D.alg.action g b) (act g x))
  (act_inner : ∀ g x y, M.inner (act g x) (act g y) = D.alg.action g (M.inner x y))
  (act_cont : ∀ x, Continuous fun g => act g x)
  (hM : M.CountablyGenerated)
  (ρ : C₀(Y,ℂ) →⋆ₙₐ[ℂ] M.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
  (hc : ∀ f x, ρ f * π x = π x * ρ f)
  (hQ : ∀ (g : G) x, Q.alg.action g x = x)
  (he : ∀ (g : G) (f : C₀(Y,ℂ)) x S, act g ((ρ f * π x).val (act g⁻¹ S)) =
    (ρ (Analytic.translateZeroAtInfty g f) * π x).val S)
  (hK : ∀ f x, (ρ f * π x).val ∈ M.compactOperators)

def genericModule : EquivariantHilbertModule.{max u v} D.alg.action where
  hilbert := M
  act := act
  act_one := act_one
  act_mul := act_mul
  act_right := act_right
  act_inner := act_inner

local instance genericCycleFact : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩

def genericCycle : ((spaceObj ℂ Y).tensor Q).Cycle D := by
  letI E := genericModule D M act act_one act_mul act_right act_inner
  letI : E.StronglyContinuous := ⟨act_cont⟩
  refine Factorization.compactRepContinuous (α := ((spaceObj ℂ Y).tensor Q).alg.action) (β := D.alg.action)
    E hM (moduleLift M ρ π hc) (fun z => NonUnitalStarAlgHom.norm_apply_le _ z)
    (fun g z => Subtype.ext ?_) (fun z => ?_)
  · have : (Analytic.zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ)).PreservesStar :=
      Statement.functionAlgebra_preservesStar Y
    exact moduleLift_equivariant M ρ π hc
      (Analytic.zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ))
      Q.alg.action hQ g (E.translateMap g) (fun f x => ContinuousLinearMap.ext (he g f x)) z
  · have hcl : IsClosed (M.compactOperators : Set (M.V →L[ℂ] M.V)) :=
      Submodule.isClosed_topologicalClosure _
    exact moduleLift_compact M ρ π hc M.compactOperators hcl hK z

def genericClass : (spaceObj ℂ Y).tensor Q ⟶ D :=
  cls (genericCycle Y Q D M act act_one act_mul act_right act_inner act_cont hM ρ π hc hQ he hK)

end Bost.Criterion.Gamma.Regular
