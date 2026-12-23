module

public import Bost.KK.Orbit.Action
public import Bost.KK.Orbit.Object
public import Bost.KK.Coproduct.Rotation

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Filter

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
  (T : Type) [TopologicalSpace T] [DiscreteTopology T] [Countable T]
  [MulAction G T] [ContinuousSMul G T] (X : Obj.{u} 𝕜 G)

variable [Fact (IsCStar 𝕜 X.alg.carrier)]

local notation "A" => GAlgebra.carrier (Obj.alg X)
local notation "C" => C₀(T, A)
local notation "D" => selfEquivariantModule X.alg.action
local notation "M" => fun _ : T => EquivariantHilbertModule.hilbert D
local notation "H" => Coproduct.moduleSum M
local notation "W" => onSum T D

open Coproduct

abbrev identities (_ : T) : X.Cycle X := selfHomCycle (EquivHom.id X)

def rep : (obj T X).alg.carrier →ₙₐ[𝕜] ((H).V →L[𝕜] (H).V) :=
  (representation (identities T X)).comp (asSum T X).toNonUnitalAlgHom

theorem rep_inj (f : C) (i : T) (x : A) :
    rep T X f (inj M i x) = inj M i (f i * x) :=
  representation_inj (identities T X) (asSum T X f) i x

theorem rep_star (f : C) : (H).IsAdjoint (rep T X f) (rep T X (star f)) := by
  have h := representation_star (identities T X) (asSum T X f)
  erw [← map_star (asSum T X) f] at h
  exact h

theorem rep_bound (f : C) : ‖rep T X f‖ ≤ ‖f‖ :=
  (representation_bound (identities T X) (asSum T X f)).trans (asSum_norm T X f)

theorem rep_compact (f : C) : rep T X f ∈ (H).compactOperators := by
  apply compact_of_components (identities T X) (representation (identities T X))
    (continuous_rep (identities T X)) (fun _ => selfLeft) (fun _ => map_zero _)
    _ (representation_inj (identities T X)) (asSum T X f)
  intro i a
  exact selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a)

theorem rep_equivariant (g : G) (f : C) :
    (W).translateMap g (rep T X f) = rep T X (diagonalC0Action X.alg.action g f) := by
  apply Coproduct.ext M
  intro i x
  let a : A := x
  change (W).act g (rep T X f ((W).act g⁻¹ (inj M i a))) =
    rep T X (diagonalC0Action X.alg.action g f) (inj M i a)
  have h₁ : (W).act g⁻¹ (inj M i a) = inj M (g⁻¹ • i) (X.alg.action g⁻¹ a) :=
    Orbit.act_inj T D g⁻¹ i a
  rw [h₁, rep_inj, rep_inj, diagonalC0Action_apply]
  have h₂ : ∀ j b, (W).act g (inj M j b) = inj M (g • j) (X.alg.action g b) :=
    fun j b => Orbit.act_inj T D g j b
  rw [h₂, smul_inv_smul, map_mul, ← IsometricAction.mul_apply, mul_inv_cancel,
    IsometricAction.one_apply]

end Bost.KK.Orbit
