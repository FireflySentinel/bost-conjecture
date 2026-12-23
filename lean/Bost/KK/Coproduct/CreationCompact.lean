module

public import Bost.KK.Coproduct.CreationDense

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (z : (obj X).Cycle Y)


local notation "R" => GAlgebra.carrier (Obj.alg (obj X))

local notation "M" => carriers (pieces z)
local notation "H" => moduleSum M
local notation "P" => pre M (Fact.out : IsCStar 𝕜 Y.alg.carrier)
local notation "N" => EquivariantHilbertModule.hilbert
    (KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle z))

local notation "W" => equivariant (modules (pieces z))

variable (kz : ‖z.operator‖ ≤ 1)
local notation "T" => op (pieces z) zero_le_one (fun _ => kz)

theorem creation_connection (a : R) :
    (creation z a).comp (T).val - z.operator.val.comp (creation z a) ∈
      (H).mixedCompactOperators N := by
  let L : R →ₗ[𝕜] ((H).V →L[𝕜] (N).V) :=
    (((ContinuousLinearMap.compL 𝕜 (H).V (H).V (N).V).flip (T).val).comp
      (creation z) - ((ContinuousLinearMap.compL 𝕜 (H).V (N).V (N).V)
        z.operator.val).comp (creation z)).toLinearMap
  have hL : Continuous L := ContinuousLinearMap.continuous _
  have hc : IsClosed ((H).mixedCompactOperators N : Set ((H).V →L[𝕜] (N).V)) :=
    Submodule.isClosed_topologicalClosure _
  apply single_induction (X := X) (Q := fun b => L b ∈ (H).mixedCompactOperators N)
    (hc.preimage hL) _ _ _ a
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro b c hb hc'
    rw [map_add]
    exact Submodule.add_mem _ hb hc'
  · intro i b
    let u := (ιHom X i).toHom b
    let K := z.operator.val * z.representation u - z.representation u * z.operator.val
    have h : (-K).comp (proj M i) ∈ (H).mixedCompactOperators N :=
      (H).compact_comp_mem_mixedCompact N (proj M i) (inj M i) (project_inj_inner (pieces z) i)
        ((N).compactOperators.neg_mem (z.compact_commutator u))
    suffices heq : L u = (-K).comp (proj M i) by rw [show (ιHom X i).toHom b = u from rfl, heq]; exact h
    change (creation z ((ιHom X i).toHom b)).comp (T).val -
      z.operator.val.comp (creation z ((ιHom X i).toHom b)) = _
    rw [creation_insert]
    apply ContinuousLinearMap.ext
    intro x
    change z.representation u (proj M i ((T).val x)) -
      z.operator.val (z.representation u (proj M i x)) = (-K) (proj M i x)
    erw [proj_operator, show -K = z.representation u * z.operator.val -
      z.operator.val * z.representation u from neg_sub _ _]
    rfl

end Bost.KK.Coproduct
