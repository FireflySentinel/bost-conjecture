module

public import Bost.Criterion.Universal.CompactStabilization

@[expose] public noncomputable section

open TensorProduct ContinuousLinearMap CategoryTheory TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Criterion.Universal.CompactStabilization

open KK Statement Analytic KK.RealCStar

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)
  [E.StronglyContinuous] [SeparableSpace E.hilbert.V] (hE : E.hilbert.CountablyGenerated)
  (V : GHilbertSpace 𝕜 G)

local instance naturalCompactCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance naturalCompactCoeffCStar : Fact (IsCStar 𝕜 (compact E)) := ⟨compact_isCStar E⟩


local notation "N" => E.hilbert
local notation "K" => compact E
local notation "L" => compactObj E
local notation "F" => stabilizationModule V L
local notation "M" => EquivariantHilbertModule.hilbert F
local notation "P" => HilbertTensor.hilb E.hilbert V.H
local notation "c" => compactCycle E hE
local notation "I" => KasparovCycle.tensorHilbert c M
local notation "T" => KasparovCycle.generalTensorCreation c M
local notation "U" => moduleEquiv E hE V
local notation "mt" => tmul (𝕜:=𝕜) K V.H
local notation "pt" => HilbertTensor.tmul E.hilbert V.H
local notation "ampV" => amp E hE V

set_option backward.isDefEq.respectTransparency true

theorem amp_tmul_apply (S : (M).adjointable) (v : V.H) (a : K) (y : (N).V) :
    (ampV S).val (pt v (a.val.val y))=U (T (S.val (mt v a)) y) := by
  have h₁ := moduleEquiv_source E hE V v a y
  have h₂ := amp_creation E hE V S (mt v a) y
  have h := (congrArg (ampV S).val h₁.symm).trans h₂
  exact h

omit [E.StronglyContinuous] [SeparableSpace E.hilbert.V] in
theorem eq_of_compact_action_dense {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (x : (N).V) (f g : (N).V → Z) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a : K, f (a.val.val x) = g (a.val.val x)) : f x = g x := by
  exact closure_minimal (s := Set.range fun a : K => a.val.val x)
    (by rintro _ ⟨a,rfl⟩; exact h a) (isClosed_eq hf hg) (compact_action_dense E x)


end Bost.Criterion.Universal.CompactStabilization
