module

public import Bost.Criterion.Universal.CompactStabilityNaturalCore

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

local instance rankNaturalCompactCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance rankNaturalCompactCoeffCStar : Fact (IsCStar 𝕜 (compact E)) := ⟨compact_isCStar E⟩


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

theorem compactAmp_tensorRank_action (v w z : V.H) (a b : K) (y : (N).V) :
    (compactAmp E hE V (Bost.Criterion.tensorRank V L v w a b)).val.val (pt z y)=
      pt v (inner 𝕜 w z • (a.val.val ((star b).val.val y))) := by
  let S := (M).adjointableRankOne (mt v a) (mt w b)
  change (ampV S).val (pt z y)=_
  have hc₁ : Continuous fun y : (N).V => (ampV S).val (pt z y) := (ampV S).val.continuous.comp (pt z).continuous
  have hc₂ : Continuous fun y : (N).V => pt v (inner 𝕜 w z • (a.val.val ((star b).val.val y))) :=
    (pt v).continuous.comp (continuous_const.smul (a.val.val.continuous.comp (star b).val.val.continuous))
  refine eq_of_compact_action_dense (Z := (P).V) E y _ _ hc₁ hc₂ ?_
  intro d
  change (ampV S).val (pt z (d.val.val y))=pt v (inner 𝕜 w z • (a.val.val ((star b).val.val (d.val.val y))))
  let e := a*(inner 𝕜 w z • (star b*d))
  have h : S.val (mt z d)=mt v e := by
    have hh := scalar_rankOne_tmul (𝕜 := 𝕜) (B := K) v w z a b d
    exact hh
  have h₁ := amp_tmul_apply E hE V S z d y
  have h₂ := congrArg (fun x => U (T x y)) h
  have h₃ := moduleEquiv_source E hE V v e y
  have h₄ : e.val.val y = inner 𝕜 w z • a.val.val ((star b).val.val (d.val.val y)) := by
    change a.val.val (inner 𝕜 w z • (star b).val.val (d.val.val y))=_
    rw [map_smul]
  have he := h₁.trans (h₂.trans (h₃.trans (congrArg (pt v) h₄)))
  exact he


end Bost.Criterion.Universal.CompactStabilization
