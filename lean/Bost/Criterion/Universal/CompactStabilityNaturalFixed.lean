module

public import Bost.Criterion.Universal.CompactStabilityNaturalCore
public import Bost.Criterion.Universal.HilbertTensorCorner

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

local instance fixedNaturalCompactCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance fixedNaturalCompactCoeffCStar : Fact (IsCStar 𝕜 (compact E)) := ⟨compact_isCStar E⟩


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

variable (hV : ∀ g, V.U g V.unit=V.unit)

theorem compactAmp_fixed_action (a : K) (z : V.H) (y : (N).V) :
    (compactAmp E hE V ((Bost.Criterion.stabilizationCorner V L hV).toHom a)).val.val (pt z y)=
      pt V.unit (inner 𝕜 V.unit z • a.val.val y) := by
  let S := (Bost.Criterion.stabilizationCorner V L hV).toHom a
  change (ampV S.val).val (pt z y)=_
  have hc₁ : Continuous fun y : (N).V => (ampV S.val).val (pt z y) :=
    (ampV S.val).val.continuous.comp (pt z).continuous
  have hc₂ : Continuous fun y : (N).V => pt V.unit (inner 𝕜 V.unit z • a.val.val y) :=
    (pt V.unit).continuous.comp (continuous_const.smul a.val.val.continuous)
  refine eq_of_compact_action_dense (Z := (P).V) E y _ _ hc₁ hc₂ ?_
  intro d
  change (ampV S.val).val (pt z (d.val.val y))=pt V.unit (inner 𝕜 V.unit z • a.val.val (d.val.val y))
  let e := a*(inner 𝕜 V.unit z • d)
  have h : S.val.val (mt z d)=mt V.unit e := by
    have h₀ := annihilate_tmul V L z d
    have hh := congrArg (fun b : K => create V L (a*b)) h₀
    exact hh
  have h₁ := amp_tmul_apply E hE V S.val z d y
  have h₂ := congrArg (fun x => U (T x y)) h
  have h₃ := moduleEquiv_source E hE V V.unit e y
  have h₄ : e.val.val y = inner 𝕜 V.unit z • a.val.val (d.val.val y) := by
    change a.val.val (inner 𝕜 V.unit z • d.val.val y)=_
    rw [map_smul]
  have he := h₁.trans (h₂.trans (h₃.trans (congrArg (pt V.unit) h₄)))
  exact he

theorem compactAmp_scalarCorner :
    (Bost.Criterion.stabilizationCorner V L hV).comp (equivariantCompactAmp E hE V) =
      (HilbertTensor.scalarEmbedding E V V.unit V.norm_unit hV).corner := by
  apply EquivHom.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  apply HilbertTensor.ext_tmul
  intro z y
  have h₁ := compactAmp_fixed_action E hE V hV a z y
  have h₂ := HilbertTensor.annihilate_tmul E V V.unit V.norm_unit z y
  have h₃ := (congrArg a.val.val h₂).trans (map_smul a.val.val (inner 𝕜 V.unit z) y)
  have he := h₁.trans (congrArg (pt V.unit) h₃).symm
  exact he


end Bost.Criterion.Universal.CompactStabilization
