module

public import Bost.Criterion.Universal.CompactStabilityNaturalRank
public import Bost.Criterion.Universal.CompactStabilityNaturalFixed
public import Bost.Criterion.Universal.HilbertTensorScalar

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

local instance mainNaturalCompactCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance mainNaturalCompactCoeffCStar : Fact (IsCStar 𝕜 (compact E)) := ⟨compact_isCStar E⟩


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

section Inclusion

variable (W : GHilbertSpace 𝕜 G) (i : V.H →ₗᵢ[𝕜] W.H) (hi : ∀ g x, i (V.U g x)=W.U g (i x))
local notation "e" => HilbertTensorScalar.tensorEmbedding E V W i hi

theorem compactAmp_tensorRank_naturality (v w : V.H) (a b : K) :
    (e).corner.toHom (compactAmp E hE V (Bost.Criterion.tensorRank V L v w a b)) =
      compactAmp E hE W (Bost.Criterion.tensorRank W L (i v) (i w) a b) := by
  apply Subtype.ext
  apply Subtype.ext
  apply HilbertTensor.ext_tmul
  intro z y
  let ampRank := compactAmp E hE V (Bost.Criterion.tensorRank V L v w a b)
  let z' := i.toContinuousLinearMap.adjoint z
  let y' := inner 𝕜 w z' • a.val.val ((star b).val.val y)
  have h₁ := HilbertTensorScalar.tensorAdjoint_tmul E V W i z y
  have h₂ := compactAmp_tensorRank_action E hE V v w z' a b y
  have h₃ := HilbertTensorScalar.tensorMap_tmul E V W i v y'
  have h₄ := compactAmp_tensorRank_action E hE W (i v) (i w) z a b y
  have hβ : inner 𝕜 w z' = inner 𝕜 (i w) z := by
    change inner 𝕜 w (i.toContinuousLinearMap.adjoint z) = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  have h₅ := congrArg (fun t : 𝕜 => HilbertTensor.tmul N W.H (i v) (t • a.val.val ((star b).val.val y))) hβ
  have hA := congrArg (fun x : (P).V => (e).map (ampRank.val.val x)) h₁
  have hB := congrArg (e).map h₂
  have he := hA.trans (hB.trans (h₃.trans (h₅.trans h₄.symm)))
  exact he

def scalarStabilizedMap : EquivHom (stabilization V L) (stabilization W L) :=
  (equivariantCompactAmp E hE V).comp ((e).corner.comp (equivariantCompactAmpInverse E hE W))

theorem scalarStabilizedMap_isCorner : Bost.Criterion.IsCorner V W L (scalarStabilizedMap E hE V W i hi) := by
  refine ⟨i,hi,fun v w a b => ?_⟩
  have h₁ := compactAmp_tensorRank_naturality E hE V W i hi v w a b
  have h₂ := Function.leftInverse_invFun (compactAmp_isometry E hE W).injective
    (Bost.Criterion.tensorRank W L (i v) (i w) a b)
  have he := (congrArg (Function.invFun (compactAmp E hE W)) h₁).trans h₂
  exact he

end Inclusion

end Bost.Criterion.Universal.CompactStabilization
