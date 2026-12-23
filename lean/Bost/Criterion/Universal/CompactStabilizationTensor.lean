module

public import Bost.Criterion.Universal.CompactStabilizationBase

@[expose] public noncomputable section
open scoped InnerProductSpace TensorProduct Topology
open ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal.CompactStabilization

open Analytic Statement KK KK.Factorization KK.Uniqueness RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)
  [E.StronglyContinuous] [SeparableSpace E.hilbert.V]
  (hE : E.hilbert.CountablyGenerated) (V : GHilbertSpace 𝕜 G)


local notation "N" => E.hilbert
local notation "K" => compact E
local notation "L" => compactObj E
local instance : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance : Fact (IsCStar 𝕜 K) := ⟨compact_isCStar E⟩

local notation "c" => compactCycle E hE
local notation "F" => stabilizationModule V L
local notation "M" => EquivariantHilbertModule.hilbert F
local notation "I" => KasparovCycle.tensorHilbert c M
local notation "T" => KasparovCycle.generalTensorCreation c M
local notation "P" => HilbertTensor.hilb E.hilbert V.H

omit [E.StronglyContinuous] [SeparableSpace E.hilbert.V] in
theorem compact_scalar_inner (r : 𝕜) (a b : K) (x y : (N).V) :
    (N).inner x ((r • (star a*b)).val.val y) = r • (N).inner (a.val.val x) (b.val.val y) := by
  change (N).inner x (r • ((star a.val).val (b.val.val y))) = _
  rw [(N).inner_smul,(N).isAdjoint_star a.val]

theorem sourceVector_inner (p q : V.H × K × (N).V) :
    (P).inner (targetVector E V p) (targetVector E V q) =
      (I).inner (sourceVector E hE V p) (sourceVector E hE V q) := by
  rcases p with ⟨v,a,x⟩
  rcases q with ⟨w,b,y⟩
  have h₁ := (c).generalTensorCreation_inner M
    (tmul (𝕜 := 𝕜) K V.H v a) (tmul (𝕜 := 𝕜) K V.H w b) x y
  have h₂ := congrArg (fun k : K => (N).inner x ((c).representation k y))
    (inner_tmul (𝕜 := 𝕜) K V.H v w a b)
  have h₃ := HilbertTensor.inner_tmul E.hilbert V.H v w (a.val.val x) (b.val.val y)
  have h₄ := compact_scalar_inner E (inner 𝕜 v w) a b x y
  have h := h₃.trans (h₄.symm.trans (h₂.symm.trans h₁.symm))
  exact h

def moduleEquiv : (I).V ≃ₗᵢ[𝕜] (P).V := by
  have e := spanEquiv I P (sourceVector E hE V) (targetVector E V)
  have hs := sourceVector_dense E hE V
  have ht := targetVector_dense E V
  have hi := sourceVector_inner E hE V
  exact e hs ht hi

theorem moduleEquiv_source (v : V.H) (a : K) (x : (N).V) :
    moduleEquiv E hE V (T (tmul (𝕜 := 𝕜) K V.H v a) x) = HilbertTensor.tmul E.hilbert V.H v (a.val.val x) := by
  have h := spanEquiv_apply I P (sourceVector E hE V) (targetVector E V)
    (sourceVector_dense E hE V) (targetVector_dense E V) (sourceVector_inner E hE V) (v,a,x)
  exact h

theorem moduleEquiv_inner (x y : (I).V) :
    (P).inner (moduleEquiv E hE V x) (moduleEquiv E hE V y) = (I).inner x y := by
  have h := spanEquiv_inner I P (sourceVector E hE V) (targetVector E V)
    (sourceVector_dense E hE V) (targetVector_dense E V) (sourceVector_inner E hE V) x y
  exact h

end Bost.Criterion.Universal.CompactStabilization
