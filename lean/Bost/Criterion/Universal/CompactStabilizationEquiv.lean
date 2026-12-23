module

public import Bost.Criterion.Universal.CompactStabilizationAmp
public import Bost.Criterion.Universal.CompactTensorAmpEquivariance

@[expose] public noncomputable section
open scoped Classical InnerProductSpace TensorProduct Topology
open ContinuousLinearMap TopologicalSpace CategoryTheory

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
local notation "D" => HilbertTensor.equivariant V E
local notation "P" => EquivariantHilbertModule.hilbert D
local notation "U" => moduleEquiv E hE V
local notation "mt" => tmul (𝕜 := 𝕜) K V.H
local notation "pt" => HilbertTensor.tmul E.hilbert V.H
local notation "aM" => amp E hE V
local notation "R" => HilbertModule.adjointableRankOne M


omit [E.StronglyContinuous] [SeparableSpace E.hilbert.V] in
theorem compactTranslate_apply_act (g : G) (a : K) (y : (N).V) :
    (compactTranslate E g a).val.val (E.act g y) = E.act g (a.val.val y) := by
  change E.translateMap g a.val.val (E.act g y) = _
  rw [EquivariantHilbertModule.translateMap_apply,← E.act_mul,inv_mul_cancel,E.act_one]

theorem moduleEquiv_act_pure (g : G) (v : V.H) (a : K) (y : (N).V) :
    U (((c).tensorEquivariant F).act g (T (mt v a) y)) = (D).act g (U (T (mt v a) y)) := by
  have h₁ := (c).tensorEquivariant_creation F g (mt v a) y
  have h₂ := actionCLM_tmul V L g v a
  have h₃ := moduleEquiv_source E hE V (V.U g v) (compactTranslate E g a) (E.act g y)
  have h₄ := moduleEquiv_source E hE V v a y
  have h₅ := HilbertTensor.act_tmul V E g v (a.val.val y)
  have h₆ := compactTranslate_apply_act E g a y
  have h := (congrArg U h₁).trans ((congrArg (fun m : (M).V => U (T m (E.act g y))) h₂).trans
    (h₃.trans ((congrArg (pt (V.U g v)) h₆).trans (h₅.symm.trans (congrArg ((D).act g) h₄).symm))))
  exact h

theorem moduleEquiv_act (g : G) (x : (I).V) :
    U (((c).tensorEquivariant F).act g x) = (D).act g (U x) := by
  let f := (U).toLinearIsometry.toContinuousLinearMap.comp
    (((c).tensorEquivariant F).act g).toLinearIsometry.toContinuousLinearMap
  let q := ((D).act g).toLinearIsometry.toContinuousLinearMap.comp (U).toLinearIsometry.toContinuousLinearMap
  have hgen : ∀ z ∈ Set.range (sourceVector E hE V), f z = q z := by
    rintro _ ⟨⟨v,a,y⟩,rfl⟩
    have h := moduleEquiv_act_pure E hE V g v a y
    exact h
  have h := equal_of_dense_linear_span (sourceVector_dense E hE V) f q hgen x
  exact h

theorem amp_equivariant (g : G) (S : (M).adjointable) :
    aM ((F).translate g S) = (D).translate g (aM S) := by
  have e := transportedAmp_equivariant (𝕜 := 𝕜) (B := K) (C := X.alg.carrier) c F D U
  have hi := moduleEquiv_inner E hE V
  have ha := moduleEquiv_act E hE V
  exact e hi ha g S

end Bost.Criterion.Universal.CompactStabilization
