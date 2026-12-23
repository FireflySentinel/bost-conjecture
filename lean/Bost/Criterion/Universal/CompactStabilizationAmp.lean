module

public import Bost.Criterion.Universal.CompactStabilizationTensor
public import Bost.Criterion.Universal.CompactTensorAmplification
public import Bost.Criterion.Universal.CompactTensorRank
public import Bost.KK.RealCStar.IsometricHom

@[expose] public noncomputable section
open scoped Classical InnerProductSpace TensorProduct Topology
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
local notation "U" => moduleEquiv E hE V
local notation "mt" => tmul (𝕜 := 𝕜) K V.H
local notation "pt" => HilbertTensor.tmul E.hilbert V.H

omit [E.StronglyContinuous] [SeparableSpace E.hilbert.V] in
theorem compactValue_injective : Function.Injective (fun a : K => a.val.val) := by
  intro a b h
  exact Subtype.ext (Subtype.ext h)

def amp : (M).adjointable →⋆ₙₐ[𝕜] (P).adjointable := by
  have e := transportedAmp (𝕜 := 𝕜) (B := K) (C := X.alg.carrier) c M P U
  have hi := moduleEquiv_inner E hE V
  exact e hi

local notation "aM" => amp E hE V

theorem amp_creation (S : (M).adjointable) (m : (M).V) (y : (N).V) :
    (aM S).val (U (T m y)) = U (T (S.val m) y) := by
  have e := transportedAmp_creation (𝕜 := 𝕜) (B := K) (C := X.alg.carrier) c M P U
  have hi := moduleEquiv_inner E hE V
  exact e hi S m y

theorem amp_injective : Function.Injective aM := by
  have e := transportedAmp_injective (𝕜 := 𝕜) (B := K) (C := X.alg.carrier) c M P U
  have hi := moduleEquiv_inner E hE V
  have hf := compactValue_injective E
  exact e hi hf

theorem amp_norm_eq (S : (M).adjointable) : ‖aM S‖ = ‖S‖ := by
  have e := transportedAmp_norm_eq (𝕜 := 𝕜) (B := K) (C := X.alg.carrier) c M P U
  have hi := moduleEquiv_inner E hE V
  have hf := compactValue_injective E
  exact e hi hf S

def ampCLM : (M).adjointable →L[𝕜] (P).adjointable := by
  have e := transportedAmpCLM (𝕜 := 𝕜) (B := K) (C := X.alg.carrier) c M P U
  have hi := moduleEquiv_inner E hE V
  have hf := compactValue_injective E
  exact e hi hf

omit [E.StronglyContinuous] [SeparableSpace E.hilbert.V] in
theorem external_ext {S R : (P).V →L[𝕜] (P).V}
    (h : ∀ v (a : K) y, S (pt v (a.val.val y)) = R (pt v (a.val.val y))) : S=R := by
  apply HilbertTensor.ext_tmul
  intro v y
  apply closure_minimal (fun _ hz => by
    obtain ⟨a,rfl⟩ := hz
    exact h v a y)
    (isClosed_eq (S.continuous.comp (pt v).continuous) ((R).continuous.comp (pt v).continuous))
    (compact_action_dense E y)

theorem amp_rankOne_pure (v w : V.H) (a : K) (x y : (N).V) :
    aM ((M).adjointableRankOne (mt v a) (mt w (compactRankOne E x y))) =
      (P).adjointableRankOne (pt v (a.val.val y)) (pt w x) := by
  apply Subtype.ext
  apply external_ext E V
  intro z b e
  let S := (M).adjointableRankOne (mt v a) (mt w (compactRankOne E x y))
  let d := a * (inner 𝕜 w z • (star (compactRankOne E x y)*b))
  have hs := moduleEquiv_source E hE V z b e
  have ht := amp_creation E hE V S (mt z b) e
  have hm : S.val (mt z b) = mt v d := by
    have h := scalar_rankOne_tmul (𝕜 := 𝕜) (B := K) v w z a (compactRankOne E x y) b
    exact h
  have hl : (aM S).val (pt z (b.val.val e)) = pt v (d.val.val e) :=
    (congrArg (aM S).val hs.symm).trans (ht.trans
      ((congrArg (fun m : (M).V => U (T m e)) hm).trans (moduleEquiv_source E hE V v d e)))
  have hr := HilbertTensor.rankOne_tmul E.hilbert v w z (a.val.val y) x (b.val.val e)
  have hb : (star (compactRankOne E x y)).val.val = (N).rankOne y x :=
    ((N).isAdjoint_star ((N).adjointableRankOne x y)).unique ((N).isAdjoint_rankOne x y)
  have hd : d.val.val e = (N).right (inner 𝕜 w z • (N).inner x (b.val.val e)) (a.val.val y) := by
    change a.val.val (inner 𝕜 w z • ((star (compactRankOne E x y)).val.val (b.val.val e))) = _
    rw [hb,(N).rankOne_apply,map_smul,map_smul,smul_apply,((N).isAdjoint_star a.val).rightLinear]
  exact hl.trans ((congrArg (pt v) hd).trans hr.symm)

end Bost.Criterion.Universal.CompactStabilization
