module

public import Bost.KK.Existence.ComplexifyHom
public import Bost.Analytic.HilbertModuleCountableFrame
public import Bost.Analytic.HilbertModuleFrameBlock

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

open Bost.KK.Existence Bost.KK.RealCStar Bost.Statement Filter TopologicalSpace
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (M : HilbertModule 𝕜 B)

local instance frameCoefficientReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance frameCoefficientTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance frameCoefficientStar : StarModule ℝ B := Bost.KK.RealCStar.starModule_real (𝕜 := 𝕜)
local instance frameCoefficientScalarTower : IsScalarTower ℝ B B := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance frameCoefficientComm : SMulCommClass ℝ B B := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance frameCoefficientIsCStar : Fact (IsCStar ℝ B) := ⟨Bost.KK.RealCStar.isCStar_real (Fact.out : IsCStar 𝕜 B)⟩
local instance frameComplexOrder : PartialOrder (Cx B) := CStarAlgebra.spectralOrder _
local instance frameComplexStarOrder : StarOrderedRing (Cx B) := CStarAlgebra.spectralOrderedRing _

local notation "R" => canonicalRealForm (𝕜 := 𝕜) (B := B)
local notation "MR" => RealRestriction.module M
local notation "MC" => complexHilbert M
local notation "D" => M.adjointable
local notation "DC" => HilbertModule.adjointable (MC)
local instance frameDCOrder : PartialOrder DC := CStarAlgebra.spectralOrder _
local instance frameDCStarOrder : StarOrderedRing DC := CStarAlgebra.spectralOrderedRing _


private theorem reComplex_rankOne_self (v : (MC).V) :
    reComplexAdjointable M ((MC).adjointableRankOne v v) =
      M.adjointableRankOne (ComplexModule.reCLM R (MR) v) (ComplexModule.reCLM R (MR) v) +
      M.adjointableRankOne (ComplexModule.imCLM R (MR) v) (ComplexModule.imCLM R (MR) v) := by
  let x := ComplexModule.reCLM R (MR) v
  let y := ComplexModule.imCLM R (MR) v
  let S := RealRestriction.restoreAdjointableHom M
  change S (ComplexModule.reAdjointable R (MR) ((MC).adjointableRankOne v v)) =
    M.adjointableRankOne x x + M.adjointableRankOne y y
  have h : ComplexModule.reAdjointable R (MR) ((MC).adjointableRankOne v v) =
      (MR).adjointableRankOne x x + (MR).adjointableRankOne y y :=
    Subtype.ext (ComplexModule.reOperator_mixedRankOne R (MR) (MR) v v)
  rw [h, map_add]
  exact congrArg₂ (· + ·) (RealRestriction.restore_rankOne M x x) (RealRestriction.restore_rankOne M y y)

private theorem reComplex_frameBlock (v : ℕ → (MC).V) (n : ℕ) :
    reComplexAdjointable M (∑ i ∈ Finset.range n, (MC).adjointableRankOne (v i) (v i)) =
      M.frameBlock (fun i => ComplexModule.reCLM R (MR) (v i))
        (fun i => ComplexModule.imCLM R (MR) (v i)) n := by
  let f : DC →+ D :=
    { toFun := reComplexAdjointable M
      map_zero' := by
        rw [← sub_self (1 : DC), reComplexAdjointable_sub, sub_self]
      map_add' := reComplexAdjointable_add M }
  have hs := map_sum f (fun i : ℕ => (MC).adjointableRankOne (v i) (v i)) (Finset.range n)
  exact hs.trans (Finset.sum_congr rfl (fun i _ => reComplex_rankOne_self M (v i)))

private theorem tendsto_reComplexAdjointable_apply (T : ℕ → DC) (z : M.V)
    (hT : Tendsto (fun n => (T n).val (ComplexModule.realEmbed R (MR) z)) atTop
      (𝓝 (ComplexModule.realEmbed R (MR) z))) :
    Tendsto (fun n => (reComplexAdjointable M (T n)).val z) atTop (𝓝 z) := by
  have hh := ((ComplexModule.reCLM R (MR)).continuous.tendsto
    (ComplexModule.realEmbed R (MR) z)).comp hT
  change Tendsto (fun n => ComplexModule.reCLM R (MR) ((T n).val (ComplexModule.realEmbed R (MR) z)))
    atTop (𝓝 (ComplexModule.reCLM R (MR) (ComplexModule.realEmbed R (MR) z))) at hh
  rw [ComplexModule.re_realEmbed R (MR) z] at hh
  exact hh

theorem exists_realBlockFrame [SeparableSpace M.V] :
    ∃ x y : ℕ → M.V, (∀ n, IsPos (M.frameBlock x y n) ∧ IsPos (1 - M.frameBlock x y n)) ∧
      ∀ z, Tendsto (fun n => (M.frameBlock x y n).val z) atTop (𝓝 z) := by
  let : SeparableSpace (MC).V := (ComplexModule.pairEmbed_surjective R (MR)).denseRange.separableSpace
    (ComplexModule.pairEmbed R (MR)).continuous
  obtain ⟨v, hv, hVs⟩ := (MC).exists_countableStrongFrame
  let V (n : ℕ) := ∑ i ∈ Finset.range n, (MC).adjointableRankOne (v i) (v i)
  let x (i : ℕ) := ComplexModule.reCLM R (MR) (v i)
  let y (i : ℕ) := ComplexModule.imCLM R (MR) (v i)
  have hU (n : ℕ) : reComplexAdjointable M (V n) = M.frameBlock x y n := reComplex_frameBlock M v n
  refine ⟨x, y, fun n => ?_, fun z => ?_⟩
  · have h₀ : 0 ≤ V n := Finset.sum_nonneg fun i _ => (MC).adjointableRankOne_self_nonneg _
    have hp := reComplexAdjointable_pos M (V n) h₀
    have hq := reComplexAdjointable_pos M (1 - V n) (sub_nonneg.mpr (hv n))
    rw [hU n] at hp
    rw [reComplexAdjointable_sub, reComplexAdjointable_one, hU n] at hq
    exact ⟨hp, hq⟩
  · apply (tendsto_reComplexAdjointable_apply M V z (hVs (ComplexModule.realEmbed R (MR) z))).congr
    intro n
    rw [hU n]

end Bost.Analytic.HilbertModule
