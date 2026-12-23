module

public import Bost.Criterion.Universal.L2Action
public import Bost.Criterion.Universal.L2AdjointFamily

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap TopologicalSpace
open scoped ENNReal

namespace Bost.Criterion.Universal.L2Module

open Analytic Statement KK.RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] {G : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [PseudoMetrizableSpace G] {β : IsometricAction 𝕜 G B} (E N : EquivariantHilbertModule β)
  [E.StronglyContinuous] [N.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]

local instance l2EmbeddingRealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance l2EmbeddingRealTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "M" => E.hilbert
local notation "Q" => N.hilbert
local notation "U" => l2Pre E.hilbert μ
local notation "V" => l2Pre N.hilbert μ

set_option backward.isDefEq.respectTransparency false

section Conjugate
variable (A : E.hilbert.V →L[𝕜] N.hilbert.V)

def translated (L : (M).V →L[𝕜] (Q).V) (g : G) : (M).V →L[𝕜] (Q).V :=
  (N.act g).toLinearIsometry.toContinuousLinearMap.comp
    (L.comp (E.act g⁻¹).toLinearIsometry.toContinuousLinearMap)

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [PseudoMetrizableSpace G] [E.StronglyContinuous] [N.StronglyContinuous] in
@[simp] theorem translated_apply (g : G) (x : (M).V) :
    translated E N A g x=N.act g (A (E.act g⁻¹ x)) := rfl

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] [PseudoMetrizableSpace G] in
theorem translated_continuous : Continuous fun z : G × (M).V => translated E N A z.1 z.2 :=
  N.continuous_act.comp (continuous_fst.prodMk (A.continuous.comp
    (E.continuous_act.comp (continuous_fst.inv.prodMk continuous_snd))))

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [PseudoMetrizableSpace G] [E.StronglyContinuous] [N.StronglyContinuous] in
theorem translated_equivariant (g t : G) (x : (M).V) :
    translated E N A t (E.act g x)=N.act g (translated E N A (g⁻¹*t) x) := by
  rw [translated_apply,translated_apply,← N.act_mul,← E.act_mul,mul_inv_rev,inv_inv, mul_inv_cancel_left]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [PseudoMetrizableSpace G] [E.StronglyContinuous] [N.StronglyContinuous] in
theorem translated_norm_le (hA : ‖A‖≤1) (g : G) : ‖translated E N A g‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [translated_apply,(N.act g).norm_map,one_mul]
  exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq (by rw [one_mul,(E.act g⁻¹).norm_map]))

end Conjugate

variable (A : E.hilbert.V →L[𝕜] N.hilbert.V) (S : N.hilbert.V →L[𝕜] E.hilbert.V)
  (ha : ∀ (x : E.hilbert.V) (y : N.hilbert.V), N.hilbert.inner (A x) y=E.hilbert.inner x (S y))
  (hi : Function.LeftInverse S A)

include ha hi in
omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [PseudoMetrizableSpace G] [E.StronglyContinuous] [N.StronglyContinuous] in
theorem embedding_norm_le : ‖A‖≤1 ∧ ‖S‖≤1 := by
  have hn (x : (M).V) : ‖A x‖=‖x‖ := by
    have h := congrArg norm (ha x (A x))
    rw [(Q).inner_norm,hi x,(M).inner_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [hn,one_mul]),?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  have h : ‖S y‖*‖S y‖ ≤ ‖S y‖*‖y‖ := by
    have h := (Q).inner_bound (A (S y)) y
    rw [ha,hn,(M).inner_norm,pow_two] at h
    exact h
  rw [one_mul]
  rcases eq_or_lt_of_le (norm_nonneg (S y)) with h₀ | hp
  · rw [← h₀]; positivity
  · exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_comm] using h)

include ha in
omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [PseudoMetrizableSpace G] [E.StronglyContinuous] [N.StronglyContinuous] in
theorem translated_adjoint (g : G) (x : (M).V) (y : (Q).V) :
    (Q).inner (translated E N A g x) y=(M).inner x (translated N E S g y) := by
  simp only [translated_apply]
  calc
    _ = β g ((Q).inner (A (E.act g⁻¹ x)) (N.act g⁻¹ y)) := by rw [← N.act_inner,N.act_inv]
    _ = β g ((M).inner (E.act g⁻¹ x) (S (N.act g⁻¹ y))) := congrArg (β g) (ha _ _)
    _ = _ := by rw [← E.act_inner,E.act_inv]

include hi in
omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [PseudoMetrizableSpace G] [E.StronglyContinuous] [N.StronglyContinuous] in
theorem translated_inverse (g : G) : Function.LeftInverse (translated N E S g) (translated E N A g) := by
  intro x
  simp only [translated_apply,show N.act g⁻¹ (N.act g (A (E.act g⁻¹ x)))=A (E.act g⁻¹ x) by
    rw [← N.act_mul,inv_mul_cancel,N.act_one]]
  rw [hi (E.act g⁻¹ x),E.act_inv]

local notation "hA" => translated_norm_le E N A (And.left (embedding_norm_le E N A S ha hi))
local notation "hS" => translated_norm_le N E S (And.right (embedding_norm_le E N A S ha hi))
local notation "ta" => translated E N A
local notation "ts" => translated N E S
local notation "ca" => translated_continuous E N A
local notation "cs" => translated_continuous N E S

def regularized : (U).toModule.V →L[𝕜] (V).toModule.V :=
  familyExtended M Q μ ta ca hA (familyIsometry_pair_bound M Q ta ts (translated_adjoint E N A S ha) (translated_inverse E N A S hi))

def regularizedAdjoint : (V).toModule.V →L[𝕜] (U).toModule.V :=
  familyExtended Q M μ ts cs hS (familyAdjoint_pair_bound M Q ta ts (translated_adjoint E N A S ha) (translated_inverse E N A S hi))

omit [μ.IsMulLeftInvariant] [T2Space G] in
theorem regularized_adjoint (x : (U).toModule.V) (y : (V).toModule.V) :
    (V).toModule.inner (regularized E N μ A S ha hi x) y=(U).toModule.inner x (regularizedAdjoint E N μ A S ha hi y) :=
  familyExtended_adjoint M Q μ ta ca hA ts cs hS (translated_adjoint E N A S ha) _ _ x y

omit [μ.IsMulLeftInvariant] [T2Space G] in
theorem regularized_inverse : Function.LeftInverse (regularizedAdjoint E N μ A S ha hi) (regularized E N μ A S ha hi) :=
  familyExtended_inverse M Q μ ta ca hA ts cs hS (translated_inverse E N A S hi) _ _

omit [T2Space G] in
theorem regularized_equivariant (g : G) (x : (U).toModule.V) :
    regularized E N μ A S ha hi (actionCLM E μ g x)=actionCLM N μ g (regularized E N μ A S ha hi x) := by
  refine isClosed_property (U).denseRange_embed (isClosed_eq
    ((regularized E N μ A S ha hi).continuous.comp (actionCLM E μ g).continuous)
    ((actionCLM N μ g).continuous.comp (regularized E N μ A S ha hi).continuous)) (fun z => ?_) x
  change regularized E N μ A S ha hi (actionCLM E μ g ((U).embed z)) =
    actionCLM N μ g (regularized E N μ A S ha hi ((U).embed z))
  unfold regularized
  rw [actionCLM_embed,familyExtended_embed,familyExtended_embed,actionCLM_embed]
  apply congrArg ((V).embed)
  apply Lp.ext
  filter_upwards [family_ae M Q μ ta ca hA (actionRaw E μ g z),
    actionRaw_ae N μ g (family M Q μ ta ca hA z),
    actionRaw_ae E μ g z,
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (family_ae M Q μ ta ca hA z)]
    with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,translated_equivariant]

end Bost.Criterion.Universal.L2Module
