module

public import Bost.Criterion.Universal.L2GeneralTensor
public import Bost.Criterion.Universal.HilbertTensorAction
public import Bost.Criterion.Universal.RegularHilbert
public import Bost.Criterion.Universal.L2Action
public import Bost.Criterion.Universal.ModuleCorner

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap TopologicalSpace
open scoped ENNReal

namespace Bost.Criterion.Universal.L2GeneralTensor

open Analytic Statement KK KK.RealCStar L2Module

universe u
variable {𝕜 : Type} [RCLike 𝕜] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action) (K : PositiveCompacts G)

local instance l2TensorEquivariantCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance l2TensorEquivariantRealB : NormedSpace ℝ X.alg.carrier := NormedSpace.restrictScalars ℝ 𝕜 _
local instance l2TensorEquivariantRealTower : IsScalarTower ℝ 𝕜 X.alg.carrier := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "M" => E.hilbert
local notation "μ" => haarMeasure K
local notation "H" => Lp 𝕜 2 (μ)
local notation "P" => HilbertTensor.pre E.hilbert H
local notation "Q" => l2Pre E.hilbert μ
local notation "HE" => HilbertTensor.equivariant (regularHilbert (𝕜:=𝕜) K) E

set_option backward.isDefEq.respectTransparency false

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] in
theorem scalarRaw_action (g : G) (v : H) (a : (M).V) :
    actionRaw E μ g (scalarRaw M μ a v)=scalarRaw M μ (E.act g a) (scalarShift K g v) := by
  apply Lp.ext
  filter_upwards [actionRaw_ae E μ g (scalarRaw M μ a v),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (scalarRaw_ae M μ a v),
    scalarRaw_ae M μ (E.act g a) (scalarShift K g v),scalarShift_ae K g v] with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,map_smul]

theorem fromTensor_equivariant (g : G) (x : (P).toModule.V) :
    fromTensor M μ ((HE).act g x)=L2Module.actionCLM E μ g (fromTensor M μ x) := by
  refine closure_minimal (s := (Submodule.span 𝕜 (Set.range fun p : H × (M).V =>
    HilbertTensor.tmul M H p.1 p.2) : Set (P).toModule.V)) ?_ (isClosed_eq
      ((fromTensor M μ).continuous.comp ((HE).act g).continuous)
      ((L2Module.actionCLM E μ g).continuous.comp (fromTensor M μ).continuous))
    (HilbertTensor.dense_span_tmul M H x)
  intro y hy
  change fromTensor M μ ((HE).act g y)=L2Module.actionCLM E μ g (fromTensor M μ y)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨⟨v,a⟩,rfl⟩
    change fromTensor M μ ((HE).act g (HilbertTensor.tmul M (regularHilbert (𝕜:=𝕜) K).H v a)) =
      L2Module.actionCLM E μ g (fromTensor M μ (HilbertTensor.tmul M H v a))
    rw [HilbertTensor.act_tmul (regularHilbert (𝕜:=𝕜) K) E g v a]
    change fromTensor M μ (HilbertTensor.tmul M H (scalarShift K g v) (E.act g a)) =
      L2Module.actionCLM E μ g (fromTensor M μ (HilbertTensor.tmul M H v a))
    rw [fromTensor_tmul,fromTensor_tmul,L2Module.actionCLM_embed]
    exact congrArg ((Q).embed) (scalarRaw_action E K g v a).symm
  | zero => simp only [map_zero]
  | add _ _ _ _ hv₁ hv₂ => simp only [map_add,hv₁,hv₂]
  | smul _ _ _ hv => simp only [map_smul,hv]

def fromTensorIso : (P).toModule.V ≃ₗᵢ[𝕜] (Q).toModule.V :=
  LinearIsometryEquiv.ofSurjective { (fromTensor M μ).toLinearMap with norm_map' := fromTensor_norm M μ }
    (fromTensor_surjective M μ)

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] in
theorem fromTensorIso_apply (x : (P).toModule.V) : fromTensorIso E K x=fromTensor M μ x := rfl

def fromTensorEmbedding : ModuleEmbedding (HE) (equiv E μ) where
  map := fromTensor M μ
  adjoint := (fromTensorIso E K).symm.toLinearIsometry.toContinuousLinearMap
  adjoint_inner x y := by
    change (Q).toModule.inner (fromTensor M μ x) y=(P).toModule.inner x ((fromTensorIso E K).symm y)
    rw [← fromTensor_inner]
    exact congrArg ((Q).toModule.inner (fromTensor M μ x)) ((fromTensorIso E K).apply_symm_apply y).symm
  left_inverse x := (fromTensorIso E K).symm_apply_apply x
  equivariant g x := fromTensor_equivariant E K g x

def toTensorEmbedding : ModuleEmbedding (equiv E μ) (HE) where
  map := (fromTensorIso E K).symm.toLinearIsometry.toContinuousLinearMap
  adjoint := fromTensor M μ
  adjoint_inner y x := by
    change (P).toModule.inner ((fromTensorIso E K).symm y) x=(Q).toModule.inner y (fromTensor M μ x)
    rw [← fromTensor_inner M μ ((fromTensorIso E K).symm y) x]
    exact congrArg (fun z => (Q).toModule.inner z (fromTensor M μ x)) ((fromTensorIso E K).apply_symm_apply y)
  left_inverse y := (fromTensorIso E K).apply_symm_apply y
  equivariant g y := by
    apply (fromTensorIso E K).injective
    change (fromTensorIso E K) ((fromTensorIso E K).symm (L2Module.actionCLM E μ g y)) =
      fromTensor M μ ((HE).act g ((fromTensorIso E K).symm y))
    rw [(fromTensorIso E K).apply_symm_apply,fromTensor_equivariant]
    exact congrArg (L2Module.actionCLM E μ g) ((fromTensorIso E K).apply_symm_apply y).symm

end Bost.Criterion.Universal.L2GeneralTensor
