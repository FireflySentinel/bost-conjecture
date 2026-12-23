module

public import Bost.LocallyCompact.KasparovPushAmplify

@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter
open scoped Classical

namespace Bost.Analytic.CoefficientIdeal

open KK Statement

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]
  {B C : Type u}
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C]
  [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (f : B →⋆ₙₐ[𝕜] C)

variable [SeparableSpace B] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [γ.PreservesStar]
  (he : ∀ g b, f (β g b) = γ g (f b))
  {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} (c : KasparovCycle.{u} α β)

open KK.Uniqueness
local notation "J" => cycle f he
local notation "amp" => KasparovCycle.tensorAmpHom (cycle f he) c.E.hilbert
local notation "M" => c.E.hilbert
local notation "N" => KasparovCycle.tensorHilbert (cycle f he) c.E.hilbert
local notation "Et" => KasparovCycle.tensorEquivariant (cycle f he) c.E

def push : KasparovCycle α γ where
  E := Et
  countablyGenerated := (J).tensor_countablyGenerated (M) c.countablyGenerated
  grading := (amp) c.grading
  grading_star := by rw [← map_star,c.grading_star]
  grading_square := by rw [← map_mul,c.grading_square,map_one]
  grading_equivariant g := by rw [(J).tensorAmp_translate c g,c.grading_equivariant]
  representation := (J).tensorRepresentation c
  representation_star := (J).tensorRepresentation_star c
  representation_bound := (J).tensorRepresentation_bound c
  representation_even a := by
    have h : c.grading * repAdj c a = repAdj c a * c.grading := Subtype.ext (c.representation_even a)
    have h' := congrArg (amp) h
    rw [map_mul,map_mul] at h'
    exact congrArg Subtype.val h'
  representation_equivariant := (J).tensorRepresentation_equivariant c
  operator := (amp) c.operator
  operator_odd := by rw [← map_mul,← map_mul,c.operator_odd,map_neg]
  compact_commutator a := by
    have h := amp_compact f he (M) (c.operator * repAdj c a - repAdj c a * c.operator)
      (c.compact_commutator a)
    rw [map_sub,map_mul,map_mul] at h
    exact h
  compact_square a := by
    have h := amp_compact f he (M) ((c.operator * c.operator - 1) * repAdj c a)
      (c.compact_square a)
    rw [map_mul,map_sub,map_mul,map_one] at h
    exact h
  compact_adjoint a := by
    have h := amp_compact f he (M) ((c.operator - star c.operator) * repAdj c a)
      (c.compact_adjoint a)
    rw [map_mul,map_sub,map_star] at h
    exact h
  compact_equivariance g a := by
    have h := amp_compact f he (M) ((c.E.translate g c.operator - c.operator) * repAdj c a)
      (c.compact_equivariance g a)
    rw [map_mul,map_sub,← (J).tensorAmp_translate c g] at h
    exact h

def witness : KasparovCycle.PushWitness c f (push f he c) where
  T := creation f he (M)
  inner := creation_inner f he (M)
  right x a b := (N).right_mul a b (base f he (M) x)
  dense := creation_dense f he (M)
  rep a x b := amp_creation f he (M) (repAdj c a) x b
  grading := amp_creation f he (M) c.grading
  act := act_creation f he c.E
  operator := amp_creation f he (M) c.operator

variable [TopologicalSpace G] [γ.StronglyContinuous]

omit [CStarRing A] [γ.StronglyContinuous] in
theorem continuous_defect (a : A) (hc : Continuous fun g =>
    (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a) :
    Continuous fun g =>
      ((push f he c).E.translateMap g (push f he c).operator.val -
        (push f he c).operator.val) * (push f he c).representation a := by
  let F := fun g => (c.E.translate g c.operator - c.operator) * repAdj c a
  have hF : Continuous F := hc.subtype_mk (fun g => (F g).property)
  have hA : Continuous (amp) := AddMonoidHomClass.continuous_of_bound (amp) 1 fun S => by
    rw [one_mul]
    exact (J).tensorAmp_norm_le (M) S
  apply (continuous_subtype_val.comp (hA.comp hF)).congr
  intro g
  change ((amp) ((c.E.translate g c.operator - c.operator) * repAdj c a)).val = _
  rw [map_mul,map_sub,← (J).tensorAmp_translate c g]
  rfl

def continuousPush (x : ContinuousKasparovCycle.{v,0,u,u,u} α β) :
    ContinuousKasparovCycle.{v,0,u,u,u} α γ where
  toKasparovCycle := push f he x.toKasparovCycle
  continuous_domain := x.continuous_domain
  continuous_codomain := inferInstance
  continuous_module := by
    let := strong f he
    let := x.continuous_module
    exact (J).tensorEquivariant_stronglyContinuous x.E
  continuous_equivariance_defect a :=
    continuous_defect f he _ a (x.continuous_equivariance_defect a)

end Bost.Analytic.CoefficientIdeal
