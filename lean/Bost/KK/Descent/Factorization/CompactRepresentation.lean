module

public import Bost.Analytic.KasparovCycle
public import Definitions.LocallyCompact.KasparovCycle
public import Definitions.Statement.IsCStar

@[expose] public noncomputable section

namespace Bost.KK.Factorization

open Analytic Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  (E : EquivariantHilbertModule β) (hE : E.hilbert.CountablyGenerated)
  (φ : A →⋆ₙₐ[𝕜] ↥(E.hilbert.adjointable)) (hφ : ∀ a : A, ‖φ a‖ ≤ ‖a‖)
  (heφ : ∀ (g : G) (a : A), E.translate g (φ a) = φ (α g a))
  (hφC : ∀ a : A, (φ a).val ∈ E.hilbert.compactOperators)

local notation "M" => E.hilbert

def compactRepCycle : KasparovCycle α β where
  E := E
  countablyGenerated := hE
  grading := 1
  grading_star := star_one _
  grading_square := mul_one _
  grading_equivariant g := Subtype.ext (ContinuousLinearMap.ext fun x => E.act_inv g x)
  representation := (M).adjointable.val.toNonUnitalAlgHom.comp φ.toNonUnitalAlgHom
  representation_star a := by
    have h := (M).isAdjoint_star (φ a)
    rwa [← map_star φ] at h
  representation_bound := hφ
  representation_even a := by change 1*(φ a).val=(φ a).val*1; simp
  representation_equivariant g a := congrArg Subtype.val (heφ g a)
  operator := 0
  operator_odd := by simp
  compact_commutator a := by
    change (0*(φ a).val-(φ a).val*0) ∈ (M).compactOperators
    simp only [zero_mul,mul_zero,sub_zero]
    exact (M).compactOperators.zero_mem
  compact_square a := by
    change ((0: (M).V →L[𝕜] (M).V)*0-1)*(φ a).val ∈ (M).compactOperators
    rw [zero_mul,zero_sub,neg_mul,one_mul]
    exact (M).compactOperators.neg_mem (hφC a)
  compact_adjoint a := by
    rw [star_zero]
    change (0-0)*(φ a).val ∈ (M).compactOperators
    rw [sub_self,zero_mul]
    exact (M).compactOperators.zero_mem
  compact_equivariance g a := by
    change (E.translateMap g 0-0)*(φ a).val ∈ (M).compactOperators
    rw [map_zero,sub_self,zero_mul]
    exact (M).compactOperators.zero_mem

def compactRepContinuous [α.StronglyContinuous] [β.StronglyContinuous] [E.StronglyContinuous] :
    ContinuousKasparovCycle α β where
  toKasparovCycle := compactRepCycle E hE φ hφ heφ hφC
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := by change E.StronglyContinuous; infer_instance
  continuous_equivariance_defect a := by
    change Continuous fun g : G => (E.translateMap g 0-0)*(φ a).val
    simp only [map_zero,sub_self,zero_mul]
    exact continuous_const

end Bost.KK.Factorization
