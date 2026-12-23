module

public import Bost.KK.Group.Diagonal

@[expose] public noncomputable section

namespace Bost.KK.Factorization

open Analytic Statement _root_.Bost.KK.Group ContinuousLinearMap
open scoped unitInterval

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  (E : EquivariantHilbertModule β) (hE : E.hilbert.CountablyGenerated)

local notation "M" => E.hilbert
local notation "D" => E.hilbert.adjointable
local notation "W" => SumSpace E.hilbert E.hilbert
local notation "S" => sumModule E.hilbert E.hilbert


variable (φ ψ : A →⋆ₙₐ[𝕜] ↥(E.hilbert.adjointable))

def pairRepresentation : A →ₙₐ[𝕜] ((S).V →L[𝕜] (S).V) :=
  (diagAlgHom M M).toNonUnitalAlgHom.comp
    (((M).adjointable.val.toNonUnitalAlgHom.comp φ.toNonUnitalAlgHom).prod
      ((M).adjointable.val.toNonUnitalAlgHom.comp ψ.toNonUnitalAlgHom))

omit [TopologicalSpace G] [CStarRing A] in
theorem pairRepresentation_apply (a : A) (z : W) :
    pairRepresentation E φ ψ a z = sumMk M M ((φ a).val z.1) ((ψ a).val z.2) := rfl

def pairGrading : (S).adjointable := diagAdj M M (1,-1)

omit [TopologicalSpace G] in
theorem pairGrading_star : star (pairGrading E) = pairGrading E := by
  rw [pairGrading, ← map_star]
  congr 1
  exact Prod.ext (star_one _) (by simp)

omit [TopologicalSpace G] in
theorem pairGrading_square : pairGrading E * pairGrading E = 1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · rfl
  · change -(-z.2)=z.2
    rw [neg_neg]

omit [TopologicalSpace G] in
theorem pairGrading_equivariant (g : G) :
    (sumEquivariant E E).translate g (pairGrading E) = pairGrading E := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · exact E.act_inv g z.1
  · change E.act g (-(E.act g⁻¹ z.2)) = -z.2
    rw [map_neg,E.act_inv]

omit [TopologicalSpace G] in
theorem pairSwitch_odd :
    pairGrading E * swapAdj M = -(swapAdj M * pairGrading E) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change z.2 = -(-z.2)
    rw [neg_neg]
  · rfl

omit [TopologicalSpace G] in
theorem pairSwitch_fixed (g : G) :
    (sumEquivariant E E).translateMap g (swapAdj M).val = (swapAdj M).val :=
  ContinuousLinearMap.ext fun z => SumSpace.ext (E.act_inv g z.2) (E.act_inv g z.1)

omit [TopologicalSpace G] [CStarRing A] in
theorem pairSwitch_compact (a : A) (h : ((φ a).val - (ψ a).val) ∈ (M).compactOperators) :
    (swapAdj M).val * pairRepresentation E φ ψ a -
      pairRepresentation E φ ψ a * (swapAdj M).val ∈ (S).compactOperators := by
  let T : (S).V →L[𝕜] (S).V := diagOp M M ((φ a).val - (ψ a).val) ((ψ a).val - (φ a).val)
  have he : (swapAdj M).val * pairRepresentation E φ ψ a -
      pairRepresentation E φ ψ a * (swapAdj M).val = (swapAdj M).val * T :=
    ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl
  rw [he]
  apply (S).adjointable_mul_mem_compact (swapAdj M)
  apply diagOp_mem_compact
  · exact h
  · simpa only [neg_sub] using (M).compactOperators.neg_mem h

variable (hφ : ∀ a : A, ‖φ a‖ ≤ ‖a‖) (hψ : ∀ a : A, ‖ψ a‖ ≤ ‖a‖)
  (heφ : ∀ (g : G) (a : A), E.translate g (φ a) = φ (α g a))
  (heψ : ∀ (g : G) (a : A), E.translate g (ψ a) = ψ (α g a))
  (hcompact : ∀ a : A, ((φ a).val - (ψ a).val) ∈ E.hilbert.compactOperators)

def quasihomCycle : KasparovCycle α β where
  E := sumEquivariant E E
  countablyGenerated := sum_countablyGenerated hE hE
  grading := pairGrading E
  grading_star := pairGrading_star E
  grading_square := pairGrading_square E
  grading_equivariant := pairGrading_equivariant E
  representation := pairRepresentation E φ ψ
  representation_star := fun a => by
    have h₁ := (M).isAdjoint_star (φ a)
    have h₂ := (M).isAdjoint_star (ψ a)
    rw [← map_star φ] at h₁
    rw [← map_star ψ] at h₂
    exact diagOp_isAdjoint M M h₁ h₂
  representation_bound := fun a => norm_diagAdj_le M M (φ a, ψ a) (hφ a) (hψ a)
  representation_even := fun a =>
    ContinuousLinearMap.ext fun z => SumSpace.ext rfl (by
      change -((ψ a).val z.2) = (ψ a).val (-z.2)
      rw [map_neg])
  representation_equivariant g a := by
    change (sumEquivariant E E).translateMap g (diagOp M M (φ a).val (ψ a).val) =
      diagOp M M (φ (α g a)).val (ψ (α g a)).val
    rw [sumEquivariant_translateMap_diagOp,
      show E.translateMap g (φ a).val = _ from congrArg Subtype.val (heφ g a),
      show E.translateMap g (ψ a).val = _ from congrArg Subtype.val (heψ g a)]
  operator := swapAdj M
  operator_odd := pairSwitch_odd E
  compact_commutator := fun a => pairSwitch_compact E φ ψ a (hcompact a)
  compact_square := fun a => by
    have h : (swapAdj M).val * (swapAdj M).val = 1 := congrArg Subtype.val (swapAdj_square M)
    rw [h,sub_self,zero_mul]
    exact (S).compactOperators.zero_mem
  compact_adjoint := fun a => by
    rw [swapAdj_star,sub_self,zero_mul]
    exact (S).compactOperators.zero_mem
  compact_equivariance := fun g a => by
    rw [pairSwitch_fixed,sub_self,zero_mul]
    exact (S).compactOperators.zero_mem

def quasihomContinuous [α.StronglyContinuous] [β.StronglyContinuous] [E.StronglyContinuous] :
    ContinuousKasparovCycle α β where
  toKasparovCycle := quasihomCycle E hE φ ψ hφ hψ heφ heψ hcompact
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := ⟨fun z =>
    (prodToSum M M).continuous.comp
      ((EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) z.1).prodMk
        (EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) z.2))⟩
  continuous_equivariance_defect a := by
    refine (continuous_const : Continuous fun _ : G => (0 : (S).V →L[𝕜] (S).V)).congr fun g => ?_
    change 0 = ((sumEquivariant E E).translateMap g (swapAdj M).val - (swapAdj M).val) *
      pairRepresentation E φ ψ a
    rw [pairSwitch_fixed,sub_self,zero_mul]


end Bost.KK.Factorization
