module

public import Bost.Analytic.HilbertModuleDirectSum
public import Bost.LocallyCompact.CompactEndomorphismAction

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {β : IsometricAction ℂ G B}
    (E F : EquivariantHilbertModule β)

instance [E.StronglyContinuous] [F.StronglyContinuous] :
    (HilbertModule.directSumEquivariant E F).StronglyContinuous := by
  constructor
  intro z
  let C := E.hilbert.directSumCoordinates F.hilbert
  change Continuous fun g : G => C.symm (E.act g (C z).1, F.act g (C z).2)
  exact (E.hilbert.continuous_directSumCoordinates_symm F.hilbert).comp ((StronglyContinuous.continuous_orbit (E := E) (C z).1).prodMk
    (StronglyContinuous.continuous_orbit (E := F) (C z).2))

variable [β.PreservesStar]

instance [β.StronglyContinuous] : (HilbertModule.standardEquivariant (β := β)).StronglyContinuous := by
  constructor
  intro b
  exact IsometricAction.StronglyContinuous.continuous_orbit (α := β) b

abbrev linkingModule : EquivariantHilbertModule β :=
  HilbertModule.directSumEquivariant E (HilbertModule.standardEquivariant (β := β))

local notation "D" => E.linkingModule
local notation "Q" => (HilbertModule.nonUnitalStandard (B := B))

def linkingCreationCompact (x : E.hilbert.V) : E.linkingModule.CompactEndomorphismAlgebra :=
  (D).mkCompactEndomorphism (E.hilbert.linkingCreation x) (E.hilbert.linkingCreation_mem_compact x)

omit [TopologicalSpace G] in
theorem norm_linkingCreationCompact (x : E.hilbert.V) : ‖E.linkingCreationCompact x‖ = ‖x‖ :=
  E.hilbert.norm_linkingCreation x

omit [TopologicalSpace G] in
theorem linkingCreationCompact_equivariant (g : G) (x : E.hilbert.V) :
    (D).compactAction g (E.linkingCreationCompact x) = E.linkingCreationCompact (E.act g x) := by
  apply (D).compactEndomorphism_injective
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let C := E.hilbert.directSumCoordinates Q
  apply C.injective
  change C (((D).translateMap g (E.hilbert.linkingCreation x).val) z) =
    (E.hilbert.right (C z).2 (E.act g x), 0)
  change (E.act g (E.hilbert.right (β g⁻¹ (C z).2) x), β g 0) =
    (E.hilbert.right (C z).2 (E.act g x), 0)
  rw [E.act_right, ← β.mul_apply, mul_inv_cancel, β.one_apply, map_zero]

def linkingCoefficientCompact : B →⋆ₙₐ[ℂ] E.linkingModule.CompactEndomorphismAlgebra where
  toFun b := (D).mkCompactEndomorphism (E.hilbert.linkingCoefficient b) (E.hilbert.linkingCoefficient_mem_compact b)
  map_zero' := (D).compactEndomorphism_injective (map_zero E.hilbert.linkingCoefficientHom)
  map_add' b d := (D).compactEndomorphism_injective
    (E.hilbert.linkingCoefficientHom.toNonUnitalAlgHom.map_add' b d)
  map_mul' b d := (D).compactEndomorphism_injective (map_mul E.hilbert.linkingCoefficientHom b d)
  map_smul' r b := (D).compactEndomorphism_injective
    (E.hilbert.linkingCoefficientHom.toNonUnitalAlgHom.map_smul' r b)
  map_star' b := (D).compactEndomorphism_injective (map_star E.hilbert.linkingCoefficientHom b)

omit [TopologicalSpace G] in
theorem norm_linkingCoefficientCompact (b : B) : ‖E.linkingCoefficientCompact b‖ = ‖b‖ :=
  E.hilbert.norm_linkingCoefficient b

omit [TopologicalSpace G] in
theorem linkingCoefficientCompact_equivariant (g : G) (b : B) :
    (D).compactAction g (E.linkingCoefficientCompact b) = E.linkingCoefficientCompact (β g b) := by
  apply (D).compactEndomorphism_injective
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let C := E.hilbert.directSumCoordinates Q
  apply C.injective
  change (E.act g (0 : E.hilbert.V), β g (b * β g⁻¹ (C z).2)) = (0, β g b * (C z).2)
  rw [map_zero, map_mul, ← β.mul_apply, mul_inv_cancel, β.one_apply]

omit [TopologicalSpace G] in
theorem linkingCreationCompact_inner (x y : E.hilbert.V) :
    star (E.linkingCreationCompact x) * E.linkingCreationCompact y =
      E.linkingCoefficientCompact (E.hilbert.inner x y) :=
  (D).compactEndomorphism_injective (E.hilbert.linkingCreation_star_mul_eq_coefficient x y)

omit [TopologicalSpace G] in
theorem linkingCreationCompact_right (x : E.hilbert.V) (b : B) :
    E.linkingCreationCompact x * E.linkingCoefficientCompact b =
      E.linkingCreationCompact (E.hilbert.right b x) :=
  (D).compactEndomorphism_injective (E.hilbert.linkingCreation_mul_coefficient x b)

def linkingFirstProjection : (D).hilbert.adjointable :=
  E.hilbert.directSumFirstAdjointableProjection Q

def linkingSecondProjection : (D).hilbert.adjointable := 1 - E.linkingFirstProjection

omit [TopologicalSpace G] in
theorem linkingFirstProjection_star : IsSelfAdjoint E.linkingFirstProjection :=
  E.hilbert.directSumFirstAdjointableProjection_isSelfAdjoint Q

omit [TopologicalSpace G] in
theorem linkingSecondProjection_star : IsSelfAdjoint E.linkingSecondProjection := by
  change star (1 - E.linkingFirstProjection) = 1 - E.linkingFirstProjection
  rw [star_sub, star_one, E.linkingFirstProjection_star.star_eq]

omit [TopologicalSpace G] in
theorem linkingFirstProjection_sq : E.linkingFirstProjection * E.linkingFirstProjection = E.linkingFirstProjection :=
  E.hilbert.directSumFirstAdjointableProjection_sq Q

omit [TopologicalSpace G] in
theorem linkingSecondProjection_sq : E.linkingSecondProjection * E.linkingSecondProjection = E.linkingSecondProjection := by
  change (1-E.linkingFirstProjection)*(1-E.linkingFirstProjection) = 1-E.linkingFirstProjection
  simp only [sub_mul, mul_sub, mul_one, one_mul, E.linkingFirstProjection_sq, sub_self, sub_zero]

omit [TopologicalSpace G] in
theorem linkingFirstProjection_fixed (g : G) : (D).translate g E.linkingFirstProjection = E.linkingFirstProjection :=
  HilbertModule.directSumFirstProjection_equivariant E (HilbertModule.standardEquivariant (β := β)) g

omit [TopologicalSpace G] in
theorem linkingSecondProjection_fixed (g : G) : (D).translate g E.linkingSecondProjection = E.linkingSecondProjection := by
  have h : (D).translateMap g 1 = 1 := by
    apply ContinuousLinearMap.ext
    exact (D).act_inv g
  apply Subtype.ext
  change (D).translateMap g (1 - E.linkingFirstProjection.val) = 1-E.linkingFirstProjection.val
  rw [map_sub, h, show (D).translateMap g E.linkingFirstProjection.val = E.linkingFirstProjection.val
    from congrArg Subtype.val (E.linkingFirstProjection_fixed g)]

omit [TopologicalSpace G] in
theorem linkingCreation_leftProjection (x : E.hilbert.V) :
    E.linkingFirstProjection * (show (D).hilbert.adjointable from E.hilbert.linkingCreation x) =
      E.hilbert.linkingCreation x := by
  apply Subtype.ext
  exact ContinuousLinearMap.ext (fun _ => rfl)

omit [TopologicalSpace G] in
theorem linkingCreation_rightProjection (x : E.hilbert.V) :
    (show (D).hilbert.adjointable from E.hilbert.linkingCreation x) * E.linkingSecondProjection =
      E.hilbert.linkingCreation x := by
  let T : (D).hilbert.adjointable := E.hilbert.linkingCreation x
  change T * (1-E.linkingFirstProjection) = T
  have h : T * E.linkingFirstProjection = 0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let C := E.hilbert.directSumCoordinates Q
    apply C.injective
    change (E.hilbert.right 0 x, (0 : B)) = (0,0)
    exact Prod.ext (DFunLike.congr_fun (map_zero E.hilbert.right) x) rfl
  rw [mul_sub,mul_one,h,sub_zero]

omit [TopologicalSpace G] in
private theorem linkingProjection_rankOne (x y : (D).hilbert.V) :
    E.linkingFirstProjection * (D).hilbert.adjointableRankOne x y * E.linkingSecondProjection =
      E.hilbert.linkingCreation (E.hilbert.right (star ((E.hilbert.directSumCoordinates Q) y).2)
        ((E.hilbert.directSumCoordinates Q) x).1) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let C := E.hilbert.directSumCoordinates Q
  have hz : C ((E.linkingSecondProjection).val z) = (0, (C z).2) := by
    apply Prod.ext
    · exact sub_self (C z).1
    · exact sub_zero (C z).2
  apply C.injective
  change (E.hilbert.right (E.hilbert.inner (C y).1 (C (E.linkingSecondProjection.val z)).1 +
      star (C y).2 * (C (E.linkingSecondProjection.val z)).2) (C x).1, 0) =
    (E.hilbert.right (C z).2 (E.hilbert.right (star (C y).2) (C x).1), 0)
  rw [hz, E.hilbert.inner_zero_right, zero_add, E.hilbert.right_mul]

omit [TopologicalSpace G] in
theorem exists_linkingCreation_of_compression (T : (D).CompactEndomorphismAlgebra) :
    ∃ x : E.hilbert.V, E.hilbert.linkingCreation x =
      E.linkingFirstProjection * (D).compactEndomorphism T * E.linkingSecondProjection := by
  let I₀ : E.hilbert.V →ₗᵢ[ℂ] (D).hilbert.adjointable := E.hilbert.linkingCreationIsometry
  let Z := I₀.toLinearMap.range
  let F : (D).hilbert.adjointable →ₗ[ℂ] (D).hilbert.adjointable :=
    { toFun := fun T => E.linkingFirstProjection * T * E.linkingSecondProjection
      map_add' := fun x y => by rw [mul_add, add_mul]
      map_smul' := fun r x => by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  have hZ : IsClosed (Z : Set (D).hilbert.adjointable) := I₀.isometry.isClosedEmbedding.isClosed_range
  have hF : Continuous F := (continuous_const.mul continuous_id).mul continuous_const
  have hs : Submodule.span ℂ (Set.range fun u : (D).hilbert.V × (D).hilbert.V => (D).hilbert.adjointableRankOne u.1 u.2) ≤
      Z.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨E.hilbert.right (star ((E.hilbert.directSumCoordinates Q) y).2) ((E.hilbert.directSumCoordinates Q) x).1, ?_⟩
    exact (E.linkingProjection_rankOne x y).symm
  have hT := ((D).hilbert.mem_closure_adjointableRankOne ((D).compactEndomorphism T)).mpr ((D).compactEndomorphism_mem T)
  have hh : F ((D).compactEndomorphism T) ∈ Z := closure_minimal hs (hZ.preimage hF) hT
  exact hh

def linkingCompressionVectorFun (T : (D).CompactEndomorphismAlgebra) : E.hilbert.V :=
  (E.exists_linkingCreation_of_compression T).choose

omit [TopologicalSpace G] in
theorem linkingCompressionVectorFun_spec (T : (D).CompactEndomorphismAlgebra) :
    E.hilbert.linkingCreation (E.linkingCompressionVectorFun T) =
      E.linkingFirstProjection * (D).compactEndomorphism T * E.linkingSecondProjection :=
  (E.exists_linkingCreation_of_compression T).choose_spec

def linkingCompressionVector : (D).CompactEndomorphismAlgebra →L[ℂ] E.hilbert.V := by
  let J : E.hilbert.V →ₗᵢ[ℂ] (D).hilbert.adjointable := E.hilbert.linkingCreationIsometry
  let F : (D).CompactEndomorphismAlgebra →ₗ[ℂ] E.hilbert.V :=
    { toFun := E.linkingCompressionVectorFun
      map_add' S T := by
        apply J.injective
        rw [map_add J]
        change E.hilbert.linkingCreation (E.linkingCompressionVectorFun (S+T)) =
          E.hilbert.linkingCreation (E.linkingCompressionVectorFun S) + E.hilbert.linkingCreation (E.linkingCompressionVectorFun T)
        rw [E.linkingCompressionVectorFun_spec, E.linkingCompressionVectorFun_spec, E.linkingCompressionVectorFun_spec]
        change E.linkingFirstProjection * ((D).compactEndomorphism S + (D).compactEndomorphism T) * E.linkingSecondProjection = _
        rw [mul_add,add_mul]
        rfl
      map_smul' r T := by
        apply J.injective
        rw [map_smul J]
        change E.hilbert.linkingCreation (E.linkingCompressionVectorFun (r • T)) =
          r • E.hilbert.linkingCreation (E.linkingCompressionVectorFun T)
        rw [E.linkingCompressionVectorFun_spec, E.linkingCompressionVectorFun_spec]
        change E.linkingFirstProjection * (r • (D).compactEndomorphism T) * E.linkingSecondProjection = _
        simp only [mul_smul_comm, smul_mul_assoc]
        rfl }
  refine F.mkContinuous (‖E.linkingFirstProjection‖ * ‖E.linkingSecondProjection‖) (fun T => ?_)
  change ‖E.linkingCompressionVectorFun T‖ ≤ _
  rw [← E.hilbert.norm_linkingCreation, E.linkingCompressionVectorFun_spec]
  calc
    _ ≤ (‖E.linkingFirstProjection‖ * ‖(D).compactEndomorphism T‖) * ‖E.linkingSecondProjection‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by change (_ * ‖T‖) * _ = _; ring

omit [TopologicalSpace G] in
theorem linkingCompressionVector_spec (T : (D).CompactEndomorphismAlgebra) :
    E.hilbert.linkingCreation (E.linkingCompressionVector T) =
      E.linkingFirstProjection * (D).compactEndomorphism T * E.linkingSecondProjection :=
  E.linkingCompressionVectorFun_spec T

end Bost.Analytic.EquivariantHilbertModule
