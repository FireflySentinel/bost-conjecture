module

public import Bost.Analytic.InternalTensorAction
public import Bost.Analytic.HilbertModuleMixedCompact

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} [γ.PreservesStar]
    (φ : B →⋆ₙₐ[ℂ] C) (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) (hφ₁ : φ 1 = 1)
    (he : ∀ g b, φ (β g b) = γ g (φ b)) (M : HilbertModule ℂ B)

local notation "c" => homomorphismCycle γ φ hφ he

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
include hφ₁ in
theorem extension_representation_one : (c).representation 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  let v : C := x
  change φ 1 * v = v
  rw [hφ₁, one_mul]

local notation "hu" => extension_representation_one φ hφ hφ₁ he
local notation "T" => internalTensorHilbertModule (homomorphismCycle γ φ hφ he) hu M

def extensionUnit : (c).E.hilbert.V := (1 : C)

local notation "u" => extensionUnit φ hφ he

theorem extension_amplification_rankOne (x y : M.V) :
    (c).completedAmplificationOn hu M (M.adjointableRankOne x y) =
      (T).rankOne ((c).tensorCreation hu M x u) ((c).tensorCreation hu M y u) := by
  refine (c).amplification_rankOne_of_unit hu M u (fun v => ?_) x y
  change (1 : C) * (star (1 : C) * (show C from v)) = _
  rw [star_one, one_mul, one_mul]

theorem extension_amplification_compact (T₀ : M.adjointable) (hT₀ : T₀.val ∈ M.compactOperators) :
    (c).completedAmplificationOn hu M T₀ ∈ (T).compactOperators := by
  let Y := (T)
  let F : M.adjointable →L[ℂ] (Y.V →L[ℂ] Y.V) :=
    ({ toFun := (c).completedAmplificationOn hu M
       map_add' a b := congrArg Subtype.val ((c).completedAmplificationHom hu M |>.map_add a b)
       map_smul' r a := congrArg Subtype.val (map_smul ((c).completedAmplificationHom hu M) r a) } :
      M.adjointable →ₗ[ℂ] (Y.V →L[ℂ] Y.V)).mkContinuous 1 (fun a => by
        rw [one_mul]
        exact (c).norm_completedAmplificationOn_le hu M a)
  refine M.mapsTo_compact_of_adjointable Y F (fun x y => ?_) hT₀
  change (c).completedAmplificationOn hu M (M.adjointableRankOne x y) ∈ Y.compactOperators
  rw [extension_amplification_rankOne φ hφ hφ₁ he M x y]
  exact Y.rankOne_mem_compact _ _

theorem extension_countablyGenerated (hM : M.CountablyGenerated) : (T).CountablyGenerated := by
  refine (c).tensorCountablyGenerated_of_cyclic hu M hM u (fun v => ⟨show C from v, ?_⟩)
  change (1 : C) * (show C from v) = _
  exact one_mul _

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem unit_reconstruction (v : (c).E.hilbert.V) :
    (c).E.hilbert.right ((c).E.hilbert.inner u v) u = v := by
  change (1 : C) * (star (1 : C) * (show C from v)) = _
  rw [star_one, one_mul, one_mul]

theorem extension_creation_rankOne (x : M.V) : (c).tensorCreation hu M x =
    (c).E.hilbert.mixedRankOne (T) ((c).tensorCreation hu M x u) u := by
  apply ContinuousLinearMap.ext
  intro y
  change (c).tensorCreation hu M x y = (T).right ((c).E.hilbert.inner u y) ((c).tensorCreation hu M x u)
  exact ((c).tensorCreation_right hu M x u ((c).E.hilbert.inner u y)).trans
    (congrArg ((c).tensorCreation hu M x) (unit_reconstruction φ hφ he y)) |>.symm

theorem extension_creation_connection (R : M.adjointable) (x : M.V) :
    ((c).completedAmplificationOn hu M R).comp ((c).tensorCreation hu M x) ∈
      (c).E.hilbert.mixedCompactOperators (T) := by
  have h : ((c).completedAmplificationOn hu M R).comp ((c).tensorCreation hu M x) =
      (c).tensorCreation hu M (R.val x) :=
    ContinuousLinearMap.ext ((c).completedAmplificationOn_creation hu M R x)
  rw [h, extension_creation_rankOne φ hφ hφ₁ he M]
  exact (c).E.hilbert.mixedRankOne_mem_compact (T) _ _

theorem extension_creationAdjoint_rankOne (x : M.V) : (c).tensorCreationAdjoint hu M x =
    (T).mixedRankOne (c).E.hilbert u ((c).tensorCreation hu M x u) := by
  apply ContinuousLinearMap.ext
  intro y
  change (c).tensorCreationAdjoint hu M x y =
    (c).E.hilbert.right ((c).completedPairing hu M ((c).tensorCreation hu M x u) y) u
  rw [(c).tensorCreation_pairing, unit_reconstruction φ hφ he]

theorem extension_creationAdjoint_connection (R : M.adjointable) (x : M.V) :
    ((c).tensorCreationAdjoint hu M x).comp ((c).completedAmplificationOn hu M R) ∈
      (T).mixedCompactOperators (c).E.hilbert := by
  let y : (T).V := (c).tensorCreation hu M x u
  let S : (T).adjointable := (c).completedAmplification hu M R
  have hx : (c).tensorCreationAdjoint hu M x = (T).mixedRankOne (c).E.hilbert u y :=
    extension_creationAdjoint_rankOne φ hφ hφ₁ he M x
  rw [hx]
  change ((T).mixedRankOne (c).E.hilbert u y).comp S.val ∈ _
  have h := (T).mixedRankOne_comp_adjointable (c).E.hilbert S u y
  exact h.symm ▸ (T).mixedRankOne_mem_compact (c).E.hilbert u ((star S).val y)

section Cycle

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A] [CStarRing A]
    {α : IsometricAction ℂ G A} (d : KasparovCycle α β)

def representedOnSource (a : A) : d.E.hilbert.adjointable :=
  ⟨d.representation a, d.representation (star a), d.representation_star a⟩

def representedOnSourceHom : A →⋆ₙₐ[ℂ] d.E.hilbert.adjointable where
  toFun := representedOnSource d
  map_zero' := Subtype.ext (map_zero d.representation)
  map_add' a b := Subtype.ext (map_add d.representation a b)
  map_mul' a b := Subtype.ext (map_mul d.representation a b)
  map_smul' r a := Subtype.ext (map_smul d.representation r a)
  map_star' a := Subtype.ext ((d.E.hilbert.isAdjoint_star (representedOnSource d a)).unique
    (d.representation_star a)).symm

omit [PartialOrder B] [StarOrderedRing B] [CStarRing A] in
theorem translate_representedOnSource (g : G) (a : A) :
    d.E.translate g (representedOnSource d a) = representedOnSource d (α g a) :=
  Subtype.ext (d.representation_equivariant g a)

theorem map_cycle_square {X Y : Type*} [Ring X] [StarRing X] [Algebra ℂ X]
    [Ring Y] [StarRing Y] [Algebra ℂ Y] (F : X →⋆ₐ[ℂ] Y) (d r : X) :
    F ((d*d-1)*r) = (F d*F d-1)*F r := by simp

theorem map_cycle_adjoint {X Y : Type*} [Ring X] [StarRing X] [Algebra ℂ X]
    [Ring Y] [StarRing Y] [Algebra ℂ Y] (F : X →⋆ₐ[ℂ] Y) (d r : X) :
    F ((d-star d)*r) = (F d-star (F d))*F r := by rw [map_mul, map_sub, map_star]

variable (J : EquivariantHilbertModule γ)
    (F : d.E.hilbert.adjointable →⋆ₐ[ℂ] J.hilbert.adjointable)
    (hgen : J.hilbert.CountablyGenerated) (hF : ∀ R, ‖F R‖ ≤ ‖R‖)
    (hEq : ∀ g R, J.translate g (F R) = F (d.E.translate g R))
    (hK : ∀ R : d.E.hilbert.adjointable, R.val ∈ d.E.hilbert.compactOperators → (F R).val ∈ J.hilbert.compactOperators)

def transportCycle : KasparovCycle α γ where
  E := J
  countablyGenerated := hgen
  grading := F d.grading
  grading_star := by rw [← map_star, d.grading_star]
  grading_square := by rw [← map_mul, d.grading_square, map_one]
  grading_equivariant g := by rw [hEq, d.grading_equivariant]
  representation :=
    ((Subalgebra.val J.hilbert.adjointable).toNonUnitalAlgHom.comp F.toAlgHom.toNonUnitalAlgHom).comp
      (representedOnSourceHom d).toNonUnitalAlgHom
  representation_star a := by
    have h := J.hilbert.isAdjoint_star (F ((representedOnSourceHom d) a))
    rw [← map_star, ← map_star] at h
    exact h
  representation_bound a := (hF ((representedOnSourceHom d) a)).trans (d.representation_bound a)
  representation_even a := by
    have h : d.grading * representedOnSource d a = representedOnSource d a * d.grading :=
      Subtype.ext (d.representation_even a)
    exact congrArg Subtype.val (by rw [← map_mul, h, map_mul] :
      F d.grading * F (representedOnSource d a) = F (representedOnSource d a) * F d.grading)
  representation_equivariant g a := by
    change (J.translate g (F (representedOnSource d a))).val = (F (representedOnSource d (α g a))).val
    rw [hEq, translate_representedOnSource]
  operator := F d.operator
  operator_odd := by rw [← map_mul, d.operator_odd, map_neg, map_mul]
  compact_commutator a := by
    change (F d.operator * F (representedOnSource d a) - F (representedOnSource d a) * F d.operator).val ∈ _
    have h := hK (d.operator * representedOnSource d a - representedOnSource d a * d.operator) (d.compact_commutator a)
    simpa only [map_sub, map_mul] using h
  compact_square a := by
    change ((F d.operator * F d.operator - 1) * F (representedOnSource d a)).val ∈ _
    let R := representedOnSource d a
    let K := (d.operator * d.operator - 1) * R
    have hk : K.val ∈ d.E.hilbert.compactOperators := d.compact_square a
    have h := hK K hk
    have hmap : F K = (F d.operator * F d.operator - 1) * F R := map_cycle_square F d.operator R
    rw [hmap] at h
    exact h
  compact_adjoint a := by
    change ((F d.operator - star (F d.operator)) * F (representedOnSource d a)).val ∈ _
    let R := representedOnSource d a
    let K := (d.operator - star d.operator) * R
    have hk : K.val ∈ d.E.hilbert.compactOperators := d.compact_adjoint a
    have h := hK K hk
    have hmap : F K = (F d.operator - star (F d.operator)) * F R := map_cycle_adjoint F d.operator R
    rw [hmap] at h
    exact h
  compact_equivariance g a := by
    change ((J.translate g (F d.operator) - F d.operator) * F (representedOnSource d a)).val ∈ _
    rw [hEq]
    let R := representedOnSource d a
    let K := (d.E.translate g d.operator - d.operator) * R
    have hk : K.val ∈ d.E.hilbert.compactOperators := d.compact_equivariance g a
    have h := hK K hk
    have hmap : F K = (F (d.E.translate g d.operator) - F d.operator) * F R := by
      dsimp only [K]
      rw [map_mul, map_sub]
    rw [hmap] at h
    exact h

def extendScalarsCycle : KasparovCycle α γ :=
  transportCycle d ((c).equivariantInternalTensor hu d.E)
    ((c).completedAmplificationHom hu d.E.hilbert)
    (extension_countablyGenerated φ hφ hφ₁ he d.E.hilbert d.countablyGenerated)
    ((c).norm_completedAmplificationOn_le hu d.E.hilbert)
    ((c).completedAmplification_translate_adjointable hu d.E)
    (extension_amplification_compact φ hφ hφ₁ he d.E.hilbert)

theorem extendScalarsCycle_equivariance_defect (g : G) (a : A) :
    ((extendScalarsCycle φ hφ hφ₁ he d).E.translateMap g (extendScalarsCycle φ hφ hφ₁ he d).operator.val -
      (extendScalarsCycle φ hφ hφ₁ he d).operator.val) * (extendScalarsCycle φ hφ hφ₁ he d).representation a =
      (c).completedAmplificationOn hu d.E.hilbert
        ((d.E.translate g d.operator-d.operator) * representedOnSource d a) := by
  let E := (c).equivariantInternalTensor hu d.E
  let F : d.E.hilbert.adjointable →⋆ₐ[ℂ] E.hilbert.adjointable := (c).completedAmplificationHom hu d.E.hilbert
  change ((E.translate g (F d.operator) - F d.operator) * F (representedOnSource d a)).val =
    (F ((d.E.translate g d.operator - d.operator) * representedOnSource d a)).val
  have he' : E.translate g (F d.operator) = F (d.E.translate g d.operator) :=
    (c).completedAmplification_translate_adjointable hu d.E g d.operator
  rw [he', map_mul, map_sub]

end Cycle

end Bost.Analytic.KasparovCycle
