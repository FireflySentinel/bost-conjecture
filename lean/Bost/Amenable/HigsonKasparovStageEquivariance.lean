module

public import Bost.Amenable.HigsonKasparovStageTransfer
public import Bost.Amenable.HigsonKasparovDeformationTransport
public import Bost.Amenable.HigsonKasparovDiagonalTransport
public import Bost.Amenable.HigsonKasparovBasicSection
public import Bost.Amenable.HigsonKasparovFieldDirac

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {G : Type*} [Group G] (h : CompactWeight H)
  (A : AffineData H G)

structure CompactWeight.Adapted : Prop where
  linear_mem : ∀ g,∀ x ∈ h.domain,A.linear g x ∈ h.domain
  cocycle_mem : ∀ g,A.cocycle g ∈ h.domain
  bounded : ∀ g,∃ T : H →L[ℝ] H,IsSelfAdjoint T ∧
    ∀ (x : H) (hx : x ∈ h.domain) (hx' : (A.linear g).symm x ∈ h.domain),
      A.linear g (h.weight ⟨(A.linear g).symm x,hx'⟩)=h.weight ⟨x,hx⟩+T x

variable {h A}

omit [TopologicalSpace.SeparableSpace H] in
theorem CompactWeight.Adapted.symm_mem (hA : h.Adapted A) (g : G) {x : H} (hx : x ∈ h.domain) :
    (A.linear g).symm x ∈ h.domain := by
  have he : (A.linear g).symm=A.linear g⁻¹ := by
    rw [map_inv]
    rfl
  rw [he]
  exact hA.linear_mem g⁻¹ x hx

omit [TopologicalSpace.SeparableSpace H] in
theorem CompactWeight.Adapted.move_subset (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H)
    (hP : (P.val : Set H) ⊆ h.domain) : ((finiteAffineMove A g P).val : Set H) ⊆ h.domain := by
  rintro y ⟨p,hp,rfl⟩
  exact h.domain.add_mem (hA.linear_mem g p (hP hp)) (hA.cocycle_mem g)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem finiteAffineMove_direction (g : G) (P : FiniteAffineStage H) :
    (finiteAffineMove A g P).val.direction=
      P.val.direction.map ((A.linear g).toLinearEquiv : H →ₗ[ℝ] H) :=
  AffineSubspace.map_direction _ _

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem mem_orthogonal_move (g : G) (P : FiniteAffineStage H) (v : H) :
    v ∈ P.val.directionᗮ ↔ A.linear g v ∈ (finiteAffineMove A g P).val.directionᗮ := by
  rw [finiteAffineMove_direction,Submodule.mem_orthogonal,Submodule.mem_orthogonal]
  constructor
  · rintro hv _ ⟨u,hu,rfl⟩
    change ⟪A.linear g u,A.linear g v⟫_ℝ=0
    rw [(A.linear g).inner_map_map]
    exact hv u hu
  · intro hv u hu
    have h₁ := hv _ (Submodule.mem_map_of_mem hu)
    change ⟪A.linear g u,A.linear g v⟫_ℝ=0 at h₁
    rwa [(A.linear g).inner_map_map] at h₁

def normalIsometry (A : AffineData H G) (g : G) (P : FiniteAffineStage H) :
    P.val.directionᗮ ≃ₗᵢ[ℝ] (finiteAffineMove A g P).val.directionᗮ where
  toFun v := ⟨A.linear g v,(mem_orthogonal_move (A:=A) g P v).mp v.property⟩
  invFun w := ⟨(A.linear g).symm w,(mem_orthogonal_move (A:=A) g P _).mpr
    (by rw [LinearIsometryEquiv.apply_symm_apply]; exact w.property)⟩
  map_add' v w := Subtype.ext (map_add (A.linear g) (v:H) w)
  map_smul' c v := Subtype.ext (map_smul (A.linear g) c (v:H))
  left_inv v := Subtype.ext ((A.linear g).symm_apply_apply v)
  right_inv w := Subtype.ext ((A.linear g).apply_symm_apply w)
  norm_map' v := (A.linear g).norm_map (v:H)

def chartIsometry (A : AffineData H G) (g : G) (P : FiniteAffineStage H) :
    RealVec (finiteAffineDim H P) ≃ₗᵢ[ℝ]
      RealVec (finiteAffineDim H (finiteAffineMove A g P)) :=
  (finiteAffineMoveChart A g P).linearIsometryEquiv

def chartShift (A : AffineData H G) (g : G) (P : FiniteAffineStage H) :
    RealVec (finiteAffineDim H (finiteAffineMove A g P)) :=
  finiteAffineMoveChart A g P 0

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem finiteAffineChart_move (g : G) (P : FiniteAffineStage H)
    (x : RealVec (finiteAffineDim H P)) :
    (finiteAffineLinearChart H (finiteAffineMove A g P) (chartIsometry A g P x+chartShift A g P) :
        H)+(finiteAffineOrigin H (finiteAffineMove A g P) : H)=
      A.linear g ((finiteAffineLinearChart H P x : H)+(finiteAffineOrigin H P : H))+
        A.cocycle g := by
  have h₁ : finiteAffineChart H (finiteAffineMove A g P) (finiteAffineMoveChart A g P x)=
      P.val.isometryEquivMap (affineIsometry A g).toAffineIsometry (finiteAffineChart H P x) := by
    rw [finiteAffineMoveChart]
    exact AffineIsometryEquiv.apply_symm_apply _ _
  have h₂ : finiteAffineMoveChart A g P x=chartIsometry A g P x+chartShift A g P :=
    realAffineIso_apply _ x
  rw [h₂] at h₁
  exact congrArg Subtype.val h₁

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem chartShift_origin (g : G) (P : FiniteAffineStage H) :
    (finiteAffineLinearChart H (finiteAffineMove A g P) (chartShift A g P) : H)+
      (finiteAffineOrigin H (finiteAffineMove A g P) : H)=
      A.linear g (finiteAffineOrigin H P : H)+A.cocycle g := by
  have h₁ := finiteAffineChart_move (A:=A) g P 0
  rw [map_zero,zero_add,map_zero,ZeroMemClass.coe_zero,zero_add] at h₁
  exact h₁

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem chartIsometry_coe (g : G) (P : FiniteAffineStage H) (x : RealVec (finiteAffineDim H P)) :
    (finiteAffineLinearChart H (finiteAffineMove A g P) (chartIsometry A g P x) : H)=
      A.linear g (finiteAffineLinearChart H P x : H) := by
  have h₁ := finiteAffineChart_move (A:=A) g P x
  have h₂ := chartShift_origin (A:=A) g P
  rw [map_add,Submodule.coe_add,map_add] at h₁
  exact add_right_cancel (b:=A.linear g (finiteAffineOrigin H P : H)+A.cocycle g) (by
    rw [← h₂,← add_assoc,h₁,add_assoc,← h₂])

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem stageSplitting_symm (P : FiniteAffineStage H) (n : P.val.directionᗮ)
    (c : RealVec (finiteAffineDim H P)) :
    (stageSplitting P).symm (WithLp.toLp 2 (n,c))=
      (n:H)+(finiteAffineLinearChart H P c : H) := by
  change P.val.direction.orthogonalDecomposition.symm
    (WithLp.toLp 2 (finiteAffineLinearChart H P c,n))=_
  refine P.val.direction.orthogonalDecomposition.injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply,Submodule.orthogonalDecomposition_apply,map_add,map_add,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal n.property,zero_add,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (Submodule.le_orthogonal_orthogonal _ (finiteAffineLinearChart H P c).property),add_zero,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

end Bost.Amenable.HigsonKasparov
