module

public import Bost.Amenable.HigsonKasparovAffineOrbitEstimate
public import Bost.Amenable.HigsonKasparovAffineLimit

@[expose] public noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : Type*} [Group G] (A : AffineData H G)

def finiteAffineJoin (P Q : FiniteAffineStage H) : FiniteAffineStage H :=
  let hP : P.val ≤ P.val ⊔ Q.val := le_sup_left
  ⟨P.val ⊔ Q.val,⟨⟨⟨finiteAffineOrigin H P,hP (finiteAffineOrigin H P).property⟩⟩,inferInstance⟩⟩

theorem finiteAffineJoin_left (P Q : FiniteAffineStage H) : P ≤ finiteAffineJoin P Q := by
  change P.val ≤ P.val ⊔ Q.val
  exact le_sup_left

theorem finiteAffineJoin_right (P Q : FiniteAffineStage H) : Q ≤ finiteAffineJoin P Q := by
  change Q.val ≤ P.val ⊔ Q.val
  exact le_sup_right

theorem finiteAffineJoin_dim (P Q : FiniteAffineStage H) :
    finiteAffineDim H (finiteAffineJoin P Q) ≤ finiteAffineDim H P+finiteAffineDim H Q+1 := by
  change Module.finrank ℝ (P.val ⊔ Q.val).direction ≤ _
  rw [AffineSubspace.direction_sup (finiteAffineOrigin H P).property (finiteAffineOrigin H Q).property]
  have h := Submodule.finrank_add_le_finrank_add_finrank (P.val.direction ⊔ Q.val.direction)
    (ℝ ∙ ((finiteAffineOrigin H Q : H)-(finiteAffineOrigin H P : H)))
  have h₁ := Submodule.finrank_add_le_finrank_add_finrank P.val.direction Q.val.direction
  have h₂ : Module.finrank ℝ (ℝ ∙ ((finiteAffineOrigin H Q : H)-(finiteAffineOrigin H P : H))) ≤ 1 := by
    exact (finrank_span_le_card ({(finiteAffineOrigin H Q : H)-(finiteAffineOrigin H P : H)} : Set H)).trans (by simp)
  change Module.finrank ℝ ((P.val.direction ⊔ Q.val.direction ⊔ ℝ ∙
    ((finiteAffineOrigin H Q : H)-(finiteAffineOrigin H P : H))) : Submodule ℝ H) ≤
      Module.finrank ℝ P.val.direction+Module.finrank ℝ Q.val.direction+1
  omega

theorem finiteAffineMove_dim (g : G) (P : FiniteAffineStage H) :
    finiteAffineDim H (finiteAffineMove A g P) = finiteAffineDim H P :=
  (dim_eq_of_affineIso (finiteAffineIsoCoordinates (finiteAffineMoveRestrict A g P))).symm

abbrev orbitJoin (g : G) (P : FiniteAffineStage H) := finiteAffineJoin P (finiteAffineMove A g P)

abbrev orbitLeft (g : G) (P : FiniteAffineStage H) := finiteAffineJoin_left P (finiteAffineMove A g P)

abbrev orbitRight (g : G) (P : FiniteAffineStage H) := finiteAffineJoin_right P (finiteAffineMove A g P)

theorem orbitComplement_bound (g : G) (P : FiniteAffineStage H) :
    finiteAffineComplementDim H P (orbitJoin A g P) ≤ finiteAffineDim H P+1 := by
  have h := finiteAffineDim_add_complement H P (orbitJoin A g P) (orbitLeft A g P)
  have hb := finiteAffineJoin_dim P (finiteAffineMove A g P)
  rw [finiteAffineMove_dim A g P] at hb
  change finiteAffineDim H (orbitJoin A g P) ≤ _ at hb
  omega

def orbitAffineCoordinates (g : G) (P : FiniteAffineStage H) :=
  (adaptedToStandardCoordinates (finiteAffineMove A g P) (orbitJoin A g P) (orbitRight A g P)).trans
    (adaptedToStandardCoordinates P (orbitJoin A g P) (orbitLeft A g P)).symm

def orbitFrame (g : G) (P : FiniteAffineStage H) :
    RealVec (finiteAffineDim H P) →ₗᵢ[ℝ] RealVec (finiteAffineDim H P+finiteAffineComplementDim H P (orbitJoin A g P)) :=
  let p := finiteAffineIsoCoordinates (finiteAffineMoveRestrict A g P)
  let q := orbitAffineCoordinates A g P
  q.linearIsometryEquiv.toLinearIsometry.comp ((leftCoordinateIncl _ _).comp p.linearIsometryEquiv.toLinearIsometry)

def orbitOffset (g : G) (P : FiniteAffineStage H) :
    RealVec (finiteAffineDim H P+finiteAffineComplementDim H P (orbitJoin A g P)) :=
  orbitAffineCoordinates A g P (leftCoordinateIncl _ _ (finiteAffineIsoCoordinates (finiteAffineMoveRestrict A g P) 0))

theorem orbit_frame_affine (g : G) (P : FiniteAffineStage H) (x : RealVec (finiteAffineDim H P)) :
    orbitAffineCoordinates A g P (leftCoordinateIncl _ _ (finiteAffineIsoCoordinates (finiteAffineMoveRestrict A g P) x)) =
      orbitFrame A g P x+orbitOffset A g P := by
  let p := finiteAffineIsoCoordinates (finiteAffineMoveRestrict A g P)
  let q := orbitAffineCoordinates A g P
  change q (leftCoordinateIncl _ _ (p x)) = _+q (leftCoordinateIncl _ _ (p 0))
  rw [realAffineIso_apply p x,map_add,realAffineIso_apply q,realAffineIso_apply q (leftCoordinateIncl _ _ (p 0)),map_add]
  change q.linearIsometryEquiv (leftCoordinateIncl _ _ (p.linearIsometryEquiv x)) +
      q.linearIsometryEquiv (leftCoordinateIncl _ _ (p 0))+q 0 =
    q.linearIsometryEquiv (leftCoordinateIncl _ _ (p.linearIsometryEquiv x))+
      (q.linearIsometryEquiv (leftCoordinateIncl _ _ (p 0))+q 0)
  abel

theorem orbitCoordinates_ambient (g : G) (P : FiniteAffineStage H) (x : RealVec (finiteAffineDim H P)) :
    (finiteAffineAdaptedChart H P (orbitJoin A g P) (orbitLeft A g P)
      (orbitFrame A g P x+orbitOffset A g P) : H) =
      affineIsometry A g (finiteAffineChart H P x) := by
  rw [← orbit_frame_affine]
  let R := orbitJoin A g P
  let Q := finiteAffineMove A g P
  let a := finiteAffineAdaptedChart H P R (orbitLeft A g P)
  let b := finiteAffineAdaptedChart H Q R (orbitRight A g P)
  let p := finiteAffineIsoCoordinates (finiteAffineMoveRestrict A g P)
  change (a (a.symm (finiteAffineChart H R ((finiteAffineChart H R).symm (b (leftCoordinateIncl _ _ (p x)))))) : H) = _
  rw [AffineIsometryEquiv.apply_symm_apply,AffineIsometryEquiv.apply_symm_apply]
  change (finiteAffineAdaptedChart H Q R (orbitRight A g P) (leftCoordinateIncl _ _ (p x)) : H) = _
  rw [finiteAffineAdaptedChart_left]
  change (finiteAffineChart H Q ((finiteAffineChart H Q).symm
    (finiteAffineMoveRestrict A g P (finiteAffineChart H P x))) : H) = _
  rw [AffineIsometryEquiv.apply_symm_apply,finiteAffineMoveRestrict_apply]

theorem orbitOffset_norm (g : G) (P : FiniteAffineStage H) :
    ‖orbitOffset A g P‖ = ‖affineIsometry A g (finiteAffineOrigin H P)-finiteAffineOrigin H P‖ := by
  let a := finiteAffineAdaptedChart H P (orbitJoin A g P) (orbitLeft A g P)
  have h := orbitCoordinates_ambient A g P (0 : RealVec (finiteAffineDim H P))
  rw [map_zero,zero_add,finiteAffineChart_apply,map_zero,Submodule.coe_zero,zero_add] at h
  have h0 : (a 0 : H) = finiteAffineOrigin H P := by
    have he := finiteAffineAdaptedChart_left H P (orbitJoin A g P) (orbitLeft A g P) (0 : RealVec (finiteAffineDim H P))
    rw [map_zero (leftCoordinateIncl _ _),finiteAffineChart_apply,map_zero (finiteAffineLinearChart H P),Submodule.coe_zero,zero_add] at he
    exact he
  rw [← dist_zero_right,← a.isometry.dist_eq,← dist_eq_norm]
  change dist (a (orbitOffset A g P) : H) (a 0 : H) = _
  rw [h,h0,dist_eq_norm]

theorem orbitFrame_norm_difference (g : G) (P : FiniteAffineStage H) (x : RealVec (finiteAffineDim H P)) :
    ‖orbitFrame A g P x-leftCoordinateIncl _ _ x‖ =
      ‖A.linear g (finiteAffineLinearChart H P x : H)-(finiteAffineLinearChart H P x : H)‖ := by
  let R := orbitJoin A g P
  let a := finiteAffineAdaptedChart H P R (orbitLeft A g P)
  let v := (finiteAffineLinearChart H P x : H)
  let u := orbitFrame A g P x
  let b := orbitOffset A g P
  let w := leftCoordinateIncl (finiteAffineDim H P) (finiteAffineComplementDim H P R) x
  have hlinear (y : RealVec (finiteAffineDim H P+finiteAffineComplementDim H P R)) :
      (a y : H) = (a.linearIsometryEquiv y : H)+finiteAffineOrigin H P := rfl
  have h₁ := orbitCoordinates_ambient A g P x
  have h₂ := orbitCoordinates_ambient A g P (0 : RealVec (finiteAffineDim H P))
  rw [map_zero (orbitFrame A g P),zero_add,finiteAffineChart_apply,map_zero (finiteAffineLinearChart H P),
    Submodule.coe_zero,zero_add] at h₂
  have h₃ := finiteAffineAdaptedChart_left H P R (orbitLeft A g P) x
  change (a (u+b) : H) = affineIsometry A g (finiteAffineChart H P x) at h₁
  change (a b : H) = affineIsometry A g (finiteAffineOrigin H P) at h₂
  change (a w : H) = finiteAffineChart H P x at h₃
  rw [hlinear,finiteAffineChart_apply,affineIsometry_apply,map_add,Submodule.coe_add,map_add] at h₁
  rw [hlinear,affineIsometry_apply] at h₂
  rw [hlinear,finiteAffineChart_apply] at h₃
  have hu : (a.linearIsometryEquiv u : H) = A.linear g v := by
    change (a.linearIsometryEquiv u : H)+(a.linearIsometryEquiv b : H)+(finiteAffineOrigin H P : H) =
      A.linear g v + A.linear g (finiteAffineOrigin H P : H)+A.cocycle g at h₁
    have he : (a.linearIsometryEquiv u : H)+((a.linearIsometryEquiv b : H)+(finiteAffineOrigin H P : H)) =
      A.linear g v+(A.linear g (finiteAffineOrigin H P : H)+A.cocycle g) := by
      simpa only [add_assoc] using h₁
    rw [h₂] at he
    exact add_right_cancel he
  have hw : (a.linearIsometryEquiv w : H) = v := add_right_cancel h₃
  change ‖u-w‖ = ‖A.linear g v-v‖
  rw [← (a.linearIsometryEquiv).norm_map (u-w),map_sub]
  change ‖(a.linearIsometryEquiv u : H)-(a.linearIsometryEquiv w : H)‖ = _
  rw [hu,hw]

end Bost.Amenable.HigsonKasparov
