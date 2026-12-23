module

public import Bost.Amenable.HigsonKasparovAffineCenterLimit

@[expose] public noncomputable section

open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Group G] (A : AffineData H G)

omit [CompleteSpace H] in
theorem affineLinear_inv (g : G) : A.linear g⁻¹ = (A.linear g).symm := map_inv A.linear g

omit [CompleteSpace H] in
theorem affineCocycle_inv (g : G) : A.cocycle g⁻¹ = -(A.linear g).symm (A.cocycle g) := by
  have h := A.cocycle_mul g⁻¹ g
  rw [inv_mul_cancel,cocycle_one,affineLinear_inv] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem centerAction_inverse_projection (g : G) (z : Center H) :
    centerAction H A g⁻¹ z = affineCenterProjection (A.linear g).toLinearIsometry (A.cocycle g) z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · apply WeakDual.toStrongDual.injective
      ext x
      change rotate H A g⁻¹ z.val.1.1 x =
        (affineCenterProjection (A.linear g).toLinearIsometry (A.cocycle g) z).val.1.1 x
      rw [rotate_apply,affineCenterProjection_first,affineLinear_inv,LinearIsometryEquiv.symm_symm]
      rfl
    · apply WeakDual.toStrongDual.injective
      ext x
      change move H A g⁻¹ z.val.1.2 x =
        (affineCenterProjection (A.linear g).toLinearIsometry (A.cocycle g) z).val.1.2 x
      rw [move_apply,affineCenterProjection_second,affineLinear_inv,LinearIsometryEquiv.symm_symm,
        affineCocycle_inv,inner_neg_left,← (A.linear g).inner_map_map ((A.linear g).symm (A.cocycle g)) x,
        LinearIsometryEquiv.apply_symm_apply,sub_eq_add_neg]
      rfl
  · change height H (centerAction H A g⁻¹ z) =
      height H (affineCenterProjection (A.linear g).toLinearIsometry (A.cocycle g) z)
    rw [centerAction_height,affineCenterProjection_height,affineLinear_inv,LinearIsometryEquiv.symm_symm,
      affineCocycle_inv,map_neg,LinearIsometryEquiv.apply_symm_apply,map_neg,norm_neg,(A.linear g).symm.norm_map]
    ring

def centerPullAction (g : G) : C₀(Center H,ℂ) →⋆ₙₐ[ℂ] C₀(Center H,ℂ) :=
  affineCenterPullHom (A.linear g).toLinearIsometry (A.cocycle g)

theorem centerPullAction_apply (g : G) (f : C₀(Center H,ℂ)) (z : Center H) :
    centerPullAction A g f z = f (centerAction H A g⁻¹ z) := by
  rw [centerAction_inverse_projection]
  rfl

theorem centerPullAction_one (f : C₀(Center H,ℂ)) : centerPullAction A 1 f = f := by
  let _ : MulAction G (Center H) := centerMulAction H A
  apply ZeroAtInftyContinuousMap.ext
  intro z
  rw [centerPullAction_apply,inv_one]
  change f ((1 : G) • z) = f z
  rw [one_smul]

theorem centerPullAction_mul (g h : G) (f : C₀(Center H,ℂ)) :
    centerPullAction A (g*h) f = centerPullAction A g (centerPullAction A h f) := by
  let _ : MulAction G (Center H) := centerMulAction H A
  apply ZeroAtInftyContinuousMap.ext
  intro z
  rw [centerPullAction_apply,centerPullAction_apply,centerPullAction_apply,mul_inv_rev]
  change f ((h⁻¹*g⁻¹) • z) = f (h⁻¹ • (g⁻¹ • z))
  rw [mul_smul]

def moveStageCoordinate (g : G) (P : FiniteAffineStage H) :=
  finiteAffineIsoCoordinates (finiteAffineMoveRestrict A g P)

omit [CompleteSpace H] in
theorem moveStageCoordinate_intrinsic (g : G) (P : FiniteAffineStage H) (x : RealVec (finiteAffineDim H P)) :
    finiteAffineIncl H (finiteAffineMove A g P) (moveStageCoordinate A g P x)+
      (finiteAffineOrigin H (finiteAffineMove A g P) : H) =
    A.linear g (finiteAffineIncl H P x + (finiteAffineOrigin H P : H))+A.cocycle g := by
  change (finiteAffineChart H (finiteAffineMove A g P) (moveStageCoordinate A g P x) : H) =
    affineIsometry A g (finiteAffineChart H P x)
  change (finiteAffineChart H (finiteAffineMove A g P) ((finiteAffineChart H (finiteAffineMove A g P)).symm
    (finiteAffineMoveRestrict A g P (finiteAffineChart H P x))) : H) = _
  rw [AffineIsometryEquiv.apply_symm_apply,finiteAffineMoveRestrict_apply]

omit [CompleteSpace H] in
theorem moveStageCoordinate_offset (g : G) (P : FiniteAffineStage H) :
    finiteAffineIncl H (finiteAffineMove A g P) (moveStageCoordinate A g P 0)+
      (finiteAffineOrigin H (finiteAffineMove A g P) : H) =
    A.linear g (finiteAffineOrigin H P : H)+A.cocycle g := by
  have h := moveStageCoordinate_intrinsic A g P 0
  rw [map_zero (finiteAffineIncl H P),zero_add] at h
  exact h

omit [CompleteSpace H] in
theorem moveStageCoordinate_linear (g : G) (P : FiniteAffineStage H) :
    (finiteAffineIncl H (finiteAffineMove A g P)).comp (moveStageCoordinate A g P).linearIsometryEquiv.toLinearIsometry =
      (A.linear g).toLinearIsometry.comp (finiteAffineIncl H P) := by
  apply LinearIsometry.ext
  intro x
  let Q := finiteAffineMove A g P
  let p := moveStageCoordinate A g P
  have h := moveStageCoordinate_intrinsic A g P x
  have h₀ := moveStageCoordinate_offset A g P
  change finiteAffineIncl H Q (p x)+(finiteAffineOrigin H Q : H) =
    A.linear g (finiteAffineIncl H P x+(finiteAffineOrigin H P : H))+A.cocycle g at h
  rw [realAffineIso_apply,map_add,add_assoc,map_add,add_assoc,h₀] at h
  exact add_right_cancel h

theorem finiteAffineCenterHom_move (g : G) (P : FiniteAffineStage H) (f : FiniteCenterStage H P) :
    centerPullAction A g (finiteAffineCenterHom H P f) =
      finiteAffineCenterHom H (finiteAffineMove A g P)
        (affineCenterPullHom (moveStageCoordinate A g P).linearIsometryEquiv.toLinearIsometry
          (moveStageCoordinate A g P 0) f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro z
  change f (affineCenterProjection (finiteAffineIncl H P) (finiteAffineOrigin H P : H)
    (affineCenterProjection (A.linear g).toLinearIsometry (A.cocycle g) z)) =
    f (affineCenterProjection (moveStageCoordinate A g P).linearIsometryEquiv.toLinearIsometry
      (moveStageCoordinate A g P 0) (finiteAffineCenterProjection H (finiteAffineMove A g P) z))
  rw [finiteAffineCenterProjection,affineCenterProjection_comp,affineCenterProjection_comp,
    moveStageCoordinate_linear,moveStageCoordinate_offset]
  rfl

theorem hilbertAlgebraCentralHom_move_stage (g : G) (P : FiniteAffineStage H) (f : FiniteCenterStage H P) :
    hilbertAlgebraAction A g (hilbertAlgebraCentralHom H (finiteAffineCenterHom H P f)) =
      hilbertAlgebraCentralHom H (centerPullAction A g (finiteAffineCenterHom H P f)) := by
  rw [hilbertAlgebraCentralHom_stage,hilbertAlgebraAction_stage,finiteAffineCenterHom_move,
    hilbertAlgebraCentralHom_stage]
  change hilbertStageInclude H (finiteAffineMove A g P) (stageOfAffineIso (moveStageCoordinate A g P) (stageCenterFunction f)) = _
  rw [stageOfAffineIso_center]

theorem hilbertAlgebraCentralHom_equivariant (g : G) (f : C₀(Center H,ℂ)) :
    hilbertAlgebraAction A g (hilbertAlgebraCentralHom H f) =
      hilbertAlgebraCentralHom H (centerPullAction A g f) := by
  have hF : Continuous (hilbertAlgebraCentralHom H) :=
    AlgebraCompletion.continuous_of_contracting (A:=C₀(Center H,ℂ)) (B:=HilbertAlgebra H) _
      (NonUnitalStarAlgHom.norm_apply_le (A:=C₀(Center H,ℂ)) (B:=HilbertAlgebra H) _)
  have hC : Continuous (centerPullAction A g) :=
    AlgebraCompletion.continuous_of_contracting (A:=C₀(Center H,ℂ)) (B:=C₀(Center H,ℂ)) _
      (NonUnitalStarAlgHom.norm_apply_le (A:=C₀(Center H,ℂ)) (B:=C₀(Center H,ℂ)) _)
  have hc : IsClosed {f : C₀(Center H,ℂ) | hilbertAlgebraAction A g (hilbertAlgebraCentralHom H f) =
      hilbertAlgebraCentralHom H (centerPullAction A g f)} :=
    isClosed_eq ((hilbertAlgebraAction A).isometry g |>.continuous.comp hF) (hF.comp hC)
  apply hc.closure_subset_iff.mpr _ ((dense_affineCenterAlgebra H) f)
  intro z hz
  rw [affineCenterAlgebra,NonUnitalStarSubalgebra.coe_iSup_of_directed (affineCenterAlgebra_directed H)] at hz
  obtain ⟨P,hP⟩ := Set.mem_iUnion.mp hz
  obtain ⟨v,rfl⟩ := (finiteAffineCenterHom H P).mem_range.mp hP
  exact hilbertAlgebraCentralHom_move_stage A g P v

end Bost.Amenable.HigsonKasparov
