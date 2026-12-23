module

public import Bost.Amenable.HigsonKasparovBottDirac
public import Bost.Amenable.HigsonKasparovCompression

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Split

variable (V W : Submodule ℝ H) [FiniteDimensional ℝ W] (hVW : V ≤ W)

include hVW in
theorem starProjection_mem_compressGap (x : Vᗮ) : W.starProjection (x:H) ∈ Vᗮ ⊓ W := by
  refine ⟨?_,W.starProjection_apply_mem _⟩
  have h : (x:H)-W.starProjection x ∈ Vᗮ :=
    Submodule.orthogonal_le hVW (W.sub_starProjection_mem_orthogonal _)
  have h' := Vᗮ.sub_mem x.property h
  rwa [sub_sub_cancel] at h'

def orthogonalSplit : Vᗮ ≃ₗᵢ[ℝ] WithLp 2 (Wᗮ × ↥(Vᗮ ⊓ W)) where
  toFun x := WithLp.toLp 2 (⟨(x:H)-W.starProjection x,W.sub_starProjection_mem_orthogonal _⟩,
    ⟨W.starProjection x,starProjection_mem_compressGap V W hVW x⟩)
  map_add' x y := by
    rw [← WithLp.toLp_add,Prod.mk_add_mk]
    refine congrArg (WithLp.toLp 2) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change ((x:H)+y)-W.starProjection ((x:H)+y)=
        ((x:H)-W.starProjection x)+((y:H)-W.starProjection y)
      rw [map_add]
      abel
    · change W.starProjection ((x:H)+y)=W.starProjection x+W.starProjection y
      rw [map_add]
  map_smul' c x := by
    rw [RingHom.id_apply,← WithLp.toLp_smul,Prod.smul_mk]
    refine congrArg (WithLp.toLp 2) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change c • (x:H)-W.starProjection (c • (x:H))=c • ((x:H)-W.starProjection x)
      rw [map_smul,smul_sub]
    · change W.starProjection (c • (x:H))=c • W.starProjection x
      rw [map_smul]
  invFun y := ⟨(y.fst:H)+y.snd,
    Vᗮ.add_mem (Submodule.orthogonal_le hVW y.fst.property) y.snd.property.1⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv y := by
    have h₁ : W.starProjection (y.fst:H)=0 :=
      W.starProjection_apply_eq_zero_iff.mpr y.fst.property
    have h₂ : W.starProjection (y.snd:H)=y.snd :=
      W.starProjection_eq_self_iff.mpr y.snd.property.2
    have h₃ : W.starProjection ((y.fst:H)+y.snd)=y.snd := by rw [map_add,h₁,h₂,zero_add]
    refine WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext ?_) (Subtype.ext h₃))
    change (y.fst:H)+y.snd-W.starProjection ((y.fst:H)+y.snd)=y.fst
    rw [h₃,add_sub_cancel_right]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(x:H)-W.starProjection x‖^2+‖W.starProjection (x:H)‖^2=‖(x:H)‖^2
    have h : ⟪(x:H)-W.starProjection x,W.starProjection x⟫_ℝ=0 :=
      Submodule.inner_left_of_mem_orthogonal (W.starProjection_apply_mem _)
        (W.sub_starProjection_mem_orthogonal _)
    have h' := norm_add_sq_real ((x:H)-W.starProjection x) (W.starProjection (x:H))
    rw [h,mul_zero,add_zero,sub_add_cancel] at h'
    exact h'.symm

theorem coe_orthogonalSplit_symm (y : WithLp 2 (Wᗮ × ↥(Vᗮ ⊓ W))) :
    (((orthogonalSplit V W hVW).symm y : Vᗮ) : H)=(y.fst:H)+y.snd := rfl

include hVW in
theorem starProjection_compressGap [FiniteDimensional ℝ V] (x : Vᗮ) :
    (Vᗮ ⊓ W).starProjection (x:H)=W.starProjection (x:H) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (starProjection_mem_compressGap V W hVW x) fun w hw => ?_
  exact Submodule.inner_left_of_mem_orthogonal hw.2 (W.sub_starProjection_mem_orthogonal _)

end Split

def zeroDiagonalization (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] : Diagonalization (⊤ : Submodule ℝ K)
      (0 : (⊤ : Submodule ℝ K) →ₗ[ℝ] K) (Fin (Module.finrank ℝ K)) where
  basis := (stdOrthonormalBasis ℝ K).toHilbertBasis
  weight _ := 0
  mem _ := trivial
  eigen _ := by rw [LinearMap.zero_apply,zero_smul]
  symmetric x y := by rw [LinearMap.zero_apply,LinearMap.zero_apply,inner_zero_left,inner_zero_right]

namespace CompactWeight

variable [CompleteSpace H] (h : CompactWeight H) (V W : Submodule ℝ H) [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] (hVW : V ≤ W) (hW : Vᗮ ⊓ W ≤ h.domain)

def gapWeight : ↥(Vᗮ ⊓ W) →L[ℝ] Vᗮ :=
  (Vᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ h.weight ∘ₗ
    Submodule.inclusion hW).toContinuousLinearMap

omit [CompleteSpace H] in
theorem inner_gapWeight (w : ↥(Vᗮ ⊓ W)) (z : Vᗮ) :
    ⟪h.gapWeight V W hW w,z⟫_ℝ=⟪h.weight ⟨w,hW w.property⟩,(z:H)⟫_ℝ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z _

def gapCoordinate : Vᗮ →L[ℝ] ↥(Vᗮ ⊓ W) :=
  (Vᗮ ⊓ W).orthogonalProjectionOnto.comp Vᗮ.subtypeL

omit [CompleteSpace H] [FiniteDimensional ℝ V] in
theorem gapCoordinate_eq_zero (x : Vᗮ) (hx : (x:H) ∈ Wᗮ) : gapCoordinate V W x=0 := by
  have h : (x:H) ∈ (Vᗮ ⊓ W)ᗮ := Submodule.orthogonal_le inf_le_right hx
  unfold gapCoordinate
  rw [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply]
  exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal h

def gapInclusion : ↥(Vᗮ ⊓ W) →L[ℝ] Vᗮ :=
  (Vᗮ ⊓ W).subtypeL.codRestrict Vᗮ fun w => w.property.1

def gapBlock : Vᗮ →L[ℝ] Vᗮ := (h.gapWeight V W hW).comp (gapCoordinate V W)

def gapProjection : Vᗮ →L[ℝ] Vᗮ := (gapInclusion V W).comp (gapCoordinate V W)

def compressError : Vᗮ →L[ℝ] Vᗮ :=
  h.gapBlock V W hW+adjoint (h.gapBlock V W hW)-
    (adjoint (h.gapBlock V W hW)).comp (gapProjection V W)

theorem compressError_apply (x : Vᗮ) :
    h.compressError V W hW x=h.gapBlock V W hW x+adjoint (h.gapBlock V W hW) x-
      adjoint (h.gapBlock V W hW) (gapProjection V W x) := rfl

omit [CompleteSpace H] [FiniteDimensional ℝ V] in
theorem inner_gapProjection (x y : Vᗮ) :
    ⟪gapProjection V W x,y⟫_ℝ=⟪x,gapProjection V W y⟫_ℝ := by
  change ⟪(Vᗮ ⊓ W).starProjection (x:H),(y:H)⟫_ℝ=⟪(x:H),(Vᗮ ⊓ W).starProjection (y:H)⟫_ℝ
  exact (Vᗮ ⊓ W).inner_starProjection_left_eq_right _ _

omit [CompleteSpace H] in
theorem inner_gapProjection_block (x y : Vᗮ) :
    ⟪gapProjection V W (h.gapBlock V W hW x),y⟫_ℝ=
      ⟪x,gapProjection V W (h.gapBlock V W hW y)⟫_ℝ := by
  rw [inner_gapProjection,real_inner_comm (gapProjection V W (h.gapBlock V W hW y)) x,
    inner_gapProjection]
  change ⟪h.gapWeight V W hW (gapCoordinate V W x),gapInclusion V W (gapCoordinate V W y)⟫_ℝ=
    ⟪h.gapWeight V W hW (gapCoordinate V W y),gapInclusion V W (gapCoordinate V W x)⟫_ℝ
  rw [inner_gapWeight,inner_gapWeight]
  change ⟪h.weight _,((gapCoordinate V W y : ↥(Vᗮ ⊓ W)) : H)⟫_ℝ=
    ⟪h.weight _,((gapCoordinate V W x : ↥(Vᗮ ⊓ W)) : H)⟫_ℝ
  rw [real_inner_comm]
  exact (h.weight_symmetric ⟨_,hW (gapCoordinate V W y).property⟩
    ⟨_,hW (gapCoordinate V W x).property⟩).symm

theorem inner_compressError (x y : Vᗮ) :
    ⟪h.compressError V W hW x,y⟫_ℝ=⟪x,h.compressError V W hW y⟫_ℝ := by
  let B := h.gapBlock V W hW
  let Q := gapProjection V W
  change ⟪B x+adjoint B x-adjoint B (Q x),y⟫_ℝ=⟪x,B y+adjoint B y-adjoint B (Q y)⟫_ℝ
  have h₁ : ⟪adjoint B (Q x),y⟫_ℝ=⟪x,Q (B y)⟫_ℝ := by
    rw [adjoint_inner_left]
    exact inner_gapProjection V W x (B y)
  have h₂ : ⟪x,adjoint B (Q y)⟫_ℝ=⟪Q (B x),y⟫_ℝ := by
    rw [adjoint_inner_right]
    exact (inner_gapProjection V W (B x) y).symm
  have h₃ : ⟪Q (B x),y⟫_ℝ=⟪x,Q (B y)⟫_ℝ := h.inner_gapProjection_block V W hW x y
  rw [inner_sub_left,inner_add_left,inner_sub_right,inner_add_right,h₁,h₂,h₃,
    adjoint_inner_left,adjoint_inner_right,add_comm ⟪B x,y⟫_ℝ]

theorem compressError_selfAdjoint : IsSelfAdjoint (h.compressError V W hW) :=
  isSelfAdjoint_iff_isSymmetric.mpr (h.inner_compressError V W hW)

end CompactWeight

end Bost.Amenable.HigsonKasparov
