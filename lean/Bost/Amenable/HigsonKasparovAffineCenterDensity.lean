module

public import Bost.Amenable.HigsonKasparovAffineCenterTransition
public import Bost.Amenable.HigsonKasparovAmbientCenter

@[expose] public noncomputable section

open Set Topology
open scoped ZeroAtInfty InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem surjective_affineCenterProjection (i : V →ₗᵢ[ℝ] H) (a : H) :
    Function.Surjective (affineCenterProjection i a) := by
  let L := i.toContinuousLinearMap
  have hL (v : V) : L.adjoint (i v) = v := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact i.inner_map_map v w
  have hnorm : ‖L.adjoint‖ ≤ 1 :=
    (ContinuousLinearMap.adjoint.norm_map L).trans_le (LinearIsometry.norm_toContinuousLinearMap_le i)
  exact (surjective_centerProjection i L.adjoint hL hnorm).comp (translateCenter (-a)).surjective

theorem norm_affineCenterPullHom (i : V →ₗᵢ[ℝ] H) (a : H) (f : C₀(Center V,ℂ)) :
    ‖affineCenterPullHom i a f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z => f.toBCF.norm_coe_le_norm _
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro z
    obtain ⟨w,rfl⟩ := surjective_affineCenterProjection i a z
    exact (affineCenterPullHom i a f).toBCF.norm_coe_le_norm w

variable (H)

def affineOriginStage : FiniteAffineStage H :=
  ⟨affineSpan ℝ ({0} : Set H),⟨⟨⟨0,mem_affineSpan ℝ (mem_singleton _)⟩⟩,inferInstance⟩⟩

omit [CompleteSpace H] in
theorem affineOriginStage_origin : (finiteAffineOrigin H (affineOriginStage H) : H) = 0 := by
  have h := (finiteAffineOrigin H (affineOriginStage H)).property
  change (finiteAffineOrigin H (affineOriginStage H) : H) ∈ affineSpan ℝ ({0} : Set H) at h
  exact (AffineSubspace.mem_affineSpan_singleton ℝ H).mp h

def affineLineStage (x : H) : FiniteAffineStage H :=
  ⟨affineSpan ℝ ({0,x} : Set H),⟨⟨⟨0,left_mem_affineSpan_pair ℝ 0 x⟩⟩,inferInstance⟩⟩

omit [CompleteSpace H] in
theorem affineLineStage_direction (x : H) : x ∈ (affineLineStage H x).val.direction := by
  have h₀ : (0 : H) ∈ (affineLineStage H x).val := left_mem_affineSpan_pair ℝ 0 x
  have hx : x ∈ (affineLineStage H x).val := right_mem_affineSpan_pair ℝ 0 x
  simpa only [vsub_eq_sub,sub_zero] using AffineSubspace.vsub_mem_direction hx h₀

theorem finiteAffineCenterProjection_separates {z w : Center H} (h : z ≠ w) :
    ∃ P : FiniteAffineStage H, finiteAffineCenterProjection H P z ≠ finiteAffineCenterProjection H P w := by
  by_contra! he
  apply h
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · apply WeakDual.toStrongDual.injective
      ext x
      let P := affineLineStage H x
      let v : P.val.direction := ⟨x,affineLineStage_direction H x⟩
      let y := (finiteAffineLinearChart H P).symm v
      have hy : finiteAffineIncl H P y = x :=
        congrArg Subtype.val ((finiteAffineLinearChart H P).apply_symm_apply v)
      have hx := congrArg (fun q : Center (RealVec (finiteAffineDim H P)) => q.val.1.1 y) (he P)
      change (affineCenterProjection (finiteAffineIncl H P) (finiteAffineOrigin H P : H) z).val.1.1 y =
        (affineCenterProjection (finiteAffineIncl H P) (finiteAffineOrigin H P : H) w).val.1.1 y at hx
      rw [affineCenterProjection_first,affineCenterProjection_first,hy] at hx
      exact hx
    · apply WeakDual.toStrongDual.injective
      ext x
      let P := affineLineStage H x
      let v : P.val.direction := ⟨x,affineLineStage_direction H x⟩
      let y := (finiteAffineLinearChart H P).symm v
      have hy : finiteAffineIncl H P y = x :=
        congrArg Subtype.val ((finiteAffineLinearChart H P).apply_symm_apply v)
      have hx := congrArg (fun q : Center (RealVec (finiteAffineDim H P)) => q.val.1.2 y) (he P)
      change (affineCenterProjection (finiteAffineIncl H P) (finiteAffineOrigin H P : H) z).val.1.2 y =
        (affineCenterProjection (finiteAffineIncl H P) (finiteAffineOrigin H P : H) w).val.1.2 y at hx
      rw [affineCenterProjection_second,affineCenterProjection_second,hy] at hx
      exact sub_left_inj.mp hx
  · have hx := congrArg (height (RealVec (finiteAffineDim H (affineOriginStage H)))) (he (affineOriginStage H))
    rw [finiteAffineCenterProjection,affineCenterProjection_height,affineCenterProjection_height,affineOriginStage_origin] at hx
    change height H z = height H w
    simpa only [map_zero,mul_zero,sub_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using hx

abbrev FiniteCenterStage (P : FiniteAffineStage H) := C₀(Center (RealVec (finiteAffineDim H P)),ℂ)

def affineCenterSystem (P Q : FiniteAffineStage H) (h : P ≤ Q) :
    FiniteCenterStage H P →⋆ₙₐ[ℂ] FiniteCenterStage H Q :=
  affineCenterPullHom (finiteStageEmbedding h) (finiteStageOffset h)

omit [CompleteSpace H] in
theorem norm_affineCenterSystem (P Q : FiniteAffineStage H) (h : P ≤ Q) (f : FiniteCenterStage H P) :
    ‖affineCenterSystem H P Q h f‖ = ‖f‖ :=
  norm_affineCenterPullHom _ _ f

theorem finiteAffineCenterHom_compatible (P Q : FiniteAffineStage H) (h : P ≤ Q) (f : FiniteCenterStage H P) :
    finiteAffineCenterHom H Q (affineCenterSystem H P Q h f) = finiteAffineCenterHom H P f := by
  apply ZeroAtInftyContinuousMap.ext
  intro z
  change f (affineCenterProjection (finiteStageEmbedding h) (finiteStageOffset h) (finiteAffineCenterProjection H Q z)) =
    f (finiteAffineCenterProjection H P z)
  rw [finiteAffineCenterProjection_compatible]

theorem norm_finiteAffineCenterHom (P : FiniteAffineStage H) (f : FiniteCenterStage H P) :
    ‖finiteAffineCenterHom H P f‖ = ‖f‖ :=
  norm_affineCenterPullHom _ _ f

theorem finiteAffineCenterHom_injective (P : FiniteAffineStage H) :
    Function.Injective (finiteAffineCenterHom H P) :=
  (AddMonoidHomClass.isometry_of_norm (finiteAffineCenterHom H P) (norm_finiteAffineCenterHom H P)).injective

def affineCenterAlgebra : NonUnitalStarSubalgebra ℂ C₀(Center H,ℂ) :=
  ⨆ P, (finiteAffineCenterHom H P).range

theorem affineCenterAlgebra_directed : Directed (· ≤ ·) (fun P => (finiteAffineCenterHom H P).range) := by
  apply Monotone.directed_le
  intro P Q h f hf
  obtain ⟨g,rfl⟩ := (finiteAffineCenterHom H P).mem_range.mp hf
  exact ⟨affineCenterSystem H P Q h g,finiteAffineCenterHom_compatible H P Q h g⟩

theorem dense_affineCenterAlgebra : Dense (affineCenterAlgebra H : Set C₀(Center H,ℂ)) := by
  apply dense_nonunitalStarSubalgebra
  · intro z w h
    obtain ⟨P,hP⟩ := finiteAffineCenterProjection_separates H h
    obtain ⟨f,hf⟩ := exists_c0_center_separation hP
    exact ⟨finiteAffineCenterHom H P f,le_iSup (fun Q => (finiteAffineCenterHom H Q).range) P
      ((finiteAffineCenterHom H P).mem_range_self f),hf⟩
  · intro z
    let P := affineOriginStage H
    obtain ⟨f,hf⟩ := exists_centerFunction_one (finiteAffineCenterProjection H P z)
    refine ⟨finiteAffineCenterHom H P f,le_iSup (fun Q => (finiteAffineCenterHom H Q).range) P
      ((finiteAffineCenterHom H P).mem_range_self f),?_⟩
    change f (finiteAffineCenterProjection H P z) ≠ 0
    rw [hf]
    exact one_ne_zero

end Bost.Amenable.HigsonKasparov
