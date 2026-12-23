module

public import Bost.Amenable.HigsonKasparovDenseFrames
public import Bost.Amenable.HigsonKasparovFrameExtension
public import Bost.Amenable.HigsonKasparovAffineStage

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def universalAffineData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    AffineData H (H ≃ᵃⁱ[ℝ] H) where
  linear :=
    {toFun := AffineIsometryEquiv.linearIsometryEquiv
     map_one' := by ext x; rfl
     map_mul' g h := by ext x; rfl}
  cocycle g := g 0
  cocycle_mul g h := by
    change g (h 0) = g.linearIsometryEquiv (h 0)+g 0
    have he := g.map_vadd (0 : H) (h 0)
    simpa only [vadd_eq_add,add_zero] using he

theorem universalAffineData_apply (g : H ≃ᵃⁱ[ℝ] H) (x : H) :
    affineIsometry (universalAffineData H) g x = g x := by
  rw [affineIsometry_apply]
  change g.linearIsometryEquiv x + g 0 = g x
  have he := g.map_vadd (0:H) x
  simpa only [vadd_eq_add,add_zero] using he.symm

variable (S : Submodule ℝ H) [S.HasOrthogonalProjection]

def orthogonalLinearExtension (u : S ≃ₗᵢ[ℝ] S) : H →ₗ[ℝ] H :=
  S.subtype.comp (u.toLinearEquiv.toLinearMap.comp S.orthogonalProjectionOnto.toLinearMap) +
    (LinearMap.id-S.starProjection.toLinearMap)

theorem orthogonalLinearExtension_apply (u : S ≃ₗᵢ[ℝ] S) (x : H) :
    orthogonalLinearExtension S u x = (u (S.orthogonalProjectionOnto x) : H)+(x-S.starProjection x) := rfl

theorem orthogonalLinearExtension_on (u : S ≃ₗᵢ[ℝ] S) (x : S) :
    orthogonalLinearExtension S u x = u x := by
  have hp := S.orthogonalProjectionOnto_mem_subspace_eq_self x
  have hp' := S.starProjection_eq_self_iff.mpr x.property
  rw [orthogonalLinearExtension_apply,hp,hp',sub_self,add_zero]

theorem orthogonalLinearExtension_projection (u : S ≃ₗᵢ[ℝ] S) (x : H) :
    S.orthogonalProjectionOnto (orthogonalLinearExtension S u x) = u (S.orthogonalProjectionOnto x) := by
  rw [orthogonalLinearExtension_apply,map_add,map_sub,S.orthogonalProjectionOnto_mem_subspace_eq_self]
  change u (S.orthogonalProjectionOnto x)+(S.orthogonalProjectionOnto x-
    S.orthogonalProjectionOnto ((S.orthogonalProjectionOnto x : S) : H)) = _
  rw [S.orthogonalProjectionOnto_mem_subspace_eq_self,sub_self,add_zero]

theorem orthogonalLinearExtension_norm (u : S ≃ₗᵢ[ℝ] S) (x : H) :
    ‖orthogonalLinearExtension S u x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [orthogonalLinearExtension_apply,norm_add_sq_real]
  have h₁ : ⟪(u (S.orthogonalProjectionOnto x) : H),x-S.starProjection x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (S.sub_starProjection_mem_orthogonal x) _ (u _).property
  have h₂ : ⟪S.starProjection x,x-S.starProjection x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (S.sub_starProjection_mem_orthogonal x) _ (S.orthogonalProjectionOnto x).property
  have he : x = S.starProjection x+(x-S.starProjection x) := by abel
  rw [h₁,mul_zero,add_zero]
  change ‖u (S.orthogonalProjectionOnto x)‖^2+‖x-S.starProjection x‖^2 = _
  rw [u.norm_map]
  have hsq : ‖S.starProjection x+(x-S.starProjection x)‖^2 = ‖S.starProjection x‖^2+‖x-S.starProjection x‖^2 := by
    rw [norm_add_sq_real,h₂,mul_zero,add_zero]
  rw [← he] at hsq
  exact hsq.symm

def orthogonalIsometricExtension (u : S ≃ₗᵢ[ℝ] S) : H ≃ₗᵢ[ℝ] H where
  toLinearEquiv :=
    {orthogonalLinearExtension S u with
      invFun := orthogonalLinearExtension S u.symm
      left_inv x := by
        change orthogonalLinearExtension S u.symm (orthogonalLinearExtension S u x) = x
        rw [orthogonalLinearExtension_apply,orthogonalLinearExtension_projection,u.symm_apply_apply]
        have he : S.starProjection (orthogonalLinearExtension S u x) = (u (S.orthogonalProjectionOnto x) : H) :=
          congrArg Subtype.val (orthogonalLinearExtension_projection S u x)
        rw [he,orthogonalLinearExtension_apply]
        change S.starProjection x+((u (S.orthogonalProjectionOnto x) : H)+(x-S.starProjection x)-
          (u (S.orthogonalProjectionOnto x) : H)) = x
        abel
      right_inv x := by
        change orthogonalLinearExtension S u (orthogonalLinearExtension S u.symm x) = x
        rw [orthogonalLinearExtension_apply,orthogonalLinearExtension_projection,u.apply_symm_apply]
        have he : S.starProjection (orthogonalLinearExtension S u.symm x) = (u.symm (S.orthogonalProjectionOnto x) : H) :=
          congrArg Subtype.val (orthogonalLinearExtension_projection S u.symm x)
        rw [he,orthogonalLinearExtension_apply]
        change S.starProjection x+((u.symm (S.orthogonalProjectionOnto x) : H)+(x-S.starProjection x)-
          (u.symm (S.orthogonalProjectionOnto x) : H)) = x
        abel}
  norm_map' := orthogonalLinearExtension_norm S u

theorem orthogonalIsometricExtension_on (u : S ≃ₗᵢ[ℝ] S) (x : S) :
    orthogonalIsometricExtension S u x = u x := orthogonalLinearExtension_on S u x

variable {S}

theorem exists_coordinate_isometry_of_frames {m n : ℕ} (v w : Fin m → RealVec (m+n))
    (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w) :
    ∃ u : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n), ∀ i, u (v i) = w i := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let L := b.constr ℝ v
  let M := b.constr ℝ w
  have hLv (i : Fin m) : L (b i) = v i := b.constr_basis ℝ _ i
  have hMw (i : Fin m) : M (b i) = w i := b.constr_basis ℝ _ i
  have hb : Orthonormal ℝ b := (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal
  have hl : Orthonormal ℝ (L ∘ b) := by
    rw [show L ∘ b = v from funext hLv]
    exact hv
  have hm : Orthonormal ℝ (M ∘ b) := by
    rw [show M ∘ b = w from funext hMw]
    exact hw
  let Le : RealVec m →ₗᵢ[ℝ] RealVec (m+n) := L.isometryOfOrthonormal (v:=b) hb hl
  let Me : RealVec m →ₗᵢ[ℝ] RealVec (m+n) := M.isometryOfOrthonormal (v:=b) hb hm
  obtain ⟨U,hU⟩ := exists_frame_extension Le
  obtain ⟨V,hV⟩ := exists_frame_extension Me
  refine ⟨U.symm.trans V,?_⟩
  intro i
  have hvU := hU (EuclideanSpace.single i (1:ℝ))
  have hwV := hV (EuclideanSpace.single i (1:ℝ))
  have hb_i : b i = EuclideanSpace.single i (1:ℝ) := by simp only [b,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rw [← hb_i] at hvU hwV
  change U (leftCoordinateIncl m n (b i)) = L (b i) at hvU
  change V (leftCoordinateIncl m n (b i)) = M (b i) at hwV
  rw [hLv] at hvU
  rw [hMw] at hwV
  change V (U.symm (v i)) = w i
  rw [← hvU,LinearIsometryEquiv.symm_apply_apply,hwV]

theorem exists_finite_isometry_of_frames [FiniteDimensional ℝ H] {m : ℕ} (v w : Fin m → H)
    (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w) :
    ∃ u : H ≃ₗᵢ[ℝ] H, ∀ i, u (v i) = w i := by
  let d := Module.finrank ℝ H
  have hd : m ≤ d := by
    have he := hv.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_fin] at he
  let n := d-m
  have hdim : m+n = d := Nat.add_sub_of_le hd
  let e : H ≃ₗᵢ[ℝ] RealVec (m+n) := (stdOrthonormalBasis ℝ H).repr.trans
    (coordinateCast hdim.symm).linearIsometryEquiv
  obtain ⟨U,hU⟩ := exists_coordinate_isometry_of_frames (e ∘ v) (e ∘ w)
    (hv.comp_linearIsometryEquiv e) (hw.comp_linearIsometryEquiv e)
  refine ⟨(e.trans U).trans e.symm,?_⟩
  intro i
  apply e.injective
  change e (e.symm (U (e (v i)))) = e (w i)
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hU i

theorem exists_orthogonal_isometry_of_frames {m : ℕ} (v w : Fin m → H)
    (hv : Orthonormal ℝ v) (hw : Orthonormal ℝ w) :
    ∃ u : H ≃ₗᵢ[ℝ] H, ∀ i, u (v i) = w i := by
  let F := Submodule.span ℝ (range v ∪ range w)
  let _ : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ ((finite_range v).union (finite_range w))
  let v' (i : Fin m) : F := ⟨v i,Submodule.subset_span (Or.inl (mem_range_self i))⟩
  let w' (i : Fin m) : F := ⟨w i,Submodule.subset_span (Or.inr (mem_range_self i))⟩
  have hv' : Orthonormal ℝ v' := hv
  have hw' : Orthonormal ℝ w' := hw
  obtain ⟨u,hu⟩ := exists_finite_isometry_of_frames v' w' hv' hw'
  refine ⟨orthogonalIsometricExtension F u,?_⟩
  intro i
  change orthogonalIsometricExtension F u (v' i) = (w' i : H)
  rw [orthogonalIsometricExtension_on,hu]

end Bost.Amenable.HigsonKasparov
