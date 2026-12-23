module

public import Bost.Amenable.HigsonKasparovAffineStage
public import Bost.Amenable.HigsonKasparovCenterTransition
public import Bost.Amenable.HigsonKasparovProper

@[expose] public noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def translationData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    AffineData H (Multiplicative H) where
  linear := 1
  cocycle g := g.toAdd
  cocycle_mul g h := by
    change (g*h).toAdd = h.toAdd+g.toAdd
    rw [← add_comm]
    rfl

def translateCenterMap (a : H) : Center H → Center H :=
  centerAction H (translationData H) (Multiplicative.ofAdd a)

theorem translateCenterMap_first (a : H) (z : Center H) : (translateCenterMap a z).val.1.1 = z.val.1.1 := by
  change weakVector H (strongVector H z.val.1.1) = z.val.1.1
  exact weakVector_strongVector _ _

theorem translateCenterMap_second_apply (a : H) (z : Center H) (x : H) :
    (translateCenterMap a z).val.1.2 x = z.val.1.2 x + ⟪a,x⟫_ℝ := by
  change weakVector H (strongVector H z.val.1.2+a) x = _
  rw [weakVector_apply,inner_add_left,strongVector_inner]

theorem translateCenterMap_height (a : H) (z : Center H) :
    height H (translateCenterMap a z) = height H z+2*z.val.1.2 a+‖a‖^2 :=
  centerAction_height H (translationData H) (Multiplicative.ofAdd a) z

theorem continuous_translateCenterMap (a : H) : Continuous (translateCenterMap a) := by
  have h₁ : Continuous (fun z : Center H => z.val.1.1) := continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  have h₂ : Continuous (fun z : Center H => z.val.1.2) := continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  have hp : Continuous (fun z : Center H => (translateCenterMap a z).val.1.1) := by
    simpa only [translateCenterMap_first] using h₁
  have hq : Continuous (fun z : Center H => (translateCenterMap a z).val.1.2) := by
    apply WeakDual.continuous_of_continuous_eval
    intro x
    simp only [translateCenterMap_second_apply]
    exact ((WeakDual.eval_continuous x).comp h₂).add continuous_const
  have hr : Continuous (fun z : Center H => height H (translateCenterMap a z)) := by
    simp only [translateCenterMap_height]
    exact ((continuous_height H).add (continuous_const.mul ((WeakDual.eval_continuous a).comp h₂))).add continuous_const
  exact ((hp.prodMk hq).prodMk hr).subtype_mk _

def translateCenter (a : H) : Center H ≃ₜ Center H where
  toFun := translateCenterMap a
  invFun := translateCenterMap (-a)
  left_inv z := by
    let _ : MulAction (Multiplicative H) (Center H) := centerMulAction H (translationData H)
    change (Multiplicative.ofAdd a)⁻¹ • ((Multiplicative.ofAdd a) • z) = z
    exact inv_smul_smul _ _
  right_inv z := by
    let _ : MulAction (Multiplicative H) (Center H) := centerMulAction H (translationData H)
    change (Multiplicative.ofAdd a) • ((Multiplicative.ofAdd a)⁻¹ • z) = z
    exact smul_inv_smul _ _
  continuous_toFun := continuous_translateCenterMap a
  continuous_invFun := continuous_translateCenterMap (-a)

theorem translateCenter_first (a : H) (z : Center H) : (translateCenter a z).val.1.1 = z.val.1.1 := by
  change weakVector H (strongVector H z.val.1.1) = z.val.1.1
  exact weakVector_strongVector _ _

theorem translateCenter_second_apply (a : H) (z : Center H) (x : H) :
    (translateCenter a z).val.1.2 x = z.val.1.2 x + ⟪a,x⟫_ℝ := by
  change weakVector H (strongVector H z.val.1.2+a) x = _
  rw [weakVector_apply,inner_add_left,strongVector_inner]

theorem translateCenter_height (a : H) (z : Center H) :
    height H (translateCenter a z) = height H z+2*z.val.1.2 a+‖a‖^2 :=
  centerAction_height H (translationData H) (Multiplicative.ofAdd a) z

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

def affineCenterProjection (i : V →ₗᵢ[ℝ] H) (a : H) (z : Center H) : Center V :=
  centerProjection i (translateCenter (-a) z)

theorem proper_affineCenterProjection (i : V →ₗᵢ[ℝ] H) (a : H) :
    IsProperMap (affineCenterProjection i a) :=
  (proper_centerProjection i).comp (translateCenter (-a)).isProperMap

theorem affineCenterProjection_first (i : V →ₗᵢ[ℝ] H) (a : H) (z : Center H) (x : V) :
    (affineCenterProjection i a z).val.1.1 x = z.val.1.1 (i x) := by
  change (translateCenter (-a) z).val.1.1 (i x) = _
  rw [translateCenter_first]

theorem affineCenterProjection_second (i : V →ₗᵢ[ℝ] H) (a : H) (z : Center H) (x : V) :
    (affineCenterProjection i a z).val.1.2 x = z.val.1.2 (i x) - ⟪a,i x⟫_ℝ := by
  change (translateCenter (-a) z).val.1.2 (i x) = _
  rw [translateCenter_second_apply,inner_neg_left,sub_eq_add_neg]

theorem affineCenterProjection_height (i : V →ₗᵢ[ℝ] H) (a : H) (z : Center H) :
    height V (affineCenterProjection i a z) = height H z-2*z.val.1.2 a+‖a‖^2 := by
  change height H (translateCenter (-a) z) = _
  rw [translateCenter_height,map_neg,norm_neg,sub_eq_add_neg,mul_neg]

theorem affineCenterProjection_comp (i : V →ₗᵢ[ℝ] W) (a : W) (j : W →ₗᵢ[ℝ] H) (b : H) (z : Center H) :
    affineCenterProjection i a (affineCenterProjection j b z) = affineCenterProjection (j.comp i) (j a+b) z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · apply WeakDual.toStrongDual.injective
      ext x
      change (affineCenterProjection i a (affineCenterProjection j b z)).val.1.1 x =
        (affineCenterProjection (j.comp i) (j a+b) z).val.1.1 x
      rw [affineCenterProjection_first,affineCenterProjection_first,affineCenterProjection_first]
      rfl
    · apply WeakDual.toStrongDual.injective
      ext x
      change (affineCenterProjection i a (affineCenterProjection j b z)).val.1.2 x =
        (affineCenterProjection (j.comp i) (j a+b) z).val.1.2 x
      simp only [affineCenterProjection_second,inner_add_left]
      change z.val.1.2 (j (i x)) - ⟪b,j (i x)⟫_ℝ - ⟪a,i x⟫_ℝ =
        z.val.1.2 (j (i x)) - (⟪j a,j (i x)⟫_ℝ + ⟪b,j (i x)⟫_ℝ)
      rw [j.inner_map_map]
      ring
  · change height V _ = height V _
    rw [affineCenterProjection_height,affineCenterProjection_height,affineCenterProjection_second,
      affineCenterProjection_height,map_add,norm_add_sq_real,j.norm_map,real_inner_comm (j a) b]
    ring

variable (H)

def finiteAffineIncl (P : FiniteAffineStage H) : RealVec (finiteAffineDim H P) →ₗᵢ[ℝ] H :=
  P.val.direction.subtypeₗᵢ.comp (finiteAffineLinearChart H P).toLinearIsometry

def finiteAffineCenterProjection (P : FiniteAffineStage H) : Center H → Center (RealVec (finiteAffineDim H P)) :=
  affineCenterProjection (finiteAffineIncl H P) (finiteAffineOrigin H P : H)

theorem proper_finiteAffineCenterProjection (P : FiniteAffineStage H) :
    IsProperMap (finiteAffineCenterProjection H P) := proper_affineCenterProjection _ _

def finiteAffineCenterHom (P : FiniteAffineStage H) : C₀(Center (RealVec (finiteAffineDim H P)),ℂ) →⋆ₙₐ[ℂ] C₀(Center H,ℂ) :=
  let p : CocompactMap (Center H) (Center (RealVec (finiteAffineDim H P))) :=
    ⟨⟨finiteAffineCenterProjection H P,(proper_finiteAffineCenterProjection H P).continuous⟩,
      (isProperMap_iff_tendsto_cocompact.mp (proper_finiteAffineCenterProjection H P)).2⟩
  {ZeroAtInftyContinuousMap.compNonUnitalAlgHom p with map_star' _ := rfl}

end Bost.Amenable.HigsonKasparov
