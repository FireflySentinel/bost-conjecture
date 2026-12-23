module

public import Bost.Amenable.HigsonKasparovCenter
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public noncomputable section

open Set Topology Filter ContinuousLinearMap
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pullVector (i : V →ₗᵢ[ℝ] W) (p : WeakVectors W) : WeakVectors V :=
  StrongDual.toWeakDual ((WeakDual.toStrongDual p).comp i.toContinuousLinearMap)

theorem pullVector_apply (i : V →ₗᵢ[ℝ] W) (p : WeakVectors W) (v : V) :
    pullVector i p v = p (i v) := rfl

theorem continuous_pullVector (i : V →ₗᵢ[ℝ] W) : Continuous (pullVector i) :=
  WeakDual.continuous_of_continuous_eval fun v => WeakDual.eval_continuous (i v)

theorem pullVector_norm_le (i : V →ₗᵢ[ℝ] W) (p : WeakVectors W) :
    ‖WeakDual.toStrongDual (pullVector i p)‖ ≤ ‖WeakDual.toStrongDual p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖WeakDual.toStrongDual p (i v)‖ ≤ _
  simpa only [i.norm_map] using (WeakDual.toStrongDual p).le_opNorm (i v)

def centerProjection (i : V →ₗᵢ[ℝ] W) (z : Center W) : Center V :=
  ⟨((pullVector i z.val.1.1,pullVector i z.val.1.2),height W z),by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (pullVector_norm_le i z.val.1.1) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (pullVector_norm_le i z.val.1.2) 2
    exact (add_le_add h₁ h₂).trans z.property⟩

theorem continuous_centerProjection (i : V →ₗᵢ[ℝ] W) : Continuous (centerProjection i) :=
  (((continuous_pullVector i).comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
    ((continuous_pullVector i).comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))) |>.prodMk
      (continuous_height W)).subtype_mk _

theorem centerProjection_comp (i : V →ₗᵢ[ℝ] W) (j : W →ₗᵢ[ℝ] H) :
    centerProjection (j.comp i) = centerProjection i ∘ centerProjection j := by
  funext z
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · apply WeakDual.toStrongDual.injective
      ext v
      rfl
    · apply WeakDual.toStrongDual.injective
      ext v
      rfl
  · rfl

theorem proper_centerProjection (i : V →ₗᵢ[ℝ] W) : IsProperMap (centerProjection i) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_centerProjection i,fun {K} hK => ?_⟩
  obtain ⟨r,hr⟩ := hK.bddAbove_image (continuous_height V).continuousOn
  apply (isCompact_height_sublevel W r).of_isClosed_subset
    (hK.isClosed.preimage (continuous_centerProjection i))
  intro x hx
  exact hr ⟨centerProjection i x,hx,rfl⟩

theorem surjective_centerProjection (i : V →ₗᵢ[ℝ] W) (p : W →L[ℝ] V)
    (hp : ∀ v, p (i v) = v) (hn : ‖p‖ ≤ 1) : Function.Surjective (centerProjection i) := by
  intro z
  let liftDual (q : WeakVectors V) : WeakVectors W :=
    StrongDual.toWeakDual ((WeakDual.toStrongDual q).comp p)
  have hl (q : WeakVectors V) : vectorRadius W (liftDual q) ≤ vectorRadius V q := by
    unfold vectorRadius
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      _ ≤ ‖WeakDual.toStrongDual q‖ * ‖p‖ := (WeakDual.toStrongDual q).opNorm_comp_le p
      _ ≤ ‖WeakDual.toStrongDual q‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = _ := mul_one _
  let z' : Center W := ⟨((liftDual z.val.1.1,liftDual z.val.1.2),height V z),
    (add_le_add (hl _) (hl _)).trans z.property⟩
  refine ⟨z',Subtype.ext (Prod.ext (Prod.ext ?_ ?_) rfl)⟩
  · apply WeakDual.toStrongDual.injective
    ext v
    change z.val.1.1 (p (i v)) = z.val.1.1 v
    rw [hp]
  · apply WeakDual.toStrongDual.injective
    ext v
    change z.val.1.2 (p (i v)) = z.val.1.2 v
    rw [hp]

theorem surjective_centerProjection_submodule (S : Submodule ℝ H) [S.HasOrthogonalProjection] :
    Function.Surjective (centerProjection S.subtypeₗᵢ) :=
  surjective_centerProjection S.subtypeₗᵢ S.orthogonalProjectionOnto
    S.orthogonalProjectionOnto_mem_subspace_eq_self S.orthogonalProjectionOnto_norm_le

def cocompact_centerProjection (i : V →ₗᵢ[ℝ] W) : CocompactMap (Center W) (Center V) :=
  ⟨⟨centerProjection i,continuous_centerProjection i⟩,
    (isProperMap_iff_tendsto_cocompact.mp (proper_centerProjection i)).2⟩

def pullCenterFunction (i : V →ₗᵢ[ℝ] W) (f : C₀(Center V,ℂ)) : C₀(Center W,ℂ) :=
  f.comp (cocompact_centerProjection i)

theorem pullCenterFunction_apply (i : V →ₗᵢ[ℝ] W) (f : C₀(Center V,ℂ)) (z : Center W) :
    pullCenterFunction i f z = f (centerProjection i z) := rfl

theorem pullCenterFunction_comp (i : V →ₗᵢ[ℝ] W) (j : W →ₗᵢ[ℝ] H) (f : C₀(Center V,ℂ)) :
    pullCenterFunction (j.comp i) f = pullCenterFunction j (pullCenterFunction i f) := by
  ext z
  simp only [pullCenterFunction_apply,centerProjection_comp,Function.comp_apply]

def pullCenterAlgHom (i : V →ₗᵢ[ℝ] W) : C₀(Center V,ℂ) →⋆ₙₐ[ℂ] C₀(Center W,ℂ) :=
  {ZeroAtInftyContinuousMap.compNonUnitalAlgHom (cocompact_centerProjection i) with
    map_star' _ := rfl}

theorem norm_pullCenterFunction (i : V →ₗᵢ[ℝ] W) (hs : Function.Surjective (centerProjection i))
    (f : C₀(Center V,ℂ)) : ‖pullCenterFunction i f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z => f.toBCF.norm_coe_le_norm _
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro z
    obtain ⟨w,rfl⟩ := hs z
    exact (pullCenterFunction i f).toBCF.norm_coe_le_norm w

end Bost.Amenable.HigsonKasparov
