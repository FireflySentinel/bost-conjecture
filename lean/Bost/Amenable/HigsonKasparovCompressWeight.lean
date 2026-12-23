module

public import Bost.Amenable.HigsonKasparovCompressError

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace

namespace CompactWeight

attribute [local irreducible] CompactWeight.compress CompactWeight.weight CompactWeight.compressError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (h : CompactWeight H) (V W : Submodule ℝ H) [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] (hVW : V ≤ W) (hW : Vᗮ ⊓ W ≤ h.domain)

def compressedSumWeight : (h.compress V).domain →ₗ[ℝ] Vᗮ :=
  (h.compress V).weight-
    (h.compressError V W hW).toLinearMap ∘ₗ (h.compress V).domain.subtype

theorem compress_weight_eq_sum (x : (h.compress V).domain) :
    (h.compress V).weight x=h.compressedSumWeight V W hW x+h.compressError V W hW x :=
  (sub_add_cancel _ _).symm

theorem compressedSumWeight_apply (x : (h.compress V).domain) :
    h.compressedSumWeight V W hW x=(h.compress V).weight x-h.compressError V W hW x :=
  LinearMap.sub_apply _ _ _

include hVW in
theorem compressedSumWeight_left (x : (h.compress V).domain) (u : (h.compress W).domain)
    (hx : ((x:Vᗮ):H)=((u:Wᗮ):H)) :
    ((h.compressedSumWeight V W hW x : Vᗮ) : H)=((h.compress W).weight u : Wᗮ) := by
  have hu : ((u:Wᗮ):H) ∈ h.domain := (h.mem_compress_domain W _).mp u.property
  have hxd : ((x:Vᗮ):H) ∈ h.domain := hx ▸ hu
  have hr : ((h.compress W).weight u : H) ∈ Vᗮ :=
    Submodule.orthogonal_le hVW ((h.compress W).weight u).property
  have he : h.compressedSumWeight V W hW x=⟨_,hr⟩ := by
    refine ext_inner_right ℝ fun z => ?_
    rw [compressedSumWeight_apply,Submodule.coe_inner Vᗮ (⟨_,hr⟩ : Vᗮ)]
    have h₀ : gapCoordinate V W (x:Vᗮ)=0 :=
      gapCoordinate_eq_zero V W _ (by rw [hx]; exact (u:Wᗮ).property)
    have h₁ : h.gapBlock V W hW (x:Vᗮ)=0 := by
      change h.gapWeight V W hW (gapCoordinate V W (x:Vᗮ))=0
      rw [h₀,map_zero]
    have h₂ : gapProjection V W (x:Vᗮ)=0 := by
      change gapInclusion V W (gapCoordinate V W (x:Vᗮ))=0
      rw [h₀,map_zero]
    have h₃ : h.compressError V W hW (x:Vᗮ)=adjoint (h.gapBlock V W hW) (x:Vᗮ) := by
      rw [compressError_apply,h₁,h₂,map_zero,zero_add,sub_zero]
    have h₄ : ⟪h.compressError V W hW x,z⟫_ℝ=
        ⟪h.weight ⟨_,hxd⟩,W.starProjection (z:H)⟫_ℝ := by
      rw [h₃,adjoint_inner_left,real_inner_comm]
      change ⟪h.gapWeight V W hW (gapCoordinate V W z),(x:Vᗮ)⟫_ℝ=_
      rw [inner_gapWeight,← starProjection_compressGap V W hVW z]
      change ⟪h.weight ⟨_,hW (gapCoordinate V W z).property⟩,((x:Vᗮ):H)⟫_ℝ=
        ⟪h.weight ⟨_,hxd⟩,((gapCoordinate V W z : ↥(Vᗮ ⊓ W)) : H)⟫_ℝ
      rw [real_inner_comm]
      exact (h.weight_symmetric ⟨_,hxd⟩ ⟨_,hW (gapCoordinate V W z).property⟩).symm
    have h₅ : ⟪(h.compress V).weight x,z⟫_ℝ=⟪h.weight ⟨_,hxd⟩,(z:H)⟫_ℝ := by
      change ⟪(((h.compress V).weight x : Vᗮ) : H),(z:H)⟫_ℝ=_
      rw [h.compress_weight V x hxd,inner_sub_left,
        Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem _) z.property,sub_zero]
    have h₆ : ((h.compress W).weight u : H)=
        (h.weight ⟨_,hxd⟩ : H)-W.starProjection (h.weight ⟨_,hxd⟩) := by
      rw [h.compress_weight W u hu]
      have h₇ : (⟨_,hu⟩ : h.domain)=⟨_,hxd⟩ := Subtype.ext hx.symm
      rw [h₇]
    rw [inner_sub_left,h₄,h₅,h₆,inner_sub_left,W.inner_starProjection_left_eq_right]
  exact congrArg Subtype.val he

theorem compressedSumWeight_right (x : (h.compress V).domain) (hx : ((x:Vᗮ):H) ∈ Vᗮ ⊓ W) :
    h.compressedSumWeight V W hW x=0 := by
  let w : ↥(Vᗮ ⊓ W) := ⟨_,hx⟩
  have hxd : ((x:Vᗮ):H) ∈ h.domain := hW hx
  have h₀ : gapCoordinate V W (x:Vᗮ)=w :=
    (Vᗮ ⊓ W).orthogonalProjectionOnto_mem_subspace_eq_self w
  have h₁ : h.gapBlock V W hW (x:Vᗮ)=h.gapWeight V W hW w := congrArg (h.gapWeight V W hW) h₀
  have h₂ : gapProjection V W (x:Vᗮ)=(x:Vᗮ) := by
    change gapInclusion V W (gapCoordinate V W (x:Vᗮ))=_
    rw [h₀]
    rfl
  have h₃ : h.compressError V W hW (x:Vᗮ)=h.gapWeight V W hW w := by
    rw [compressError_apply,h₂,add_sub_cancel_right,h₁]
  have h₄ : (h.compress V).weight x=h.gapWeight V W hW w := by
    refine Subtype.ext ?_
    rw [h.compress_weight V x hxd]
    change _=((Vᗮ.orthogonalProjectionOnto (h.weight ⟨_,hW hx⟩) : Vᗮ) : H)
    exact (V.starProjection_orthogonal_val _).symm
  rw [compressedSumWeight_apply,h₃,h₄,sub_self]

end CompactWeight

end Bost.Amenable.HigsonKasparov
