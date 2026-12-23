module

public import Bost.Almost.ClosedRange

@[expose] public section

noncomputable section
open Set Topology LinearPMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
  (hR : IsClosed (d.toFun.range : Set E))
  (hsq : ∀ x : d.domain, ∃ h : (d x : E) ∈ d.domain, d ⟨d x,h⟩ = 0)

include hc hd hR hsq in
theorem add_adjoint_spectral_bound :
    ∃ C > 0, ∀ x : (d+d†).domain, (x : E) ∈ (pker (d+d†))ᗮ → ‖(x:E)‖ ≤ C * ‖(d+d†) x‖ := by
  let R := d.toFun.range
  let K := pker d
  let : CompleteSpace R := hR.completeSpace_coe
  let : CompleteSpace K := (isClosed_pker hc).completeSpace_coe
  obtain ⟨C,hC,hC'⟩ := closed_range_estimate hc hR
  obtain ⟨B,hB,hB'⟩ := adjoint_closed_range_estimate hc hd hR
  refine ⟨C+B,add_pos hC hB,fun x hx => ?_⟩
  obtain ⟨k,hk,a,ha,hu⟩ := K.exists_add_mem_mem_orthogonal (x : E)
  obtain ⟨b,hb,w,hw,hk'⟩ := R.exists_add_mem_mem_orthogonal k
  have hbK : b ∈ K := range_le_pker_of_square hsq hb
  have hwK : w ∈ K := by
    have h := K.sub_mem hk hbK
    rwa [hk',add_sub_cancel_left] at h
  have hwK' : w ∈ pker d† := (orthogonal_range_eq_adjoint_kernel hd) ▸ hw
  have hwD : w ∈ pker (d+d†) := (pker_add_adjoint hd hsq).symm ▸ (show w ∈ pker d ⊓ pker d† from ⟨hwK,hwK'⟩)
  have hwx := Submodule.inner_right_of_mem_orthogonal hwD hx
  rw [hu,hk',inner_add_right,inner_add_right,
    Submodule.inner_left_of_mem_orthogonal hb hw,Submodule.inner_right_of_mem_orthogonal hwK ha,zero_add,add_zero] at hwx
  have hw₀ := inner_self_eq_zero.mp hwx
  have hxu : (x:E) = b+a := by rw [hu,hk',hw₀,add_zero]
  obtain ⟨ha',ha₀⟩ := orthogonal_pker_le hd hsq a ha
  have hab : b ∈ (pker d†)ᗮ := closed_range_eq_orthogonal_adjoint_kernel hd hR ▸ hb
  have hb' : b ∈ d†.domain := by
    have h := d†.domain.sub_mem x.property.2 ha'
    rwa [hxu,add_sub_cancel_right] at h
  obtain ⟨hbD,hb₀⟩ := mem_pker.mp hbK
  have haD : a ∈ d.domain := by
    have h := d.domain.sub_mem x.property.1 hbD
    rwa [hxu,add_sub_cancel_left] at h
  let x₁ : d.domain := ⟨x,x.property.1⟩
  let x₂ : d†.domain := ⟨x,x.property.2⟩
  have hda : d x₁ = d ⟨a,haD⟩ := by
    have h : x₁ = (⟨b,hbD⟩ : d.domain) + ⟨a,haD⟩ := Subtype.ext hxu
    rw [h,LinearPMap.map_add,hb₀,zero_add]
  have hdb : d† x₂ = d† ⟨b,hb'⟩ := by
    have h : x₂ = (⟨b,hb'⟩ : d†.domain) + ⟨a,ha'⟩ := Subtype.ext hxu
    rw [h,LinearPMap.map_add,ha₀,add_zero]
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (differential_adjoint_inner_zero hd hsq x₁ x₂)
  change ‖(d+d†) x‖ * ‖(d+d†) x‖ = ‖d x₁‖ * ‖d x₁‖ + ‖d† x₂‖ * ‖d† x₂‖ at hnorm
  have h₁ : ‖d x₁‖ ≤ ‖(d+d†) x‖ := by
    nlinarith [sq_nonneg ‖d† x₂‖,norm_nonneg (d x₁),norm_nonneg ((d+d†) x)]
  have h₂ : ‖d† x₂‖ ≤ ‖(d+d†) x‖ := by
    nlinarith [sq_nonneg ‖d x₁‖,norm_nonneg (d† x₂),norm_nonneg ((d+d†) x)]
  have ea := hC' ⟨a,haD⟩ ha
  have eb := hB' ⟨b,hb'⟩ hab
  rw [← hda] at ea
  rw [← hdb] at eb
  calc
    ‖(x:E)‖ = ‖b+a‖ := congrArg norm hxu
    _ ≤ ‖b‖ + ‖a‖ := norm_add_le _ _
    _ ≤ B * ‖d† x₂‖ + C * ‖d x₁‖ := add_le_add eb ea
    _ ≤ B * ‖(d+d†) x‖ + C * ‖(d+d†) x‖ :=
      add_le_add (mul_le_mul_of_nonneg_left h₂ hB.le) (mul_le_mul_of_nonneg_left h₁ hC.le)
    _ = (C+B) * ‖(d+d†) x‖ := by ring

end Bost.Lafforgue.Dirac
