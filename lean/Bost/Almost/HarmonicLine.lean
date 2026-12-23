module

public import Bost.Almost.ClosedRange

@[expose] public section

noncomputable section
open Set Topology LinearPMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {d : E →ₗ.[ℂ] E} (hd : Dense (d.domain : Set E))
  (hR : IsClosed (d.toFun.range : Set E))
  (hsq : ∀ x : d.domain, ∃ h : (d x : E) ∈ d.domain, d ⟨d x,h⟩ = 0)
  (ℓ : E →L[ℂ] ℂ) (v : E) (hv : v ∈ pker d) (hℓv : ℓ v = 1)
  (hℓ : ∀ x, x ∈ d.toFun.range ↔ x ∈ pker d ∧ ℓ x = 0)

def harmonicRepresentative : E := by
  letI : CompleteSpace d.toFun.range := hR.completeSpace_coe
  exact v - d.toFun.range.starProjection v

include hv hsq hd in
theorem harmonicRepresentative_mem : harmonicRepresentative hR v ∈ pker (d + d†) := by
  let : CompleteSpace d.toFun.range := hR.completeSpace_coe
  rw [pker_add_adjoint hd hsq]
  constructor
  · change v - d.toFun.range.starProjection v ∈ pker d
    exact (pker d).sub_mem hv (range_le_pker_of_square hsq (d.toFun.range.orthogonalProjectionOnto v).property)
  · rw [← orthogonal_range_eq_adjoint_kernel hd]
    exact d.toFun.range.sub_starProjection_mem_orthogonal v

include hℓv hℓ in
theorem harmonicRepresentative_functional : ℓ (harmonicRepresentative hR v) = 1 := by
  let : CompleteSpace d.toFun.range := hR.completeSpace_coe
  have hh := ((hℓ (d.toFun.range.starProjection v)).mp
    (d.toFun.range.orthogonalProjectionOnto v).property).2
  change ℓ (v-d.toFun.range.starProjection v) = 1
  rw [_root_.map_sub,hℓv,hh,sub_zero]

include hd hsq hv hℓv hℓ in
theorem harmonicRepresentative_spans :
    pker (d+d†) = ℂ ∙ harmonicRepresentative hR v := by
  let w := harmonicRepresentative hR v
  have hw := harmonicRepresentative_mem hd hR hsq v hv
  refine le_antisymm ?_ (Submodule.span_le.mpr fun y hy => ?_)
  · intro x hx
    have hx' : x ∈ pker d ⊓ pker d† := (pker_add_adjoint hd hsq) ▸ hx
    have hw' : w ∈ pker d ⊓ pker d† := (pker_add_adjoint hd hsq) ▸ hw
    have he : ℓ w = 1 := harmonicRepresentative_functional hR ℓ v hℓv hℓ
    have hxw : x-ℓ x • w ∈ pker d ⊓ pker d† := Submodule.sub_mem _ hx' (Submodule.smul_mem _ _ hw')
    have hzero : ℓ (x-ℓ x • w) = 0 := by
      rw [_root_.map_sub,_root_.map_smul,he,smul_eq_mul,mul_one,sub_self]
    have hxr := (hℓ _).mpr ⟨hxw.1,hzero⟩
    have hxo : x-ℓ x • w ∈ d.toFun.rangeᗮ := (orthogonal_range_eq_adjoint_kernel hd).symm ▸ hxw.2
    have hz := inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hxr hxo)
    exact Submodule.mem_span_singleton.mpr ⟨ℓ x,(sub_eq_zero.mp hz).symm⟩
  · have he : y = w := Set.mem_singleton_iff.mp hy
    exact he.symm ▸ hw

end Bost.Lafforgue.Dirac
