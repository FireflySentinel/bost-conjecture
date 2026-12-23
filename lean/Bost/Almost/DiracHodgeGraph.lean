module

public import Bost.Almost.DiracHodgeProjection

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem phaseNormalizer_injective (hgap : ‖res hT-kernelProjection hT‖ < 1) : Function.Injective (phaseNormalizer hT) := by
  intro x y h
  have he := phaseNormalizer_identity hT hgap
  have h' := congrArg (fun z => ((1-(res hT-kernelProjection hT))*phaseNormalizer hT) z) h
  change (((1-(res hT-kernelProjection hT))*phaseNormalizer hT)*phaseNormalizer hT) x =
    (((1-(res hT-kernelProjection hT))*phaseNormalizer hT)*phaseNormalizer hT) y at h'
  rw [mul_assoc,he] at h'
  exact h'

theorem phaseGraphWeight_injective (hgap : ‖res hT-kernelProjection hT‖ < 1) : Function.Injective (phaseGraphWeight hT) :=
  (sres_injective hT).comp (phaseNormalizer_injective hT hgap)

theorem phaseGraphWeight_nonneg : 0 ≤ phaseGraphWeight hT := by
  have hRP : Commute (res hT) (kernelProjection hT) := (res_mul_kernelProjection hT).trans (kernelProjection_mul_res hT).symm
  have hSR : Commute (sres hT) (res hT) := ((Commute.refl (res hT)).cfcₙ_nnreal NNReal.sqrt)
  have hSP : Commute (sres hT) (kernelProjection hT) := hRP.cfcₙ_nnreal NNReal.sqrt
  have hSN : Commute (sres hT) (phaseNormalizer hT) := ((hSR.sub_right hSP).symm.cfc_real _).symm
  exact hSN.mul_nonneg (CFC.sqrt_nonneg _) (cfc_nonneg fun r _ => inv_nonneg.mpr (Real.sqrt_nonneg (1-r)))

variable {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
  (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
  (hD : IsSelfAdjoint (d+d†))

local notation "K" => differentialKernelProjection hc
local notation "A" => (1-K)
local notation "F" => phase hD
local notation "W" => phaseGraphWeight hD

omit hd hsq in
def hodgeGraphWeight : E →L[ℂ] E := K+W*A

omit hd hsq in
def hodgeGraphDifferential : E →L[ℂ] E := F*A

include hd hsq in
theorem hodgeGraphWeight_graph (x : E) : (hodgeGraphWeight hc hD x,hodgeGraphDifferential hc hD x) ∈ d.graph := by
  have hA : A x ∈ (pker d)ᗮ := differentialKernelProjection_orthogonal hc x
  have hW := phaseGraphWeight_graph hD (A x)
  have hWA : W (A x) ∈ (pker d)ᗮ := by
    have hC : Commute W K := phaseGraphWeight_commute_differentialKernel hc hsq hd hD
    have hC' := (Commute.one_right W).sub_right hC
    have he : W (A x)=A (W x) := congrArg (fun T : E →L[ℂ] E => T x) hC'.eq
    rw [he]
    exact differentialKernelProjection_orthogonal hc (W x)
  obtain ⟨hWm,hW0⟩ := orthogonal_pker_le hd hsq (W (A x)) hWA
  have hm := LinearPMap.mem_domain_of_mem_graph hW
  have hdW : tot d (W (A x))=F (A x) := by
    have he := tot_eq_of_graph hW
    rw [tot_add_adjoint hm,tot_of_mem hWm,hW0,add_zero] at he
    exact he
  have hg : (W (A x),F (A x)) ∈ d.graph := by
    rw [← hdW]
    exact graph_of_mem_domain hm.1
  obtain ⟨hKm,hK0⟩ := mem_pker.mp (differentialKernelProjection_mem hc x)
  have hk : (K x,0) ∈ d.graph := by rw [← hK0]; exact d.mem_graph ⟨K x,hKm⟩
  have h := d.graph.add_mem hk hg
  simpa only [Prod.mk_add_mk,zero_add,hodgeGraphWeight,hodgeGraphDifferential,_root_.add_apply,mul_apply_eq_comp] using h

include hd hsq in
theorem hodgeGraphWeight_injective (hgap : ‖res hD-kernelProjection hD‖ < 1) : Function.Injective (hodgeGraphWeight hc hD) := by
  have hKK := differentialKernelProjection_sq hc
  have hKA : K*A=0 := by rw [mul_sub,mul_one,hKK,sub_self]
  have hWK := phaseGraphWeight_commute_differentialKernel hc hsq hd hD
  have hKF : K*hodgeGraphWeight hc hD=K := by
    rw [hodgeGraphWeight,mul_add,hKK,← mul_assoc,← hWK.eq,mul_assoc,hKA,mul_zero,add_zero]
  intro x y h
  have hk := congrArg K h
  change (K*hodgeGraphWeight hc hD) x = (K*hodgeGraphWeight hc hD) y at hk
  rw [hKF] at hk
  change K x+W (A x)=K y+W (A y) at h
  rw [hk,add_right_inj] at h
  have ha := phaseGraphWeight_injective hD hgap h
  change x-K x=y-K y at ha
  rwa [hk,sub_left_inj] at ha

include hd hsq in
theorem hodgeGraphWeight_surjective (hgap : ‖res hD-kernelProjection hD‖ < 1) (x y : E) (h : (x,y) ∈ d.graph) :
    ∃ z, hodgeGraphWeight hc hD z=x ∧ hodgeGraphDifferential hc hD z=y := by
  obtain ⟨hKm,hK0⟩ := mem_pker.mp (differentialKernelProjection_mem hc x)
  have hk : (K x,(0:E)) ∈ d.graph := by rw [← hK0]; exact d.mem_graph ⟨K x,hKm⟩
  have ha : (A x,y) ∈ d.graph := by
    simpa only [Prod.mk_sub_mk,sub_zero,_root_.sub_apply,_root_.one_apply_eq_self] using d.graph.sub_mem h hk
  have ham := LinearPMap.mem_domain_of_mem_graph ha
  obtain ⟨haM,ha0⟩ := orthogonal_pker_le hd hsq (A x) (differentialKernelProjection_orthogonal hc x)
  have haT : A x ∈ (d+d†).domain := ⟨ham,haM⟩
  have haT' : tot (d+d†) (A x)=y := by
    rw [tot_add_adjoint haT,tot_eq_of_graph ha,tot_of_mem haM,ha0,add_zero]
  obtain ⟨z,hz,hz'⟩ := phaseGraphWeight_graph_surjective hD hgap _ _ (haT' ▸ graph_of_mem_domain haT)
  have hC := phaseGraphWeight_commute_differentialKernel hc hsq hd hD
  have hKz : K z=0 := by
    apply phaseGraphWeight_injective hD hgap
    have he : W (K z)=K (W z) := congrArg (fun T : E →L[ℂ] E => T z) hC.eq
    rw [he,hz,← mul_apply_eq_comp,show K*A=0 by rw [mul_sub,mul_one,differentialKernelProjection_sq,sub_self],_root_.zero_apply,(phaseGraphWeight hD).map_zero]
  have he : hodgeGraphWeight hc hD (K x+z)=x := by
    have hK : K (K x+z)=K x := by
      rw [_root_.map_add,hKz,add_zero]
      exact differentialKernelProjection_on hc (differentialKernelProjection_mem hc x)
    change K (K x+z)+W (K x+z-K (K x+z))=x
    rw [hK,add_sub_cancel_left,hz]
    change K x+(x-K x)=x
    abel
  refine ⟨K x+z,he,?_⟩
  have hG := hodgeGraphWeight_graph hc hd hsq hD (K x+z)
  rw [he] at hG
  exact (tot_eq_of_graph hG).symm.trans (tot_eq_of_graph h)

include hd hsq in
def hodgeGraphMap : E →L[ℂ] d.graph :=
  ((hodgeGraphWeight hc hD).prod (hodgeGraphDifferential hc hD)).codRestrict d.graph
    (hodgeGraphWeight_graph hc hd hsq hD)

include hd hsq in
theorem hodgeGraphMap_bijective (hgap : ‖res hD-kernelProjection hD‖ < 1) : Function.Bijective (hodgeGraphMap hc hd hsq hD) := by
  constructor
  · intro x y h
    apply hodgeGraphWeight_injective hc hd hsq hD hgap
    exact congrArg (fun z : d.graph => z.val.1) h
  · intro x
    obtain ⟨z,hz₁,hz₂⟩ := hodgeGraphWeight_surjective hc hd hsq hD hgap x.val.1 x.val.2 x.property
    exact ⟨z,Subtype.ext (Prod.ext hz₁ hz₂)⟩

include hd hsq in
def hodgeGraphEquiv (hgap : ‖res hD-kernelProjection hD‖ < 1) : E ≃L[ℂ] d.graph := by
  let : CompleteSpace d.graph := hc.completeSpace_coe
  let e := hodgeGraphMap hc hd hsq hD
  have he := hodgeGraphMap_bijective hc hd hsq hD hgap
  exact ContinuousLinearEquiv.ofBijective e (LinearMap.ker_eq_bot.mpr he.1) (LinearMap.range_eq_top.mpr he.2)

include hd hsq in
theorem hodgeGraphEquiv_apply (hgap : ‖res hD-kernelProjection hD‖ < 1) (x : E) :
    (hodgeGraphEquiv hc hd hsq hD hgap x).val = (hodgeGraphWeight hc hD x,hodgeGraphDifferential hc hD x) := rfl

end Bost.Lafforgue.Dirac
