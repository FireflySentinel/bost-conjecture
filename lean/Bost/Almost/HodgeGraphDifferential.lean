module

public import Bost.Almost.DiracHodgeWeight
public import Bost.Analytic.GraphLinearOperators

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
    (hT : IsSelfAdjoint (d+d†))

local notation "K" => differentialKernelProjection hc
local notation "F" => phase hT
local notation "A" => (1-K)

omit [CompleteSpace E] in
include hsq in
theorem differentialGraph_image {x : E × E} (hx : x ∈ d.graph) : (x.2,(0:E)) ∈ d.graph := by
  obtain ⟨u,hu₁,hu₂⟩ := d.mem_graph_iff.mp hx
  obtain ⟨h,hz⟩ := hsq u
  rw [← hu₂,← hz]
  exact d.mem_graph ⟨d u,h⟩

abbrev differentialGraphOperator : d.graph →L[ℂ] d.graph :=
  Chart.graphDifferential d.graph (fun _ hx => differentialGraph_image hsq hx)

include hd hsq in
theorem hodgeGraphDifferential_mem_kernel (x : E) : hodgeGraphDifferential hc hT x ∈ pker d := by
  have h := hodgeGraphWeight_graph hc hd hsq hT x
  obtain ⟨a,_,ha⟩ := d.mem_graph_iff.mp h
  change d a = hodgeGraphDifferential hc hT x at ha
  rw [← ha]
  exact mem_pker.mpr (hsq a)

include hd hsq in
theorem hodgeGraphWeight_on_differential (x : E) :
    hodgeGraphWeight hc hT (hodgeGraphDifferential hc hT x)=hodgeGraphDifferential hc hT x := by
  have he := differentialKernelProjection_on hc (hodgeGraphDifferential_mem_kernel hc hd hsq hT x)
  change K (hodgeGraphDifferential hc hT x)+phaseGraphWeight hT (hodgeGraphDifferential hc hT x-K (hodgeGraphDifferential hc hT x))=hodgeGraphDifferential hc hT x
  rw [he,sub_self,_root_.map_zero,add_zero]

include hd hsq in
theorem hodgeGraphDifferential_sq : hodgeGraphDifferential hc hT*hodgeGraphDifferential hc hT=0 := by
  apply ContinuousLinearMap.ext
  intro x
  have he := differentialKernelProjection_on hc (hodgeGraphDifferential_mem_kernel hc hd hsq hT x)
  change F (hodgeGraphDifferential hc hT x-K (hodgeGraphDifferential hc hT x))=0
  rw [he,sub_self,_root_.map_zero]

include hd hsq in
theorem hodgeGraphEquiv_differential (hgap : ‖res hT-kernelProjection hT‖ < 1) (x : E) :
    differentialGraphOperator hsq (hodgeGraphEquiv hc hd hsq hT hgap x) =
      hodgeGraphEquiv hc hd hsq hT hgap (hodgeGraphDifferential hc hT x) := by
  apply Subtype.ext
  rw [hodgeGraphEquiv_apply]
  change (hodgeGraphDifferential hc hT x,0)=(hodgeGraphWeight hc hT (hodgeGraphDifferential hc hT x),
    hodgeGraphDifferential hc hT (hodgeGraphDifferential hc hT x))
  rw [hodgeGraphWeight_on_differential hc hd hsq,show hodgeGraphDifferential hc hT (hodgeGraphDifferential hc hT x)=0 from
    congrArg (fun T : E →L[ℂ] E => T x) (hodgeGraphDifferential_sq hc hd hsq hT)]

def hodgeGraphContraction : E →L[ℂ] E := F*K

include hd hsq in
theorem hodgeGraphContraction_sq : hodgeGraphContraction hc hT*hodgeGraphContraction hc hT=0 := by
  have h := phase_intertwine_differentialKernel hc hsq hd hT
  have he : K*F=F*A := by rw [mul_sub,mul_one,h,sub_mul,one_mul,sub_sub_cancel]
  have hz : A*K=0 := by rw [sub_mul,one_mul,differentialKernelProjection_sq,sub_self]
  change (F*K)*(F*K)=0
  calc
    _ = F*(K*F)*K := by noncomm_ring
    _ = F*F*(A*K) := by rw [he]; noncomm_ring
    _ = _ := by rw [hz,mul_zero]

theorem hodgeGraphDifferential_add_contraction : hodgeGraphDifferential hc hT+hodgeGraphContraction hc hT=F := by
  rw [hodgeGraphDifferential,hodgeGraphContraction,mul_sub,mul_one,sub_add_cancel]

include hd hsq in
theorem hodgeGraphContraction_identity (hgap : ‖res hT-kernelProjection hT‖ < 1) :
    hodgeGraphDifferential hc hT*hodgeGraphContraction hc hT+hodgeGraphContraction hc hT*hodgeGraphDifferential hc hT=1-kernelProjection hT := by
  have h := congrArg (fun T : E →L[ℂ] E => T*T) (hodgeGraphDifferential_add_contraction hc hT)
  rw [add_mul,mul_add,mul_add,hodgeGraphDifferential_sq hc hd hsq,hodgeGraphContraction_sq hc hd hsq,zero_add,add_zero,phase_square hT hgap] at h
  exact h

end Bost.Lafforgue.Dirac
