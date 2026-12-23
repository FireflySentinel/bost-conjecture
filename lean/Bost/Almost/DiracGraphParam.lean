module

public import Bost.Almost.DiracPhaseGrading
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem sres_graph (x : E) : (sres hT x,btr hT x) ∈ T.graph := by
  refine (denseRange_sres hT).induction_on (p := fun x => (sres hT x,btr hT x) ∈ T.graph) x ?_ (fun x => ?_)
  · exact hT.isClosed.preimage ((sres hT).continuous.prodMk (btr hT).continuous)
  · rw [btr_sres,show sres hT (sres hT x) = res hT x from congrArg (fun f : E →L[ℂ] E => f x) (sres_mul_sres hT)]
    rw [resT_apply]
    exact graph_of_mem_domain (res_mem hT x)

theorem btr_on_domain {x : E} (hx : x ∈ T.domain) : btr hT x = sres hT (tot T x) := by
  apply ext_inner_right ℂ
  intro y
  rw [sa_inner' (isSelfAdjoint_btr hT), sa_inner' (isSelfAdjoint_sres hT),← tot_eq_of_graph (sres_graph hT y)]
  exact (sa_inner hT hx (LinearPMap.mem_domain_of_mem_graph (sres_graph hT y))).symm

theorem sres_graph_surjective (x y : E) (h : (x,y) ∈ T.graph) :
    ∃ z, sres hT z=x ∧ btr hT z=y := by
  have hx := LinearPMap.mem_domain_of_mem_graph h
  have hb := btr_on_domain hT hx
  rw [tot_eq_of_graph h] at hb
  refine ⟨sres hT x+btr hT y,?_,?_⟩
  · rw [_root_.map_add,← btr_comm_sres,← hb]
    change (sres hT*sres hT) x+(btr hT*btr hT) x=x
    rw [sres_mul_sres,btr_mul_btr,_root_.sub_apply,_root_.one_apply_eq_self,add_sub_cancel]
  · rw [_root_.map_add,btr_comm_sres,hb]
    change (sres hT*sres hT) y+(btr hT*btr hT) y=y
    rw [sres_mul_sres,btr_mul_btr,_root_.sub_apply,_root_.one_apply_eq_self,add_sub_cancel]

def phaseGraphWeight : E →L[ℂ] E := sres hT * phaseNormalizer hT

theorem phaseGraphWeight_graph (x : E) : (phaseGraphWeight hT x,phase hT x) ∈ T.graph :=
  sres_graph hT (phaseNormalizer hT x)

theorem normalizer_surjective (hgap : ‖res hT-kernelProjection hT‖ < 1) : Function.Surjective (phaseNormalizer hT) := by
  intro x
  let n := phaseNormalizer hT
  let R := res hT-kernelProjection hT
  have hc : Commute n (1-R) := (Commute.one_right n).sub_right ((Commute.refl R).cfc_real (fun r : ℝ => (Real.sqrt (1-r))⁻¹))
  have h : n * ((1-R)*n)=1 := by
    rw [← mul_assoc,hc.eq,mul_assoc]
    exact phaseNormalizer_identity hT hgap
  exact ⟨((1-R)*n) x,congrArg (fun A : E →L[ℂ] E => A x) h⟩

theorem phaseGraphWeight_graph_surjective (hgap : ‖res hT-kernelProjection hT‖ < 1)
    (x y : E) (h : (x,y) ∈ T.graph) : ∃ z, phaseGraphWeight hT z=x ∧ phase hT z=y := by
  obtain ⟨w,hw₁,hw₂⟩ := sres_graph_surjective hT x y h
  obtain ⟨z,hz⟩ := normalizer_surjective hT hgap w
  exact ⟨z,by change sres hT (phaseNormalizer hT z)=x; rw [hz,hw₁],
    by change btr hT (phaseNormalizer hT z)=y; rw [hz,hw₂]⟩

end Bost.Lafforgue.Dirac
