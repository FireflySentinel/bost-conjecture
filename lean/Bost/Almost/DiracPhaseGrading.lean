module

public import Bost.Almost.DiracPhase
public import Bost.Almost.DiracGraphBounded

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem adjointGraph_anticommute {d : E →ₗ.[ℂ] E} (hd : Dense (d.domain : Set E))
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (h : ∀ x y : E, (x,y) ∈ d.graph → (A x,-A y) ∈ d.graph)
    {x y : E} (hx : (x,y) ∈ d†.graph) : (A x,-A y) ∈ d†.graph := by
  rw [adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff] at hx ⊢
  intro a b hab
  have hh : ⟪-A b,x⟫_ℂ-⟪A a,y⟫_ℂ = 0 := hx _ _ (h a b hab)
  rw [inner_neg_left,sa_inner' hA b x,sa_inner' hA a y] at hh
  change ⟪b,A x⟫_ℂ-⟪a,-A y⟫_ℂ = 0
  rw [inner_neg_right]
  linear_combination -hh

theorem addAdjoint_anticommute {d : E →ₗ.[ℂ] E} (hd : Dense (d.domain : Set E))
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (h : ∀ x y : E, (x,y) ∈ d.graph → (A x,-A y) ∈ d.graph)
    (x : E) (hx : x ∈ (d+d†).domain) :
    A x ∈ (d+d†).domain ∧ tot (d+d†) (A x) = -A (tot (d+d†) x) := by
  have h₁ : (A x,-A (tot d x)) ∈ d.graph := h _ _ (graph_of_mem_domain hx.1)
  have h₂ : (A x,-A (tot (d†) x)) ∈ d†.graph := adjointGraph_anticommute hd A hA h (graph_of_mem_domain hx.2)
  have hAx : A x ∈ (d+d†).domain :=
    ⟨LinearPMap.mem_domain_of_mem_graph h₁,LinearPMap.mem_domain_of_mem_graph h₂⟩
  refine ⟨hAx,?_⟩
  rw [tot_add_adjoint hAx,tot_add_adjoint hx,tot_eq_of_graph h₁,tot_eq_of_graph h₂,A.map_add,neg_add]

variable {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T) (A : E →L[ℂ] E)
    (h : ∀ x ∈ T.domain, A x ∈ T.domain ∧ tot T (A x) = -A (tot T x))

include h in
theorem res_commute_of_anticommute : Commute (res hT) A := by
  apply ContinuousLinearMap.ext
  intro x
  let y := res hT x
  have hy : y ∈ T.domain := res_mem hT x
  have hy' : tot T y ∈ T.domain := (resFun_spec hT x).2.1
  have hyy : y+tot T (tot T y) = x := (resFun_spec hT x).2.2
  have hAy := h y hy
  have hAy' := h (tot T y) hy'
  have hh : tot T (A y) ∈ T.domain := by rw [hAy.2]; exact T.domain.neg_mem hAy'.1
  have he : A y+tot T (tot T (A y)) = A x := by
    rw [hAy.2,tot_neg hAy'.1,hAy'.2,neg_neg,← A.map_add,hyy]
  change res hT (A x) = A y
  rw [← he]
  exact res_eq hT hAy.1 hh

include h in
theorem btr_anticommute : btr hT * A = -(A*btr hT) := by
  have hR : Commute (res hT) A := res_commute_of_anticommute hT A h
  have hS : Commute (sres hT) A := hR.cfcₙ_nnreal NNReal.sqrt
  have hx (x : E) : btr hT (A (sres hT x)) = -A (btr hT (sres hT x)) := by
    have h₁ : A (sres hT x) = sres hT (A x) := congrArg (fun t : E →L[ℂ] E => t x) hS.eq.symm
    have h₂ : res hT (A x) = A (res hT x) := congrArg (fun t : E →L[ℂ] E => t x) hR.eq
    rw [h₁,btr_sres,btr_sres,resT_apply,resT_apply,h₂]
    exact (h _ (res_mem hT x)).2
  apply ContinuousLinearMap.ext
  intro x
  change btr hT (A x) = -A (btr hT x)
  exact (denseRange_sres hT).induction_on (p := fun x => btr hT (A x) = -A (btr hT x)) x
    (isClosed_eq ((btr hT).continuous.comp A.continuous) (A.continuous.comp (btr hT).continuous).neg) hx

include h in
theorem kernelProjection_commute_of_anticommute (hA : IsSelfAdjoint A) : Commute (kernelProjection hT) A := by
  let K := pker T
  let : CompleteSpace K := (isClosed_pker hT.isClosed).completeSpace_coe
  have hK (x : E) (hx : x ∈ K) : A x ∈ K := by
    obtain ⟨hx',hz⟩ := mem_pker.mp hx
    have hAx := h x hx'
    have hz' : tot T x = 0 := (tot_of_mem hx').trans hz
    apply mem_pker.mpr
    refine ⟨hAx.1,?_⟩
    rw [← tot_of_mem hAx.1,hAx.2,hz',A.map_zero,neg_zero]
  apply ContinuousLinearMap.ext
  intro x
  change K.starProjection (A x) = A (K.starProjection x)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hK _ (K.starProjection_apply_mem x)
  · intro y hy
    rw [← A.map_sub,sa_inner' hA]
    exact K.starProjection_inner_eq_zero x _ (hK y hy)

include h in
theorem phase_anticommute (hA : IsSelfAdjoint A) : phase hT*A = -(A*phase hT) := by
  have hC := (res_commute_of_anticommute hT A h).sub_left (kernelProjection_commute_of_anticommute hT A h hA)
  have hF : Commute (phaseNormalizer hT) A := hC.cfc_real _
  rw [phase,mul_assoc,hF.eq,← mul_assoc,btr_anticommute hT A h,neg_mul,mul_assoc]

end Bost.Lafforgue.Dirac
