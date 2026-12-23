module

public import Bost.Lafforgue.Dirac.Unbounded
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

noncomputable section
open Set Topology LinearPMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E}

def graphRangeMap : T.graph →L[ℂ] T.toFun.range :=
  ((ContinuousLinearMap.snd ℂ E E).comp T.graph.subtypeL).codRestrict _ fun z => by
    obtain ⟨x,_,hx⟩ := T.mem_graph_iff.mp z.property
    exact ⟨x,hx⟩

omit [CompleteSpace E] in
theorem graphRangeMap_surjective : Function.Surjective (graphRangeMap (T := T)) := by
  rintro ⟨y,⟨x,hx⟩⟩
  exact ⟨⟨(x,T x),T.mem_graph x⟩,Subtype.ext hx⟩

theorem exists_graph_preimage_norm (hT : T.IsClosed) (hR : IsClosed (T.toFun.range : Set E)) :
    ∃ C > 0, ∀ y ∈ T.toFun.range, ∃ x : T.domain, T x = y ∧ ‖(x : E)‖ ≤ C * ‖y‖ := by
  let : CompleteSpace T.graph := hT.completeSpace_coe
  let : CompleteSpace T.toFun.range := hR.completeSpace_coe
  obtain ⟨C,hC,h⟩ := (graphRangeMap (T := T)).exists_preimage_norm_le graphRangeMap_surjective
  refine ⟨C,hC,fun y hy => ?_⟩
  obtain ⟨z,hzy,hz⟩ := h ⟨y,hy⟩
  obtain ⟨x,hx₁,hx₂⟩ := T.mem_graph_iff.mp z.property
  have hz₂ : z.val.2 = y := congrArg Subtype.val hzy
  refine ⟨x,hx₂.trans hz₂,?_⟩
  rw [hx₁]
  exact (norm_fst_le z.val).trans hz

theorem orthogonal_range_eq_adjoint_kernel (hd : Dense (T.domain : Set E)) :
    T.toFun.rangeᗮ = pker T† := by
  ext v
  constructor
  · intro hv
    have hh (x : T.domain) : ⟪(0:E),(x:E)⟫_ℂ = ⟪v,T x⟫_ℂ := by
      rw [inner_zero_left, ← inner_conj_symm v, (Submodule.mem_orthogonal _ v).mp hv (T x) ⟨x,rfl⟩,
        _root_.map_zero]
    have hm := mem_adjoint_domain_of_exists v ⟨0,hh⟩
    exact mem_pker.mpr ⟨hm,adjoint_apply_eq hd _ hh⟩
  · intro hv
    obtain ⟨h,he⟩ := mem_pker.mp hv
    apply (Submodule.mem_orthogonal _ v).mpr
    rintro _ ⟨x,rfl⟩
    have hh := adjoint_inner hd ⟨v,h⟩ x
    rw [he,inner_zero_left] at hh
    change 0 = ⟪v, T x⟫_ℂ at hh
    change ⟪T x, v⟫_ℂ = 0
    rw [← inner_conj_symm, ← hh, _root_.map_zero]

theorem closed_range_eq_orthogonal_adjoint_kernel (hd : Dense (T.domain : Set E))
    (hR : IsClosed (T.toFun.range : Set E)) : T.toFun.range = (pker T†)ᗮ := by
  let : CompleteSpace T.toFun.range := hR.completeSpace_coe
  rw [← orthogonal_range_eq_adjoint_kernel hd, Submodule.orthogonal_orthogonal]

theorem adjoint_closed_range_estimate (hT : T.IsClosed) (hd : Dense (T.domain : Set E))
    (hR : IsClosed (T.toFun.range : Set E)) :
    ∃ C > 0, ∀ y : T†.domain, (y : E) ∈ (pker T†)ᗮ → ‖(y : E)‖ ≤ C * ‖T† y‖ := by
  obtain ⟨C,hC,h⟩ := exists_graph_preimage_norm hT hR
  refine ⟨C,hC,fun y hy => ?_⟩
  have hm : (y : E) ∈ T.toFun.range := by
    rw [closed_range_eq_orthogonal_adjoint_kernel hd hR]
    exact hy
  obtain ⟨x,hxy,hx⟩ := h y hm
  have hh := adjoint_inner hd y x
  rw [hxy] at hh
  have hineq : ‖(y : E)‖ * ‖(y : E)‖ ≤ C * ‖T† y‖ * ‖(y : E)‖ := by
    calc
      _ = ‖⟪(y:E),(y:E)⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two]
      _ = ‖⟪T† y,(x:E)⟫_ℂ‖ := congrArg norm hh.symm
      _ ≤ ‖T† y‖ * ‖(x:E)‖ := norm_inner_le_norm _ _
      _ ≤ ‖T† y‖ * (C * ‖(y:E)‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = _ := by ring
  by_cases hy0 : (y : E) = 0
  · rw [hy0,norm_zero]
    positivity
  · exact le_of_mul_le_mul_right hineq (norm_pos_iff.mpr hy0)

theorem closed_range_estimate (hT : T.IsClosed) (hR : IsClosed (T.toFun.range : Set E)) :
    ∃ C > 0, ∀ x : T.domain, (x : E) ∈ (pker T)ᗮ → ‖(x : E)‖ ≤ C * ‖T x‖ := by
  obtain ⟨C,hC,h⟩ := exists_graph_preimage_norm hT hR
  refine ⟨C,hC,fun x hx => ?_⟩
  obtain ⟨z,hz,hn⟩ := h (T x) ⟨x,rfl⟩
  have h₁ : (z-x : T.domain).val ∈ pker T :=
    mem_pker.mpr ⟨(z-x).property, by change T (z-x) = 0; rw [LinearPMap.map_sub,hz,sub_self]⟩
  have h₂ := Submodule.inner_right_of_mem_orthogonal h₁ hx
  have h₃ : (z-x : T.domain).val + x.val = z.val := sub_add_cancel _ _
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₂
  rw [h₃] at he
  have hj : ‖(x : E)‖ ≤ ‖(z : E)‖ := by
    nlinarith [sq_nonneg ‖(z-x : T.domain).val‖,norm_nonneg (x:E),norm_nonneg (z:E)]
  exact hj.trans hn

omit [CompleteSpace E] in
theorem range_le_pker_of_square
    (hsq : ∀ x : T.domain, ∃ h : (T x : E) ∈ T.domain, T ⟨T x,h⟩ = 0) :
    T.toFun.range ≤ pker T := by
  rintro _ ⟨x,rfl⟩
  exact mem_pker.mpr (hsq x)

theorem differential_adjoint_inner_zero (hd : Dense (T.domain : Set E))
    (hsq : ∀ x : T.domain, ∃ h : (T x : E) ∈ T.domain, T ⟨T x,h⟩ = 0)
    (x : T.domain) (y : T†.domain) : ⟪T x,T† y⟫_ℂ = 0 := by
  obtain ⟨hm,he⟩ := hsq x
  have h := adjoint_inner hd y ⟨T x,hm⟩
  rw [he,inner_zero_right] at h
  rw [inner_eq_zero_symm]
  exact h

theorem pker_add_adjoint (hd : Dense (T.domain : Set E))
    (hsq : ∀ x : T.domain, ∃ h : (T x : E) ∈ T.domain, T ⟨T x,h⟩ = 0) :
    pker (T + T†) = pker T ⊓ pker T† := by
  ext x
  constructor
  · rintro hx
    obtain ⟨h,he⟩ := mem_pker.mp hx
    let u : T.domain := ⟨x,h.1⟩
    let v : T†.domain := ⟨x,h.2⟩
    have h₁ : T u + T† v = 0 := he
    have h₂ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (differential_adjoint_inner_zero hd hsq u v)
    rw [h₁,norm_zero,zero_mul] at h₂
    have h₃ : ‖T u‖ = 0 := by nlinarith [sq_nonneg ‖T† v‖]
    have h₄ : ‖T† v‖ = 0 := by nlinarith [sq_nonneg ‖T u‖]
    exact ⟨mem_pker.mpr ⟨h.1,norm_eq_zero.mp h₃⟩,mem_pker.mpr ⟨h.2,norm_eq_zero.mp h₄⟩⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨h₁,h₁'⟩ := mem_pker.mp hx
    obtain ⟨h₂,h₂'⟩ := mem_pker.mp hy
    have hm : x ∈ (T+T†).domain := ⟨h₁,h₂⟩
    refine mem_pker.mpr ⟨hm,?_⟩
    change T ⟨x,h₁⟩ + T† ⟨x,h₂⟩ = 0
    rw [h₁',h₂',add_zero]

end Bost.Lafforgue.Dirac
