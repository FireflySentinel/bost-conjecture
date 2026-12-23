module

public import Bost.Amenable.HigsonKasparovDiagonal

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap InnerProductSpace
open scoped ZeroAtInfty InnerProductSpace ComplexConjugate

namespace Bost.Amenable.HigsonKasparov

namespace OddTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : OddTransform H)

structure IsVacuum (ξ : H) : Prop where
  transform : D.transform ξ = 0
  root : D.root ξ = ξ
  grade : D.grade ξ = ξ

variable {D} {ξ : H}

theorem weight_vacuum (hξ : D.IsVacuum ξ) (x : ℝ) : D.weight x ξ = (1+(x:ℂ)^2)⁻¹ • ξ := by
  have hd : D.denominator x ξ = (1+(x:ℂ)^2) • ξ := by
    change ξ+(x:ℂ) • D.root ((x:ℂ) • D.root ξ) = _
    rw [hξ.root,map_smul,hξ.root,smul_smul,add_smul,one_smul,pow_two]
  have hn : (1+(x:ℂ)^2) ≠ 0 := by exact_mod_cast (show (0:ℝ) < 1+x^2 by positivity).ne'
  have h := congrArg (fun T : H →L[ℂ] H => T ξ) (D.weight_denominator x)
  change D.weight x (D.denominator x ξ) = ξ at h
  rw [hd,map_smul] at h
  rw [← inv_smul_smul₀ hn (D.weight x ξ),h]

theorem resolvent_vacuum (hξ : D.IsVacuum ξ) (x : ℝ) :
    D.resolvent x ξ = ((x:ℂ)-Complex.I)⁻¹ • ξ := by
  have hs : D.shifted x ξ+Complex.I • ξ = ((x:ℂ)+Complex.I) • ξ := by
    change D.transform ξ+(x:ℂ) • D.grade (D.root ξ)+Complex.I • ξ = _
    rw [hξ.transform,hξ.root,hξ.grade,zero_add,add_smul]
  have he : (1+(x:ℂ)^2)⁻¹*((x:ℂ)+Complex.I) = ((x:ℂ)-Complex.I)⁻¹ := by
    have hn : (1+(x:ℂ)^2) ≠ 0 := by exact_mod_cast (show (0:ℝ) < 1+x^2 by positivity).ne'
    refine eq_inv_of_mul_eq_one_left ?_
    have h : ((x:ℂ)+Complex.I)*((x:ℂ)-Complex.I) = 1+(x:ℂ)^2 := by
      linear_combination -Complex.I_sq
    rw [mul_assoc,h,inv_mul_cancel₀ hn]
  change D.shifted x (D.root (D.weight x ξ))+Complex.I • D.root (D.root (D.weight x ξ)) = _
  simp only [weight_vacuum hξ,map_smul,hξ.root]
  rw [smul_comm Complex.I,← smul_add,hs,smul_smul,he]

theorem star_resolvent_vacuum (hξ : D.IsVacuum ξ) (x : ℝ) :
    star (D.resolvent x) ξ = star (((x:ℂ)-Complex.I)⁻¹) • ξ := by
  have hs : D.shifted x ξ-Complex.I • ξ = ((x:ℂ)-Complex.I) • ξ := by
    change D.transform ξ+(x:ℂ) • D.grade (D.root ξ)-Complex.I • ξ = _
    rw [hξ.transform,hξ.root,hξ.grade,zero_add,sub_smul]
  have he : (1+(x:ℂ)^2)⁻¹*((x:ℂ)-Complex.I) = star (((x:ℂ)-Complex.I)⁻¹) := by
    have hn : (1+(x:ℂ)^2) ≠ 0 := by exact_mod_cast (show (0:ℝ) < 1+x^2 by positivity).ne'
    rw [star_inv₀,star_sub,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,sub_neg_eq_add]
    refine eq_inv_of_mul_eq_one_left ?_
    have h : ((x:ℂ)-Complex.I)*((x:ℂ)+Complex.I) = 1+(x:ℂ)^2 := by
      linear_combination -Complex.I_sq
    rw [mul_assoc,h,inv_mul_cancel₀ hn]
  rw [D.star_resolvent]
  change D.shifted x (D.root (D.weight x ξ))-Complex.I • D.root (D.root (D.weight x ξ)) = _
  simp only [weight_vacuum hξ,map_smul,hξ.root]
  rw [smul_comm Complex.I,← smul_sub,hs,smul_smul,he]

theorem fieldAt_vacuum (hξ : D.IsVacuum ξ) (x : ℝ) (f : C₀(ℝ,ℂ)) :
    D.fieldAt x f ξ = f x • ξ ∧ star (D.fieldAt x f) ξ = star (f x) • ξ := by
  let A : NonUnitalStarSubalgebra ℂ C₀(ℝ,ℂ) :=
    { carrier := {g | D.fieldAt x g ξ = g x • ξ ∧ star (D.fieldAt x g) ξ = star (g x) • ξ}
      zero_mem' := by
        constructor
        · rw [map_zero,zero_apply,ZeroAtInftyContinuousMap.zero_apply,zero_smul]
        · rw [map_zero,star_zero,zero_apply,ZeroAtInftyContinuousMap.zero_apply,star_zero,zero_smul]
      add_mem' := by
        intro a b ha hb
        constructor
        · rw [map_add,add_apply,ha.1,hb.1,← add_smul]
          rfl
        · rw [map_add,star_add,add_apply,ha.2,hb.2,← add_smul,← star_add]
          rfl
      mul_mem' := by
        intro a b ha hb
        constructor
        · change D.fieldAt x (a*b) ξ = (a x*b x) • ξ
          rw [map_mul]
          change D.fieldAt x a (D.fieldAt x b ξ) = _
          rw [hb.1,map_smul,ha.1,smul_smul,mul_comm]
        · change star (D.fieldAt x (a*b)) ξ = star (a x*b x) • ξ
          rw [map_mul,star_mul]
          change star (D.fieldAt x b) (star (D.fieldAt x a) ξ) = _
          rw [ha.2,map_smul,hb.2,smul_smul,← star_mul']
      smul_mem' := by
        intro c a ha
        constructor
        · change D.fieldAt x (c • a) ξ = (c*a x) • ξ
          rw [map_smul,smul_apply,ha.1,smul_smul]
        · change star (D.fieldAt x (c • a)) ξ = star (c*a x) • ξ
          rw [map_smul,star_smul,smul_apply,ha.2,smul_smul,← star_mul']
      star_mem' := by
        intro a ha
        constructor
        · change D.fieldAt x (star a) ξ = star (a x) • ξ
          rw [map_star]
          exact ha.2
        · change star (D.fieldAt x (star a)) ξ = star (star (a x)) • ξ
          rw [map_star,star_star,star_star]
          exact ha.1 }
  have hclosed : IsClosed (A : Set C₀(ℝ,ℂ)) := by
    have hF : Continuous (D.fieldAt x) := AddMonoidHomClass.continuous_of_bound (D.fieldAt x) 1
      fun a => (NonUnitalStarAlgHom.norm_apply_le (D.fieldAt x) a).trans_eq (one_mul _).symm
    have hx : Continuous fun a : C₀(ℝ,ℂ) => a x :=
      (LipschitzWith.of_dist_le_mul (K:=1) fun a b => by
        rw [NNReal.coe_one,one_mul]
        exact BoundedContinuousFunction.dist_coe_le_dist (f:=a.toBCF) (g:=b.toBCF) x).continuous
    exact (isClosed_eq (hF.clm_apply continuous_const) (hx.smul continuous_const)).inter
      (isClosed_eq (hF.star.clm_apply continuous_const) (hx.star.smul continuous_const))
  have hr : resolventFunction ∈ A := by
    constructor
    · rw [fieldAt_resolventFunction,resolventFunction_apply]
      exact resolvent_vacuum hξ x
    · rw [fieldAt_resolventFunction,resolventFunction_apply]
      exact star_resolvent_vacuum hξ x
  have hd : Dense (A : Set C₀(ℝ,ℂ)) :=
    dense_nonunitalStarSubalgebra A
      (fun s t hst => ⟨resolventFunction,hr,fun he => hst (resolventFunction_injective he)⟩)
      (fun t => ⟨resolventFunction,hr,resolventFunction_ne_zero t⟩)
  exact hclosed.closure_subset (hd f)

theorem fieldAt_mul_rankOne (hξ : D.IsVacuum ξ) (x : ℝ) (f : C₀(ℝ,ℂ)) :
    D.fieldAt x f*rankOne ℂ ξ ξ = f x • rankOne ℂ ξ ξ := by
  refine ContinuousLinearMap.ext fun v => ?_
  change D.fieldAt x f (⟪ξ,v⟫_ℂ • ξ) = f x • (⟪ξ,v⟫_ℂ • ξ)
  rw [map_smul,(fieldAt_vacuum hξ x f).1,smul_comm]

theorem rankOne_mul_fieldAt (hξ : D.IsVacuum ξ) (x : ℝ) (f : C₀(ℝ,ℂ)) :
    rankOne ℂ ξ ξ*D.fieldAt x f = f x • rankOne ℂ ξ ξ := by
  refine ContinuousLinearMap.ext fun v => ?_
  change ⟪ξ,D.fieldAt x f v⟫_ℂ • ξ = f x • (⟪ξ,v⟫_ℂ • ξ)
  have h : ⟪ξ,D.fieldAt x f v⟫_ℂ = f x*⟪ξ,v⟫_ℂ := by
    rw [← adjoint_inner_left,← star_eq_adjoint,(fieldAt_vacuum hξ x f).2,inner_smul_left,
      starRingEnd_apply,star_star]
  rw [h,smul_smul]

theorem commute_fieldAt_complement (hξ : D.IsVacuum ξ) (x : ℝ) (f : C₀(ℝ,ℂ)) :
    Commute (D.fieldAt x f) (1-rankOne ℂ ξ ξ) :=
  (Commute.one_right _).sub_right
    ((fieldAt_mul_rankOne hξ x f).trans (rankOne_mul_fieldAt hξ x f).symm)

theorem isStarProjection_complement (hn : ‖ξ‖ = 1) :
    IsStarProjection (1-rankOne ℂ ξ ξ : H →L[ℂ] H) :=
  (isStarProjection_rankOne_self hn).one_sub

def excitedHom (hξ : D.IsVacuum ξ) (hn : ‖ξ‖ = 1) : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] C₀(ℝ,H →L[ℂ] H) where
  toFun f := ⟨⟨fun x => D.fieldAt x f*(1-rankOne ℂ ξ ξ),
      (D.continuous_fieldAt f).mul continuous_const⟩,
    by
      have h := (D.tendsto_fieldAt_cocompact f).mul_const (1-rankOne ℂ ξ ξ : H →L[ℂ] H)
      rwa [zero_mul] at h⟩
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun x => by
    change D.fieldAt x (c • f)*_ = c • (D.fieldAt x f*_)
    rw [map_smul,smul_mul_assoc]
  map_zero' := ZeroAtInftyContinuousMap.ext fun x => by
    change D.fieldAt x 0*_ = 0
    rw [map_zero,zero_mul]
  map_add' f g := ZeroAtInftyContinuousMap.ext fun x => by
    change D.fieldAt x (f+g)*_ = D.fieldAt x f*_+D.fieldAt x g*_
    rw [map_add,add_mul]
  map_mul' f g := ZeroAtInftyContinuousMap.ext fun x => by
    change D.fieldAt x (f*g)*(1-rankOne ℂ ξ ξ) =
      D.fieldAt x f*(1-rankOne ℂ ξ ξ)*(D.fieldAt x g*(1-rankOne ℂ ξ ξ))
    have hP := (isStarProjection_complement hn).isIdempotentElem.eq
    rw [map_mul,mul_assoc (D.fieldAt x f) (1-rankOne ℂ ξ ξ),
      ← mul_assoc (1-rankOne ℂ ξ ξ) (D.fieldAt x g),← (commute_fieldAt_complement hξ x g).eq,
      mul_assoc (D.fieldAt x g),hP,mul_assoc]
  map_star' f := ZeroAtInftyContinuousMap.ext fun x => by
    change D.fieldAt x (star f)*(1-rankOne ℂ ξ ξ) = star (D.fieldAt x f*(1-rankOne ℂ ξ ξ))
    rw [star_mul,(isStarProjection_complement hn).isSelfAdjoint.star_eq,← map_star,
      (commute_fieldAt_complement hξ x (star f)).eq]

theorem excitedHom_apply (hξ : D.IsVacuum ξ) (hn : ‖ξ‖ = 1) (f : C₀(ℝ,ℂ)) (x : ℝ) :
    excitedHom hξ hn f x = D.fieldHom f x*(1-rankOne ℂ ξ ξ) := rfl

theorem fieldHom_eq_excitedHom_add (hξ : D.IsVacuum ξ) (hn : ‖ξ‖ = 1) (f : C₀(ℝ,ℂ)) (x : ℝ) :
    D.fieldHom f x = excitedHom hξ hn f x+f x • rankOne ℂ ξ ξ := by
  change D.fieldAt x f = D.fieldAt x f*(1-rankOne ℂ ξ ξ)+f x • rankOne ℂ ξ ξ
  rw [mul_sub,mul_one,fieldAt_mul_rankOne hξ,sub_add_cancel]

theorem IsVacuum.scale (hξ : D.IsVacuum ξ) (t : ℝ) (ht : 0<t) : (D.scale t ht).IsVacuum ξ := by
  let S := D.scaleFactor t
  have hM : D.scaleMetric t ξ = ξ := by
    change (t:ℂ) • D.transform ((t:ℂ) • D.transform ξ)+D.root (D.root ξ) = ξ
    rw [hξ.transform,smul_zero,map_zero,smul_zero,hξ.root,hξ.root,zero_add]
  have h₁ : S (S ξ) = ξ := by
    have hc : Commute S (D.scaleMetric t) := Commute.cfc_real (Commute.refl (D.scaleMetric t)) _
    have h : S*S*D.scaleMetric t = 1 := by
      rw [mul_assoc,hc.eq,← mul_assoc,hc.eq]
      exact D.scaleFactor_square t ht
    have h' := congrArg (fun T : H →L[ℂ] H => T ξ) h
    change S (S (D.scaleMetric t ξ)) = ξ at h'
    rwa [hM] at h'
  have hS : S ξ = ξ := by
    have h0 : 0 ≤ S := cfc_nonneg fun r _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
    obtain ⟨u,hu⟩ := CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_left h0 : (1:H →L[ℂ] H) ≤ S+1)
    have h : (u:H →L[ℂ] H) (S ξ-ξ) = 0 := by
      rw [hu]
      change S (S ξ-ξ)+(S ξ-ξ) = 0
      rw [map_sub,h₁,sub_add_sub_cancel,sub_self]
    have h' := congrArg (fun v => (↑u⁻¹ : H →L[ℂ] H) v) h
    change ((↑u⁻¹ : H →L[ℂ] H)*(u:H →L[ℂ] H)) (S ξ-ξ) = (↑u⁻¹ : H →L[ℂ] H) 0 at h'
    rw [u.inv_mul,map_zero] at h'
    exact sub_eq_zero.mp h'
  refine ⟨?_,?_,hξ.grade⟩
  · change (t:ℂ) • D.transform (S ξ) = 0
    rw [hS,hξ.transform,smul_zero]
  · change D.root (S ξ) = ξ
    rw [hS,hξ.root]

theorem comparable_scale_scale (D : OddTransform H) {s t : ℝ} (hs : 0<s) (ht : 0<t) :
    Comparable (D.scale s hs) (D.scale t ht) (|t-s|/s) := by
  let N (r : ℝ) := D.scaleMetric r*D.scaleFactor r
  refine ⟨rfl,univ,dense_univ,fun u _ => ?_⟩
  let w := D.scaleFactor s u
  have hw : N s w = u := (D.scaleFactor_inverse s hs u).2
  have h₁ : D.scaleFactor t (N t w) = w := (D.scaleFactor_inverse t ht w).1
  refine ⟨N t w,?_,?_⟩
  · change D.root (D.scaleFactor t (N t w)) = D.root w
    rw [h₁]
  · change ‖(t:ℂ) • D.transform (D.scaleFactor t (N t w))-(s:ℂ) • D.transform w‖ ≤
      |t-s|/s*‖(s:ℂ) • D.transform w‖
    rw [h₁,← sub_smul,← Complex.ofReal_sub,norm_smul,norm_smul,Complex.norm_real,
      Complex.norm_real,Real.norm_of_nonneg hs.le,Real.norm_eq_abs,← mul_assoc,
      div_mul_cancel₀ _ hs.ne']

theorem continuous_fieldHom_scale (D : OddTransform H) (f : C₀(ℝ,ℂ)) :
    Continuous fun t : Ioi (0:ℝ) => (D.scale t.val t.property).fieldHom f := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have hε : Tendsto (fun t : Ioi (0:ℝ) => |t.val-s.val|/s.val) (𝓝 s) (𝓝 0) := by
    have h := (((continuous_subtype_val.sub continuous_const).abs).div_const s.val).tendsto s
      (f:=fun t : Ioi (0:ℝ) => |t.val-s.val|/s.val)
    rwa [sub_self,abs_zero,zero_div] at h
  have h := tendsto_fieldHom_sub (l:=𝓝 s) (fun _ => D.scale s.val s.property)
    (fun t : Ioi (0:ℝ) => D.scale t.val t.property) _ hε
    (Eventually.of_forall fun _ => div_nonneg (abs_nonneg _) (le_of_lt s.property))
    (Eventually.of_forall fun t => D.comparable_scale_scale s.property t.property) f
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (h.congr fun t => ?_)
  exact norm_sub_rev _ _

end OddTransform

namespace FockSpace

attribute [local irreducible] monomial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def vacuum : Fock H := monomial (Fin.elim0 : Fin 0 → H) (Fin.elim0 : Fin 0 → H)

theorem norm_vacuum : ‖vacuum (H:=H)‖ = 1 := by
  have h : ⟪vacuum (H:=H),vacuum⟫_ℂ = 1 := by
    rw [vacuum,inner_monomial]
    simp [bosonForm,fermionForm,Matrix.permanent]
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),h,RCLike.one_re,Real.sqrt_one]

namespace Diagonalization

variable {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} {ι : Type*} (E : Diagonalization D h ι)

theorem oddTransform_isVacuum : E.oddTransform.IsVacuum vacuum := by
  let p : Mode ι := ⟨0,0,Fin.elim0,Fin.elim0⟩
  have hv : E.basisVector p = vacuum :=
    congrArg₂ monomial (funext fun i : Fin 0 => i.elim0) (funext fun i : Fin 0 => i.elim0)
  let v : E.block (count p) := ⟨E.basisVector p,E.basisVector_mem p⟩
  have hs : E.scale (count p) = 1 := by
    have hc : count p = 0 := by
      change (∑ i : Fin 0,{p.boson i})+(∑ j : Fin 0,{p.fermion j}) = (0 : Multiset ι)
      rw [Fin.sum_univ_zero,add_zero]
    rw [scale,hc,energy,Multiset.map_zero,Multiset.sum_zero,mul_zero,add_zero,Real.sqrt_one,inv_one]
  have ha : E.action p = 0 := by
    change (Real.sqrt 2 : ℂ) •
      ((∑ j : Fin 0,(E.weight (p.boson j) : ℂ) • E.basisVector (lowMode p j))+
        ∑ j : Fin 0,((-1:ℂ)^(j:ℕ)*(E.weight (p.fermion j) : ℂ)) •
          E.basisVector (raiseMode p j)) = 0
    rw [Fin.sum_univ_zero,Fin.sum_univ_zero,add_zero,smul_zero]
  refine ⟨?_,?_,?_⟩
  · rw [← hv]
    change E.blockDiagonal E.transformBlock E.norm_transformBlock_le (v : Fock H) = 0
    rw [E.blockDiagonal_block]
    change (E.scale (count p) : ℂ) • (E.blockOperator (count p) v : Fock H) = 0
    rw [E.blockOperator_basisVector p,ha,smul_zero]
  · rw [← hv]
    change E.blockDiagonal E.rootBlock
      (fun ν => (E.norm_rootBlock_le ν).trans (E.scale_le_one ν)) (v : Fock H) = E.basisVector p
    rw [E.blockDiagonal_block]
    change (E.scale (count p) : ℂ) • E.basisVector p = E.basisVector p
    rw [hs,Complex.ofReal_one,one_smul]
  · change parity H (vacuum (H:=H)) = vacuum
    rw [vacuum,parity_monomial,pow_zero,one_smul]

end Diagonalization

end FockSpace

end Bost.Amenable.HigsonKasparov
