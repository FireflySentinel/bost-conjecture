module

public import Bost.Amenable.HigsonKasparovGaussianEmbedding
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public noncomputable section

open Set Filter Topology Equiv
open scoped InnerProductSpace ComplexConjugate

namespace Bost.Amenable.HigsonKasparov

namespace FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pairing {n : ℕ} (u w : Fin n → H) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪u i,w j⟫_ℝ

def bosonForm {n : ℕ} (u w : Fin n → H) : ℝ := (pairing u w).permanent

def fermionForm {n : ℕ} (u w : Fin n → H) : ℝ := (pairing u w).det

theorem pairing_transpose {n : ℕ} (u w : Fin n → H) : (pairing u w).transpose=pairing w u := by
  apply Matrix.ext
  intro i j
  exact real_inner_comm _ _

theorem bosonForm_comm {n : ℕ} (u w : Fin n → H) : bosonForm u w=bosonForm w u := by
  rw [bosonForm,← Matrix.permanent_transpose,pairing_transpose,bosonForm]

theorem fermionForm_comm {n : ℕ} (u w : Fin n → H) : fermionForm u w=fermionForm w u := by
  rw [fermionForm,← Matrix.det_transpose,pairing_transpose,fermionForm]

structure Mode (H : Type*) where
  bosons : ℕ
  fermions : ℕ
  boson : Fin bosons → H
  fermion : Fin fermions → H

def form (p q : Mode H) : ℝ :=
  if h : q.bosons=p.bosons ∧ q.fermions=p.fermions then
    bosonForm p.boson (q.boson ∘ Fin.cast h.1.symm)*
      fermionForm p.fermion (q.fermion ∘ Fin.cast h.2.symm)
  else 0

theorem form_mk {k l : ℕ} (u w : Fin k → H) (v z : Fin l → H) :
    form ⟨k,l,u,v⟩ ⟨k,l,w,z⟩=bosonForm u w*fermionForm v z := by
  rw [form,dite_eq_left ⟨rfl,rfl⟩]
  rfl

theorem form_eq_zero {p q : Mode H} (h : ¬(q.bosons=p.bosons ∧ q.fermions=p.fermions)) :
    form p q=0 := dite_eq_right h

theorem form_comm (p q : Mode H) : form p q=form q p := by
  obtain ⟨k,l,u,v⟩ := p
  obtain ⟨k',l',w,z⟩ := q
  by_cases h : k'=k ∧ l'=l
  · obtain ⟨rfl,rfl⟩ := h
    rw [form_mk,form_mk,bosonForm_comm,fermionForm_comm]
  · rw [form_eq_zero h,form_eq_zero fun h' => h ⟨h'.1.symm,h'.2.symm⟩]

theorem sum_coefficients {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (e : OrthonormalBasis ι ℝ E) {n : ℕ} (χ : Perm (Fin n) → ℝ)
    (hχ : ∀ ρ τ, χ (ρ*τ)*χ τ=χ ρ) (u w : Fin n → E) :
    ∑ f : Fin n → ι,(∑ σ,χ σ*∏ i,⟪u (σ i),e (f i)⟫_ℝ)*(∑ τ,χ τ*∏ i,⟪e (f i),w (τ i)⟫_ℝ)=
      (n.factorial:ℝ)*∑ ρ,χ ρ*∏ i,⟪u (ρ i),w i⟫_ℝ := by
  classical
  have hs (σ τ : Perm (Fin n)) :
      ∑ f : Fin n → ι,(∏ i,⟪u (σ i),e (f i)⟫_ℝ)*∏ i,⟪e (f i),w (τ i)⟫_ℝ=
        ∏ i,⟪u (σ i),w (τ i)⟫_ℝ := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => ⟪u (σ i),e j⟫_ℝ*⟪e j,w (τ i)⟫_ℝ)]
    exact Finset.prod_congr rfl fun i _ => e.sum_inner_mul_inner _ _
  calc
    _ = ∑ σ,∑ τ,χ σ*χ τ*∏ i,⟪u (σ i),w (τ i)⟫_ℝ := by
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← hs,Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    _ = ∑ τ : Perm (Fin n),∑ ρ,χ ρ*∏ i,⟪u (ρ i),w i⟫_ℝ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Equiv.sum_comp (Equiv.mulRight τ)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      change χ (ρ*τ)*χ τ*∏ i,⟪u (ρ (τ i)),w (τ i)⟫_ℝ=_
      rw [hχ,Equiv.prod_comp τ fun i => ⟪u (ρ i),w i⟫_ℝ]
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  (e : OrthonormalBasis ι ℝ E)

def bosonFeature {n : ℕ} (u : Fin n → E) (f : Fin n → ι) : ℝ :=
  ∑ σ : Perm (Fin n),∏ i,⟪u (σ i),e (f i)⟫_ℝ

def fermionFeature {n : ℕ} (v : Fin n → E) (g : Fin n → ι) : ℝ :=
  ∑ σ : Perm (Fin n),((Perm.sign σ : ℤ):ℝ)*∏ i,⟪v (σ i),e (g i)⟫_ℝ

theorem sum_bosonFeature {n : ℕ} (u w : Fin n → E) :
    ∑ f,bosonFeature e u f*bosonFeature e w f=(n.factorial:ℝ)*bosonForm u w := by
  have h := sum_coefficients e (fun _ => 1) (fun _ _ => mul_one 1) u w
  simp only [one_mul] at h
  refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) h
  exact congrArg _ (Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ =>
    real_inner_comm _ _)

theorem sum_fermionFeature {n : ℕ} (v z : Fin n → E) :
    ∑ g,fermionFeature e v g*fermionFeature e z g=(n.factorial:ℝ)*fermionForm v z := by
  have h := sum_coefficients e (fun σ => ((Perm.sign σ : ℤ):ℝ)) (fun ρ τ => by
    rw [map_mul,Units.val_mul,Int.cast_mul,mul_assoc,← Int.cast_mul,← Units.val_mul,
      Int.units_mul_self,Units.val_one,Int.cast_one,mul_one]) v z
  rw [fermionForm,Matrix.det_apply']
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h
  exact congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (Finset.prod_congr rfl fun i _ => real_inner_comm _ _))

def feature {k l : ℕ} (u : Fin k → E) (v : Fin l → E) :
    EuclideanSpace ℂ ((Fin k → ι) × (Fin l → ι)) :=
  WithLp.toLp 2 fun a =>
    ((bosonFeature e u a.1*fermionFeature e v a.2/Real.sqrt (k.factorial*l.factorial) : ℝ) : ℂ)

theorem inner_feature {k l : ℕ} (u w : Fin k → E) (v z : Fin l → E) :
    ⟪feature e u v,feature e w z⟫_ℂ=((bosonForm u w*fermionForm v z : ℝ) : ℂ) := by
  have hc : (0:ℝ)<k.factorial*l.factorial := by
    exact_mod_cast Nat.mul_pos k.factorial_pos l.factorial_pos
  have h : ∑ a : (Fin k → ι) × (Fin l → ι),
      (bosonFeature e u a.1*fermionFeature e v a.2/Real.sqrt (k.factorial*l.factorial))*
        (bosonFeature e w a.1*fermionFeature e z a.2/Real.sqrt (k.factorial*l.factorial))=
      bosonForm u w*fermionForm v z := by
    have h₁ (a : (Fin k → ι) × (Fin l → ι)) :
        (bosonFeature e u a.1*fermionFeature e v a.2/Real.sqrt (k.factorial*l.factorial))*
          (bosonFeature e w a.1*fermionFeature e z a.2/Real.sqrt (k.factorial*l.factorial))=
        (bosonFeature e u a.1*bosonFeature e w a.1)*
          (fermionFeature e v a.2*fermionFeature e z a.2)/(k.factorial*l.factorial) := by
      rw [div_mul_div_comm,Real.mul_self_sqrt hc.le]
      ring
    simp_rw [h₁]
    rw [← Finset.sum_div,Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum,sum_bosonFeature,
      sum_fermionFeature,div_eq_iff hc.ne']
    ring
  rw [← h,PiLp.inner_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ⟪((_ : ℝ) : ℂ),((_ : ℝ) : ℂ)⟫_ℂ=_
  rw [RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]

def kernelMatrix : Matrix (Mode H) (Mode H) (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun p q => (form p q : ℂ) • (1 : ℂ →L[ℂ] ℂ)

theorem kernelMatrix_isHermitian : (kernelMatrix (H:=H)).IsHermitian := by
  apply Matrix.ext
  intro p q
  change star ((form q p : ℂ) • (1 : ℂ →L[ℂ] ℂ))=(form p q : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  rw [star_smul,star_one,form_comm q p,Complex.star_def,Complex.conj_ofReal]

theorem kernelMatrix_posSemidef : (kernelMatrix (H:=H)).PosSemidef := by
  classical
  apply RKHS.posSemidef_iff_re_sum_kernel'.mpr
  refine ⟨kernelMatrix_isHermitian,fun c => ?_⟩
  let s := c.support
  let S : Set H := ⋃ p ∈ s,range p.boson ∪ range p.fermion
  have hS : S.Finite := s.finite_toSet.biUnion fun p _ => (finite_range _).union (finite_range _)
  let V := Submodule.span ℝ S
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hS
  let e := stdOrthonormalBasis ℝ V
  have hb (p : Mode H) (hp : p ∈ s) (i : Fin p.bosons) : p.boson i ∈ V :=
    Submodule.subset_span (mem_biUnion hp (Or.inl ⟨i,rfl⟩))
  have hf (p : Mode H) (hp : p ∈ s) (i : Fin p.fermions) : p.fermion i ∈ V :=
    Submodule.subset_span (mem_biUnion hp (Or.inr ⟨i,rfl⟩))
  let size (p : Mode H) : ℕ × ℕ := (p.bosons,p.fermions)
  let term (p q : Mode H) : ℂ := ⟪kernelMatrix q p (c p),c q⟫_ℂ
  have hterm (p q : Mode H) : term p q=(form q p : ℂ)*(conj (c p)*c q) := by
    change ⟪(form q p : ℂ) • c p,c q⟫_ℂ=_
    rw [inner_smul_left,Complex.conj_ofReal,RCLike.inner_apply,mul_comm (c q)]
  change 0 ≤ RCLike.re (∑ p ∈ s,∑ q ∈ s,term p q)
  have hsplit : ∑ p ∈ s,∑ q ∈ s,term p q=
      ∑ t ∈ s.image size,∑ p ∈ s with size p=t,∑ q ∈ s with size q=t,term p q := by
    rw [← Finset.sum_fiberwise_of_maps_to (t:=s.image size)
      (fun p hp => Finset.mem_image_of_mem size hp) fun p => ∑ q ∈ s,term p q]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p hp => ?_
    refine (Finset.sum_filter_of_ne fun q _ h => ?_).symm
    by_contra hn
    refine h ?_
    have hz : form q p=0 := form_eq_zero fun h' => hn (by
      rw [← (Finset.mem_filter.mp hp).2]
      exact (Prod.ext h'.1 h'.2).symm)
    rw [hterm,hz,Complex.ofReal_zero,zero_mul]
  rw [hsplit,map_sum]
  refine Finset.sum_nonneg fun t _ => ?_
  obtain ⟨k,l⟩ := t
  let ψ (p : Mode H) : EuclideanSpace ℂ ((Fin k → Fin (Module.finrank ℝ V)) ×
      (Fin l → Fin (Module.finrank ℝ V))) :=
    if h : p ∈ s ∧ p.bosons=k ∧ p.fermions=l then
      feature e (fun i => ⟨p.boson (Fin.cast h.2.1.symm i),hb p h.1 _⟩)
        (fun i => ⟨p.fermion (Fin.cast h.2.2.symm i),hf p h.1 _⟩)
    else 0
  have hψ (p q : Mode H) (hp : p ∈ s ∧ size p=(k,l)) (hq : q ∈ s ∧ size q=(k,l)) :
      (form q p : ℂ)=⟪ψ p,ψ q⟫_ℂ := by
    obtain ⟨hps,hpt⟩ := hp
    obtain ⟨hqs,hqt⟩ := hq
    obtain ⟨pk,pl,pu,pv⟩ := p
    obtain ⟨qk,ql,qu,qv⟩ := q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpt
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hqt
    simp only [ψ,hps,hqs,and_self,dite_true,Fin.cast_eq_self]
    rw [inner_feature,form_comm,form_mk]
    rfl
  have h : ∑ p ∈ s with size p=(k,l),∑ q ∈ s with size q=(k,l),term p q=
      ⟪∑ p ∈ s with size p=(k,l),c p • ψ p,∑ q ∈ s with size q=(k,l),c q • ψ q⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hterm,hψ p q (Finset.mem_filter.mp hp) (Finset.mem_filter.mp hq),inner_smul_left,
      inner_smul_right]
    ring
  rw [h,inner_self_eq_norm_sq]
  positivity

end FockSpace

open FockSpace

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

instance : Fact ((kernelMatrix (H:=H)).PosSemidef) := ⟨kernelMatrix_posSemidef⟩

def Fock := RKHS.OfKernel (kernelMatrix (H:=H))

instance : NormedAddCommGroup (Fock H) :=
  inferInstanceAs (NormedAddCommGroup (RKHS.OfKernel (kernelMatrix (H:=H))))

instance : InnerProductSpace ℂ (Fock H) :=
  inferInstanceAs (InnerProductSpace ℂ (RKHS.OfKernel (kernelMatrix (H:=H))))

instance : CompleteSpace (Fock H) :=
  inferInstanceAs (CompleteSpace (RKHS.OfKernel (kernelMatrix (H:=H))))

instance : RKHS ℂ (Fock H) (Mode H) ℂ :=
  inferInstanceAs (RKHS ℂ (RKHS.OfKernel (kernelMatrix (H:=H))) (Mode H) ℂ)

namespace FockSpace

variable {H}

def vector (p : Mode H) : Fock H := RKHS.kerFun (RKHS.OfKernel (kernelMatrix (H:=H))) p 1

theorem inner_vector (p q : Mode H) : ⟪vector p,vector q⟫_ℂ=(form p q : ℂ) := by
  change ⟪RKHS.kerFun (RKHS.OfKernel (kernelMatrix (H:=H))) p 1,
    RKHS.kerFun (RKHS.OfKernel (kernelMatrix (H:=H))) q 1⟫_ℂ=_
  rw [← RKHS.kernel_inner,RKHS.OfKernel.kernel_ofKernel]
  change ⟪(form q p : ℂ) • (1:ℂ),(1:ℂ)⟫_ℂ=_
  rw [smul_eq_mul,mul_one,RCLike.inner_apply,one_mul,Complex.conj_ofReal,form_comm]

theorem dense_span_vector : Dense (Submodule.span ℂ (range (vector (H:=H))) : Set (Fock H)) := by
  have h : Dense ((Submodule.span ℂ {RKHS.kerFun (RKHS.OfKernel (kernelMatrix (H:=H))) x v |
      (x) (v)}) : Set (RKHS.OfKernel (kernelMatrix (H:=H)))) := by
    rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,RKHS.kerFun_dense,
      Submodule.top_coe]
  have hs : Submodule.span ℂ {RKHS.kerFun (RKHS.OfKernel (kernelMatrix (H:=H))) x v | (x) (v)} ≤
      Submodule.span ℂ (range fun p => RKHS.kerFun (RKHS.OfKernel (kernelMatrix (H:=H))) p 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,v,rfl⟩
    have hv : RKHS.kerFun (RKHS.OfKernel (kernelMatrix (H:=H))) p v=
        v • RKHS.kerFun (RKHS.OfKernel (kernelMatrix (H:=H))) p 1 := by
      rw [← map_smul,smul_eq_mul,mul_one]
    rw [hv]
    exact Submodule.smul_mem _ v (Submodule.subset_span ⟨p,rfl⟩)
  exact h.mono hs

theorem eq_zero_of_inner {s : Set (Fock H)} (hs : Dense (Submodule.span ℂ s : Set (Fock H)))
    {a : Fock H} (h : ∀ x ∈ s,⟪x,a⟫_ℂ=0) : a=0 := by
  have ha : a ∈ (Submodule.span ℂ s)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
    | smul c x _ hx => rw [inner_smul_left,hx,mul_zero]
  have ht : (Submodule.span ℂ s).topologicalClosure=⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp hs
  rwa [Submodule.topologicalClosure_eq_top_iff.mp ht,Submodule.mem_bot] at ha

theorem eq_of_inner_vector {a b : Fock H} (h : ∀ p,⟪vector p,a⟫_ℂ=⟪vector p,b⟫_ℂ) : a=b := by
  refine sub_eq_zero.mp (eq_zero_of_inner (dense_span_vector (H:=H)) ?_)
  rintro _ ⟨p,rfl⟩
  rw [inner_sub_right,h,sub_self]

def monomial {k l : ℕ} (u : Fin k → H) (v : Fin l → H) : Fock H := vector ⟨k,l,u,v⟩

theorem inner_monomial {k l : ℕ} (u w : Fin k → H) (v z : Fin l → H) :
    ⟪monomial u v,monomial w z⟫_ℂ=((bosonForm u w*fermionForm v z : ℝ) : ℂ) := by
  rw [monomial,monomial,inner_vector,form_mk]

theorem inner_monomial_ne {k l k' l' : ℕ} (u : Fin k → H) (v : Fin l → H) (w : Fin k' → H)
    (z : Fin l' → H) (h : ¬(k'=k ∧ l'=l)) : ⟪monomial u v,monomial w z⟫_ℂ=0 := by
  rw [monomial,monomial,inner_vector,form_eq_zero h,Complex.ofReal_zero]

def bosonMultilinear {n : ℕ} (a : Fin n → H) : MultilinearMap ℝ (fun _ : Fin n => H) ℝ :=
  ∑ σ : Perm (Fin n),(MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compLinearMap
    fun j => innerₛₗ ℝ (a (σ j))

theorem bosonMultilinear_apply {n : ℕ} (a u : Fin n → H) :
    bosonMultilinear a u=bosonForm a u := by
  simp only [bosonMultilinear,sum_apply,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  rfl

def fermionAlternating {n : ℕ} (a : Fin n → H) : H [⋀^Fin n]→ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating (R:=ℝ) (n:=Fin n)).compLinearMap
    (LinearMap.pi fun i => innerₛₗ ℝ (a i))

theorem fermionAlternating_apply {n : ℕ} (a v : Fin n → H) :
    fermionAlternating a v=fermionForm a v := by
  rw [fermionForm,← Matrix.det_transpose]
  rfl

def bosonMap (k : ℕ) {l : ℕ} (v : Fin l → H) : MultilinearMap ℝ (fun _ : Fin k => H) (Fock H) where
  toFun u := monomial u v
  map_update_add' := by
    intro _ u i x y
    refine eq_of_inner_vector fun ⟨k',l',a,b⟩ => ?_
    rw [inner_add_right]
    change ⟪monomial a b,monomial _ v⟫_ℂ=⟪monomial a b,monomial _ v⟫_ℂ+
      ⟪monomial a b,monomial _ v⟫_ℂ
    by_cases h : k=k' ∧ l=l'
    · obtain ⟨rfl,rfl⟩ := h
      simp only [inner_monomial,← bosonMultilinear_apply,MultilinearMap.map_update_add,add_mul,
        Complex.ofReal_add]
    · simp only [inner_monomial_ne _ _ _ _ h,add_zero]
  map_update_smul' := by
    intro _ u i c x
    refine eq_of_inner_vector fun ⟨k',l',a,b⟩ => ?_
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) c (monomial (Function.update u i x) v),inner_smul_right]
    change ⟪monomial a b,monomial _ v⟫_ℂ=(c:ℂ)*⟪monomial a b,monomial _ v⟫_ℂ
    by_cases h : k=k' ∧ l=l'
    · obtain ⟨rfl,rfl⟩ := h
      simp only [inner_monomial,← bosonMultilinear_apply,MultilinearMap.map_update_smul,
        smul_eq_mul,mul_assoc,Complex.ofReal_mul]
    · simp only [inner_monomial_ne _ _ _ _ h,mul_zero]

def fermionMap {k : ℕ} (u : Fin k → H) (l : ℕ) : H [⋀^Fin l]→ₗ[ℝ] Fock H where
  toFun v := monomial u v
  map_update_add' := by
    intro _ v i x y
    refine eq_of_inner_vector fun ⟨k',l',a,b⟩ => ?_
    rw [inner_add_right]
    change ⟪monomial a b,monomial u _⟫_ℂ=⟪monomial a b,monomial u _⟫_ℂ+
      ⟪monomial a b,monomial u _⟫_ℂ
    by_cases h : k=k' ∧ l=l'
    · obtain ⟨rfl,rfl⟩ := h
      simp only [inner_monomial,← fermionAlternating_apply,AlternatingMap.map_update_add,mul_add,
        Complex.ofReal_add]
    · simp only [inner_monomial_ne _ _ _ _ h,add_zero]
  map_update_smul' := by
    intro _ v i c x
    refine eq_of_inner_vector fun ⟨k',l',a,b⟩ => ?_
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) c (monomial u (Function.update v i x)),inner_smul_right]
    change ⟪monomial a b,monomial u _⟫_ℂ=(c:ℂ)*⟪monomial a b,monomial u _⟫_ℂ
    by_cases h : k=k' ∧ l=l'
    · obtain ⟨rfl,rfl⟩ := h
      simp only [inner_monomial,← fermionAlternating_apply,AlternatingMap.map_update_smul,
        smul_eq_mul,mul_left_comm,Complex.ofReal_mul]
    · simp only [inner_monomial_ne _ _ _ _ h,mul_zero]
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    refine eq_of_inner_vector fun ⟨k',l',a,b⟩ => ?_
    rw [inner_zero_right]
    change ⟪monomial a b,monomial u v⟫_ℂ=0
    by_cases h : k=k' ∧ l=l'
    · obtain ⟨rfl,rfl⟩ := h
      rw [inner_monomial,← fermionAlternating_apply,
        (fermionAlternating b).map_eq_zero_of_eq v hv hij,mul_zero,Complex.ofReal_zero]
    · exact inner_monomial_ne _ _ _ _ h

theorem monomial_perm {k l : ℕ} (σ : Perm (Fin k)) (u : Fin k → H) (v : Fin l → H) :
    monomial (u ∘ σ) v=monomial u v := by
  refine eq_of_inner_vector fun ⟨k',l',a,b⟩ => ?_
  change ⟪monomial a b,monomial _ v⟫_ℂ=⟪monomial a b,monomial u v⟫_ℂ
  by_cases h : k=k' ∧ l=l'
  · obtain ⟨rfl,rfl⟩ := h
    have he : bosonForm a (u ∘ σ)=bosonForm a u :=
      Matrix.permanent_permute_rows σ (pairing a u)
    rw [inner_monomial,inner_monomial,he]
  · rw [inner_monomial_ne _ _ _ _ h,inner_monomial_ne _ _ _ _ h]

theorem continuous_monomial (k l : ℕ) :
    Continuous fun p : (Fin k → H) × (Fin l → H) => monomial p.1 p.2 := by
  have hp {n : ℕ} {X : Type _} [TopologicalSpace X] (a b : X → Fin n → H) (ha : Continuous a)
      (hb : Continuous b) : Continuous fun x => pairing (a x) (b x) :=
    continuous_matrix fun i j => ((continuous_apply i).comp ha).inner ((continuous_apply j).comp hb)
  have hf {X : Type _} [TopologicalSpace X] (a b : X → (Fin k → H) × (Fin l → H))
      (ha : Continuous a) (hb : Continuous b) :
      Continuous fun x => ⟪monomial (a x).1 (a x).2,monomial (b x).1 (b x).2⟫_ℂ := by
    simp only [inner_monomial]
    refine Complex.continuous_ofReal.comp (Continuous.mul ?_ (hp _ _ ha.snd hb.snd).matrix_det)
    exact continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun i _ =>
      (hp _ _ ha.fst hb.fst).matrix_elem _ _
  refine continuous_iff_continuousAt.mpr fun q => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous fun p : (Fin k → H) × (Fin l → H) =>
      Real.sqrt (RCLike.re (⟪monomial p.1 p.2,monomial p.1 p.2⟫_ℂ-⟪monomial p.1 p.2,monomial q.1 q.2⟫_ℂ-
        (⟪monomial q.1 q.2,monomial p.1 p.2⟫_ℂ-⟪monomial q.1 q.2,monomial q.1 q.2⟫_ℂ))) :=
    Real.continuous_sqrt.comp (RCLike.continuous_re.comp
      (((hf _ _ continuous_id continuous_id).sub (hf _ _ continuous_id continuous_const)).sub
        ((hf _ _ continuous_const continuous_id).sub continuous_const)))
  have he (p : (Fin k → H) × (Fin l → H)) : ‖monomial p.1 p.2-monomial q.1 q.2‖=
      Real.sqrt (RCLike.re (⟪monomial p.1 p.2,monomial p.1 p.2⟫_ℂ-⟪monomial p.1 p.2,monomial q.1 q.2⟫_ℂ-
        (⟪monomial q.1 q.2,monomial p.1 p.2⟫_ℂ-⟪monomial q.1 q.2,monomial q.1 q.2⟫_ℂ))) := by
    rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),inner_sub_sub_self]
    congr 2
    ring
  simp only [he]
  simpa only [sub_self,map_zero,Real.sqrt_zero] using h.tendsto q

theorem multilinear_eq_zero_of_span {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin n => H) M) {s : Set H}
    (h : ∀ u : Fin n → H,(∀ i,u i ∈ s) → f u=0) (u : Fin n → H)
    (hu : ∀ i,u i ∈ Submodule.span ℝ s) : f u=0 := by
  have key (t : Finset (Fin n)) : ∀ u : Fin n → H,(∀ i ∈ t,u i ∈ Submodule.span ℝ s) →
      (∀ i ∉ t,u i ∈ s) → f u=0 := by
    induction t using Finset.induction with
    | empty => exact fun u _ h₂ => h u fun i => h₂ i (Finset.notMem_empty i)
    | insert j t hj ih =>
      intro u h₁ h₂
      have hx : ∀ x ∈ Submodule.span ℝ s,f (Function.update u j x)=0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          refine ih _ (fun i hi => ?_) fun i hi => ?_
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
            exact h₁ i (Finset.mem_insert_of_mem hi)
          · by_cases hij : i=j
            · subst i
              rwa [Function.update_self]
            · rw [Function.update_of_ne hij]
              exact h₂ i (by simp [hij,hi])
        | zero => exact f.map_coord_zero j (Function.update_self ..)
        | add x y _ _ hx hy => rw [f.map_update_add,hx,hy,add_zero]
        | smul c x _ hx => rw [f.map_update_smul,hx,smul_zero]
      simpa only [Function.update_eq_self] using hx (u j) (h₁ j (Finset.mem_insert_self ..))
  exact key Finset.univ u (fun i _ => hu i) fun i hi => absurd (Finset.mem_univ i) hi

theorem dense_span_monomial_of {s : Set H} (hs : Dense (Submodule.span ℝ s : Set H)) :
    Dense (Submodule.span ℂ {x : Fock H | ∃ (k l : ℕ) (u : Fin k → H) (v : Fin l → H),
      (∀ i,u i ∈ s) ∧ (∀ i,v i ∈ s) ∧ x=monomial u v} : Set (Fock H)) := by
  let G : Set (Fock H) := {x | ∃ (k l : ℕ) (u : Fin k → H) (v : Fin l → H),
    (∀ i,u i ∈ s) ∧ (∀ i,v i ∈ s) ∧ x=monomial u v}
  change Dense (Submodule.span ℂ G : Set (Fock H))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro a ha
  have h₀ (k l : ℕ) (u : Fin k → H) (v : Fin l → H) (hu : ∀ i,u i ∈ s) (hv : ∀ i,v i ∈ s) :
      ⟪a,monomial u v⟫_ℂ=0 :=
    inner_eq_zero_symm.mp (Submodule.mem_orthogonal _ _ |>.mp ha _
      (Submodule.subset_span ⟨k,l,u,v,hu,hv,rfl⟩))
  let L : Fock H →ₗ[ℝ] ℂ := (innerSL ℂ a).toLinearMap.restrictScalars ℝ
  have h₁ (k l : ℕ) (u : Fin k → H) (v : Fin l → H) (hu : ∀ i,u i ∈ Submodule.span ℝ s)
      (hv : ∀ i,v i ∈ Submodule.span ℝ s) : ⟪a,monomial u v⟫_ℂ=0 := by
    have h (w : Fin l → H) (hw : ∀ i,w i ∈ s) : ⟪a,monomial u w⟫_ℂ=0 :=
      multilinear_eq_zero_of_span (L.compMultilinearMap (bosonMap k w))
        (fun u hu => h₀ k l u w hu hw) u hu
    exact multilinear_eq_zero_of_span (L.compAlternatingMap (fermionMap u l)).toMultilinearMap h v hv
  have h₂ (k l : ℕ) (u : Fin k → H) (v : Fin l → H) : ⟪a,monomial u v⟫_ℂ=0 := by
    have hc : IsClosed {p : (Fin k → H) × (Fin l → H) | ⟪a,monomial p.1 p.2⟫_ℂ=0} :=
      isClosed_eq (continuous_const.inner (continuous_monomial k l)) continuous_const
    have hd : Dense ((univ.pi fun _ : Fin k => (Submodule.span ℝ s : Set H)) ×ˢ
        (univ.pi fun _ : Fin l => (Submodule.span ℝ s : Set H))) :=
      (dense_pi univ fun _ _ => hs).prod (dense_pi univ fun _ _ => hs)
    exact hc.closure_subset_iff.mpr
      (show _ ⊆ {p : (Fin k → H) × (Fin l → H) | ⟪a,monomial p.1 p.2⟫_ℂ=0} from
        fun p hp => h₁ k l p.1 p.2 (fun i => hp.1 i trivial) fun i => hp.2 i trivial)
      (hd (u,v))
  refine eq_zero_of_inner (dense_span_vector (H:=H)) ?_
  rintro _ ⟨⟨k,l,u,v⟩,rfl⟩
  exact inner_eq_zero_symm.mp (h₂ k l u v)

variable {H' H'' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  [NormedAddCommGroup H''] [InnerProductSpace ℝ H'']

def Mode.map (U : H →ₗᵢ[ℝ] H') (p : Mode H) : Mode H' :=
  ⟨p.bosons,p.fermions,U ∘ p.boson,U ∘ p.fermion⟩

theorem form_map (U : H →ₗᵢ[ℝ] H') (p q : Mode H) : form (p.map U) (q.map U)=form p q := by
  obtain ⟨k,l,u,v⟩ := p
  obtain ⟨k',l',w,z⟩ := q
  by_cases h : k'=k ∧ l'=l
  · obtain ⟨rfl,rfl⟩ := h
    have he {n : ℕ} (a b : Fin n → H) : pairing (U ∘ a) (U ∘ b)=pairing a b := by
      apply Matrix.ext
      intro i j
      exact U.inner_map_map _ _
    simp only [Mode.map,form_mk,bosonForm,fermionForm,he]
  · exact (form_eq_zero (p:=Mode.map U ⟨k,l,u,v⟩) (q:=Mode.map U ⟨k',l',w,z⟩) h).trans
      (form_eq_zero (p:=⟨k,l,u,v⟩) (q:=⟨k',l',w,z⟩) h).symm

def secondQuantization (U : H →ₗᵢ[ℝ] H') : Fock H →ₗᵢ[ℂ] Fock H' :=
  gramIsometry (u:=vector) (v:=fun p => vector (p.map U)) dense_span_vector fun p q => by
    rw [inner_vector,inner_vector,form_map]

theorem secondQuantization_vector (U : H →ₗᵢ[ℝ] H') (p : Mode H) :
    secondQuantization U (vector p)=vector (p.map U) := gramIsometry_apply _ _ p

theorem secondQuantization_monomial (U : H →ₗᵢ[ℝ] H') {k l : ℕ} (u : Fin k → H)
    (v : Fin l → H) : secondQuantization U (monomial u v)=monomial (U ∘ u) (U ∘ v) :=
  secondQuantization_vector U _

theorem linearMap_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : Fock H →L[ℂ] F} (h : ∀ p,S (vector p)=T (vector p)) : S=T := by
  refine ContinuousLinearMap.ext_on dense_span_vector ?_
  rintro _ ⟨p,rfl⟩
  exact h p

theorem secondQuantization_comp (U : H' →ₗᵢ[ℝ] H'') (V : H →ₗᵢ[ℝ] H') (a : Fock H) :
    secondQuantization U (secondQuantization V a)=secondQuantization (U.comp V) a := by
  have h : (secondQuantization U).toContinuousLinearMap.comp
      (secondQuantization V).toContinuousLinearMap=
        (secondQuantization (U.comp V)).toContinuousLinearMap := by
    refine linearMap_ext fun p => ?_
    change secondQuantization U (secondQuantization V (vector p))=secondQuantization (U.comp V) (vector p)
    rw [secondQuantization_vector,secondQuantization_vector,secondQuantization_vector]
    rfl
  exact congrArg (fun T : Fock H →L[ℂ] Fock H'' => T a) h

theorem secondQuantization_id (a : Fock H) :
    secondQuantization (LinearIsometry.id : H →ₗᵢ[ℝ] H) a=a := by
  have h : (secondQuantization (LinearIsometry.id : H →ₗᵢ[ℝ] H)).toContinuousLinearMap=
      ContinuousLinearMap.id ℂ (Fock H) := by
    refine linearMap_ext fun p => ?_
    change secondQuantization LinearIsometry.id (vector p)=vector p
    rw [secondQuantization_vector]
    rfl
  exact congrArg (fun T : Fock H →L[ℂ] Fock H => T a) h

def secondQuantizationEquiv (U : H ≃ₗᵢ[ℝ] H') : Fock H ≃ₗᵢ[ℂ] Fock H' where
  __ := (secondQuantization U.toLinearIsometry).toLinearMap
  invFun := secondQuantization U.symm.toLinearIsometry
  left_inv a := by
    change secondQuantization U.symm.toLinearIsometry (secondQuantization U.toLinearIsometry a)=a
    rw [secondQuantization_comp,show U.symm.toLinearIsometry.comp U.toLinearIsometry=
      LinearIsometry.id from LinearIsometry.ext U.symm_apply_apply,secondQuantization_id]
  right_inv a := by
    change secondQuantization U.toLinearIsometry (secondQuantization U.symm.toLinearIsometry a)=a
    rw [secondQuantization_comp,show U.toLinearIsometry.comp U.symm.toLinearIsometry=
      LinearIsometry.id from LinearIsometry.ext U.apply_symm_apply,secondQuantization_id]
  norm_map' := (secondQuantization U.toLinearIsometry).norm_map

theorem secondQuantizationEquiv_monomial (U : H ≃ₗᵢ[ℝ] H') {k l : ℕ} (u : Fin k → H)
    (v : Fin l → H) : secondQuantizationEquiv U (monomial u v)=monomial (U ∘ u) (U ∘ v) :=
  secondQuantization_monomial U.toLinearIsometry u v

def sign (p : Mode H) : ℂ := (-1)^p.fermions

theorem inner_sign (p q : Mode H) :
    ⟪sign p • vector p,sign q • vector q⟫_ℂ=⟪vector p,vector q⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,inner_vector]
  by_cases h : q.bosons=p.bosons ∧ q.fermions=p.fermions
  · rw [sign,sign,h.2,map_pow,map_neg,map_one,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,
      one_pow,one_mul]
  · rw [form_eq_zero h,Complex.ofReal_zero,mul_zero,mul_zero]

variable (H) in
def parityIsometry : Fock H →ₗᵢ[ℂ] Fock H :=
  gramIsometry (u:=vector) (v:=fun p => sign p • vector p) dense_span_vector inner_sign

variable (H) in
def parity : Fock H →L[ℂ] Fock H := (parityIsometry H).toContinuousLinearMap

theorem parity_vector (p : Mode H) : parity H (vector p)=sign p • vector p :=
  gramIsometry_apply (u:=vector) (v:=fun p => sign p • vector p) dense_span_vector inner_sign p

theorem parity_monomial {k l : ℕ} (u : Fin k → H) (v : Fin l → H) :
    parity H (monomial u v)=(-1:ℂ)^l • monomial u v := parity_vector _

theorem parity_square : parity H*parity H=1 := by
  refine linearMap_ext fun p => ?_
  change parity H (parity H (vector p))=vector p
  have h : sign p*sign p=1 := by
    rw [sign,← mul_pow,neg_one_mul,neg_neg,one_pow]
  rw [parity_vector,map_smul,parity_vector,smul_smul,h,one_smul]

theorem parity_selfAdjoint : IsSelfAdjoint (parity H) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro a b
  have h := (parityIsometry H).inner_map_map a (parity H b)
  have he : parityIsometry H (parity H b)=b :=
    congrArg (fun T : Fock H →L[ℂ] Fock H => T b) parity_square
  rw [he] at h
  exact h

theorem parity_secondQuantization (U : H ≃ₗᵢ[ℝ] H') (a : Fock H) :
    secondQuantizationEquiv U (parity H a)=parity H' (secondQuantizationEquiv U a) := by
  have h : (secondQuantization U.toLinearIsometry).toContinuousLinearMap.comp (parity H)=
      (parity H').comp (secondQuantization U.toLinearIsometry).toContinuousLinearMap := by
    refine linearMap_ext fun p => ?_
    change secondQuantization U.toLinearIsometry (parity H (vector p))=
      parity H' (secondQuantization U.toLinearIsometry (vector p))
    rw [parity_vector,map_smul,secondQuantization_vector,parity_vector]
    rfl
  exact congrArg (fun T : Fock H →L[ℂ] Fock H' => T a) h

end FockSpace

end Bost.Amenable.HigsonKasparov
