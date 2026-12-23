module

public import Bost.Amenable.HigsonKasparovFock
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

@[expose] public noncomputable section

open Set Filter Topology Equiv ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Bost.Amenable.HigsonKasparov

namespace FockSpace

attribute [local irreducible] monomial

def drop {X : Type*} {n : ℕ} (j : Fin n) (w : Fin n → X) : Fin (n-1) → X :=
  match n, j, w with
  | 0, j, _ => j.elim0
  | _+1, j, w => w ∘ j.succAbove

theorem comp_drop {X Y : Type*} (g : X → Y) {n : ℕ} (j : Fin n) (w : Fin n → X) :
    g ∘ drop j w=drop j (g ∘ w) := by
  cases n with
  | zero => exact j.elim0
  | succ n => rfl

def lowMode {X : Type*} (p : Mode X) (j : Fin p.bosons) : Mode X :=
  ⟨p.bosons-1,p.fermions+1,drop j p.boson,Fin.cons (p.boson j) p.fermion⟩

def raiseMode {X : Type*} (p : Mode X) (j : Fin p.fermions) : Mode X :=
  ⟨p.bosons+1,p.fermions-1,Fin.cons (p.fermion j) p.boson,drop j p.fermion⟩

theorem cons_succ_succAbove {X : Type*} {n : ℕ} (a : X) (w : Fin (n+1) → X) (j : Fin (n+1)) :
    (Fin.cons a w : Fin (n+2) → X) ∘ j.succ.succAbove=Fin.cons a (w ∘ j.succAbove) := by
  funext k
  cases k using Fin.cases with
  | zero => simp
  | succ k => simp [Fin.succ_succAbove_succ]

theorem neg_one_pow_succAbove_predAbove {n : ℕ} (j : Fin (n+2)) (i : Fin (n+1)) :
    (-1:ℂ)^(j.succAbove i : ℕ)*(-1)^(i.predAbove j : ℕ)=
      -((-1)^(j : ℕ)*(-1)^(i : ℕ)) := by
  rcases lt_or_ge i.castSucc j with h | h
  · have h₁ : j.succAbove i=i.castSucc := Fin.succAbove_of_castSucc_lt _ _ h
    have h₂ : (i.predAbove j : ℕ)+1=(j:ℕ) := by
      have h₃ : (i:ℕ)<(j:ℕ) := h
      rw [Fin.predAbove_of_castSucc_lt _ _ h,Fin.val_pred]
      omega
    rw [h₁,Fin.val_castSucc,← h₂,pow_succ]
    ring
  · have h₁ : j.succAbove i=i.succ := Fin.succAbove_of_le_castSucc _ _ h
    have h₂ : (i.predAbove j : ℕ)=(j:ℕ) := by
      rw [Fin.predAbove_of_le_castSucc _ _ h,Fin.coe_castPred]
    rw [h₁,Fin.val_succ,h₂,pow_succ]
    ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem permanent_succ_column_zero {n : ℕ} (M : Matrix (Fin n.succ) (Fin n.succ) ℝ) :
    M.permanent=∑ i : Fin n.succ,M i 0*(M.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent,Finset.univ_perm_fin_succ,← Finset.univ_product_univ]
  simp only [Finset.sum_map,Equiv.toEmbedding_apply,Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ,Matrix.permanent,Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self,Equiv.refl_apply,Fin.succAbove_zero,Matrix.submatrix_apply]
  · rw [Matrix.permanent,Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft i.cycleRange)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ,Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ,Matrix.submatrix_apply,Equiv.coe_mulLeft,
      Equiv.Perm.mul_apply,Fin.succAbove_cycleRange]

theorem bosonForm_cons {n : ℕ} (u : Fin (n+1) → H) (a : H) (w : Fin n → H) :
    bosonForm u (Fin.cons a w)=∑ j,⟪u j,a⟫_ℝ*bosonForm (u ∘ j.succAbove) w := by
  rw [bosonForm,permanent_succ_column_zero]
  rfl

theorem fermionForm_cons {n : ℕ} (a : H) (v : Fin n → H) (z : Fin (n+1) → H) :
    fermionForm (Fin.cons a v) z=
      ∑ i : Fin (n+1),(-1:ℝ)^(i:ℕ)*⟪a,z i⟫_ℝ*fermionForm v (z ∘ i.succAbove) := by
  rw [fermionForm,Matrix.det_succ_row_zero]
  rfl

theorem monomial_cons_boson_add {k l : ℕ} (a c : H) (u : Fin k → H) (v : Fin l → H) :
    monomial (Fin.cons (a+c) u) v=monomial (Fin.cons a u) v+monomial (Fin.cons c u) v := by
  have h : monomial (Function.update (Fin.cons 0 u) 0 (a+c)) v=
      monomial (Function.update (Fin.cons 0 u) 0 a) v+monomial (Function.update (Fin.cons 0 u) 0 c) v :=
    (bosonMap (H:=H) (k+1) v).map_update_add (Fin.cons 0 u) 0 a c
  simpa only [Fin.update_cons_zero] using h

theorem monomial_cons_boson_smul {k l : ℕ} (t : ℝ) (a : H) (u : Fin k → H) (v : Fin l → H) :
    monomial (Fin.cons (t • a) u) v=(t:ℂ) • monomial (Fin.cons a u) v := by
  have h : monomial (Function.update (Fin.cons 0 u) 0 (t • a)) v=
      t • monomial (Function.update (Fin.cons 0 u) 0 a) v :=
    (bosonMap (H:=H) (k+1) v).map_update_smul (Fin.cons 0 u) 0 t a
  rw [← Complex.coe_smul] at h
  simpa only [Fin.update_cons_zero] using h

theorem monomial_cons_fermion_add {k l : ℕ} (a c : H) (u : Fin k → H) (v : Fin l → H) :
    monomial u (Fin.cons (a+c) v)=monomial u (Fin.cons a v)+monomial u (Fin.cons c v) := by
  have h : monomial u (Function.update (Fin.cons 0 v) 0 (a+c))=
      monomial u (Function.update (Fin.cons 0 v) 0 a)+monomial u (Function.update (Fin.cons 0 v) 0 c) :=
    (fermionMap u (l+1)).map_update_add (Fin.cons 0 v) 0 a c
  simpa only [Fin.update_cons_zero] using h

theorem monomial_cons_fermion_smul {k l : ℕ} (t : ℝ) (a : H) (u : Fin k → H) (v : Fin l → H) :
    monomial u (Fin.cons (t • a) v)=(t:ℂ) • monomial u (Fin.cons a v) := by
  have h : monomial u (Function.update (Fin.cons 0 v) 0 (t • a))=
      t • monomial u (Function.update (Fin.cons 0 v) 0 a) :=
    (fermionMap u (l+1)).map_update_smul (Fin.cons 0 v) 0 t a
  rw [← Complex.coe_smul] at h
  simpa only [Fin.update_cons_zero] using h

theorem monomial_fermion_perm {k l : ℕ} (σ : Perm (Fin l)) (u : Fin k → H) (v : Fin l → H) :
    monomial u (v ∘ σ)=((Perm.sign σ : ℤ) : ℂ) • monomial u v := by
  have h := (fermionMap u l).map_perm v σ
  change monomial u (v ∘ σ)=Perm.sign σ • monomial u v at h
  rw [h,Units.smul_def,Int.cast_smul_eq_zsmul]

theorem cons_cons_swap {X : Type*} {n : ℕ} (a c : X) (w : Fin n → X) :
    (Fin.cons a (Fin.cons c w) : Fin (n+2) → X) ∘ Equiv.swap 0 1=Fin.cons c (Fin.cons a w) := by
  funext k
  cases k using Fin.cases with
  | zero => simp
  | succ k =>
    cases k using Fin.cases with
    | zero => simp
    | succ k =>
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (by rw [← Fin.succ_zero_eq_one]; exact fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))]
      simp

theorem monomial_swap_boson {k l : ℕ} (a c : H) (u : Fin k → H) (v : Fin l → H) :
    monomial (Fin.cons a (Fin.cons c u)) v=monomial (Fin.cons c (Fin.cons a u)) v := by
  rw [← cons_cons_swap c a,monomial_perm]

theorem monomial_swap_fermion {k l : ℕ} (a c : H) (u : Fin k → H) (v : Fin l → H) :
    monomial u (Fin.cons a (Fin.cons c v))=-monomial u (Fin.cons c (Fin.cons a v)) := by
  rw [← cons_cons_swap c a,monomial_fermion_perm,
    Perm.sign_swap (show (0:Fin (l+2)) ≠ 1 from zero_ne_one)]
  simp

theorem monomial_insert_boson {k l : ℕ} (u : Fin (k+1) → H) (j : Fin (k+1)) (v : Fin l → H) :
    monomial (Fin.cons (u j) (u ∘ j.succAbove)) v=monomial u v := by
  rw [show Fin.cons (u j) (u ∘ j.succAbove)=u ∘ j.cycleRange.symm from
    Fin.cons_removeNth_eq_comp_cycleRange_symm u j,monomial_perm]

theorem monomial_insert_fermion {k l : ℕ} (u : Fin k → H) (v : Fin (l+1) → H) (j : Fin (l+1)) :
    monomial u (Fin.cons (v j) (v ∘ j.succAbove))=(-1:ℂ)^(j:ℕ) • monomial u v := by
  rw [show Fin.cons (v j) (v ∘ j.succAbove)=v ∘ j.cycleRange.symm from
    Fin.cons_removeNth_eq_comp_cycleRange_symm v j,monomial_fermion_perm,Perm.sign_symm,
    Fin.sign_cycleRange]
  simp

variable (D : Submodule ℝ H)

def coreVector (p : Mode D) : Fock H :=
  monomial (fun i => (p.boson i : H)) fun i => (p.fermion i : H)

def lowVector (h : D →ₗ[ℝ] H) (p : Mode D) (j : Fin p.bosons) : Fock H :=
  monomial (drop j fun i => (p.boson i : H)) (Fin.cons (h (p.boson j)) fun i => (p.fermion i : H))

def raiseVector (h : D →ₗ[ℝ] H) (p : Mode D) (j : Fin p.fermions) : Fock H :=
  monomial (Fin.cons (h (p.fermion j)) fun i => (p.boson i : H)) (drop j fun i => (p.fermion i : H))

def image (h : D →ₗ[ℝ] H) (p : Mode D) : Fock H :=
  (Real.sqrt 2 : ℂ) • (∑ j : Fin p.bosons,lowVector D h p j+
    ∑ j : Fin p.fermions,(-1:ℂ)^(j:ℕ) • raiseVector D h p j)

theorem inner_lowering (h : D →ₗ[ℝ] H) (hs : ∀ x y : D,⟪h x,(y:H)⟫_ℝ=⟪(x:H),h y⟫_ℝ)
    (p q : Mode D) : ⟪∑ j,lowVector D h p j,coreVector D q⟫_ℂ=
      ⟪coreVector D p,∑ j : Fin q.fermions,(-1:ℂ)^(j:ℕ) • raiseVector D h q j⟫_ℂ := by
  obtain ⟨k,l,u,v⟩ := p
  obtain ⟨k',l',w,z⟩ := q
  by_cases hq : k'+1=k ∧ l'=l+1
  · obtain ⟨rfl,rfl⟩ := hq
    let u' : Fin (k'+1) → H := fun i => (u i : H)
    let v' : Fin l → H := fun i => (v i : H)
    let w' : Fin k' → H := fun i => (w i : H)
    let z' : Fin (l+1) → H := fun i => (z i : H)
    change ⟪∑ j : Fin (k'+1),monomial (u' ∘ j.succAbove) (Fin.cons (h (u j)) v'),monomial w' z'⟫_ℂ=
      ⟪monomial u' v',∑ i : Fin (l+1),(-1:ℂ)^(i:ℕ) •
        monomial (Fin.cons (h (z i)) w') (z' ∘ i.succAbove)⟫_ℂ
    rw [sum_inner,inner_sum]
    have hl (j : Fin (k'+1)) : ⟪monomial (u' ∘ j.succAbove) (Fin.cons (h (u j)) v'),monomial w' z'⟫_ℂ=
        ∑ i : Fin (l+1),((bosonForm (u' ∘ j.succAbove) w'*((-1)^(i:ℕ)*⟪h (u j),z' i⟫_ℝ*
          fermionForm v' (z' ∘ i.succAbove)) : ℝ) : ℂ) := by
      rw [inner_monomial,fermionForm_cons,Finset.mul_sum,Complex.ofReal_sum]
    have hr (i : Fin (l+1)) : ⟪monomial u' v',(-1:ℂ)^(i:ℕ) •
          monomial (Fin.cons (h (z i)) w') (z' ∘ i.succAbove)⟫_ℂ=
        ∑ j : Fin (k'+1),((bosonForm (u' ∘ j.succAbove) w'*((-1)^(i:ℕ)*⟪h (u j),z' i⟫_ℝ*
          fermionForm v' (z' ∘ i.succAbove)) : ℝ) : ℂ) := by
      rw [inner_smul_right,inner_monomial,bosonForm_cons,Finset.sum_mul,Complex.ofReal_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ⟪u' j,h (z i)⟫_ℝ=⟪h (u j),z' i⟫_ℝ from (hs (u j) (z i)).symm]
      push_cast
      ring
    simp_rw [hl,hr]
    exact Finset.sum_comm
  · rw [sum_inner,inner_sum,Finset.sum_eq_zero,Finset.sum_eq_zero]
    · intro j _
      change Fin l' at j
      have hl : l'-1+1=l' := by
        have := j.isLt
        omega
      rw [inner_smul_right]
      refine mul_eq_zero_of_right _ (inner_monomial_ne _ _ _ _ fun h' => hq ?_)
      change k'+1=k ∧ l'-1=l at h'
      exact ⟨h'.1,by omega⟩
    · intro j _
      change Fin k at j
      refine inner_monomial_ne _ _ _ _ fun h' => hq ?_
      change k'=k-1 ∧ l'=l+1 at h'
      have := j.isLt
      exact ⟨by omega,h'.2⟩

theorem inner_image (h : D →ₗ[ℝ] H) (hs : ∀ x y : D,⟪h x,(y:H)⟫_ℝ=⟪(x:H),h y⟫_ℝ)
    (p q : Mode D) : ⟪image D h p,coreVector D q⟫_ℂ=⟪coreVector D p,image D h q⟫_ℂ := by
  have h₂ : ⟪∑ j : Fin p.fermions,(-1:ℂ)^(j:ℕ) • raiseVector D h p j,coreVector D q⟫_ℂ=
      ⟪coreVector D p,∑ j,lowVector D h q j⟫_ℂ := by
    rw [← inner_conj_symm,← inner_lowering D h hs q p,inner_conj_symm]
  rw [image,image,inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_add_left,
    inner_add_right,inner_lowering D h hs p q,h₂,add_comm]

theorem lowVector_add (h₁ h₂ : D →ₗ[ℝ] H) (p : Mode D) (j : Fin p.bosons) :
    lowVector D (h₁+h₂) p j=lowVector D h₁ p j+lowVector D h₂ p j :=
  monomial_cons_fermion_add _ _ _ _

theorem image_add (h₁ h₂ : D →ₗ[ℝ] H) (p : Mode D) :
    image D (h₁+h₂) p=image D h₁ p+image D h₂ p := by
  have hl (j : Fin p.bosons) := lowVector_add D h₁ h₂ p j
  have hr (j : Fin p.fermions) : raiseVector D (h₁+h₂) p j=
      raiseVector D h₁ p j+raiseVector D h₂ p j := monomial_cons_boson_add _ _ _ _
  simp only [image,hl,hr,Finset.sum_add_distrib,smul_add]
  abel

theorem image_smul (t : ℝ) (h : D →ₗ[ℝ] H) (p : Mode D) :
    image D (t • h) p=(t:ℂ) • image D h p := by
  have hl (j : Fin p.bosons) : lowVector D (t • h) p j=(t:ℂ) • lowVector D h p j :=
    monomial_cons_fermion_smul _ _ _ _
  have hr (j : Fin p.fermions) : raiseVector D (t • h) p j=(t:ℂ) • raiseVector D h p j :=
    monomial_cons_boson_smul _ _ _ _
  simp only [image,hl,hr,smul_comm _ (t:ℂ),← Finset.smul_sum,← smul_add]

def coreMap : (Mode D →₀ ℂ) →ₗ[ℂ] Fock H := Finsupp.linearCombination ℂ (coreVector D)

def actMap (h : D →ₗ[ℝ] H) : (Mode D →₀ ℂ) →ₗ[ℂ] Fock H :=
  Finsupp.linearCombination ℂ (image D h)

theorem inner_actMap (h : D →ₗ[ℝ] H) (hs : ∀ x y : D,⟪h x,(y:H)⟫_ℝ=⟪(x:H),h y⟫_ℝ)
    (c d : Mode D →₀ ℂ) : ⟪actMap D h c,coreMap D d⟫_ℂ=⟪coreMap D c,actMap D h d⟫_ℂ := by
  simp only [actMap,coreMap,Finsupp.linearCombination_apply,Finsupp.sum_inner,Finsupp.inner_sum,
    inner_smul_left,inner_smul_right,inner_image D h hs]

theorem dense_coreVector (hd : Dense (D : Set H)) :
    Dense (Submodule.span ℂ (range (coreVector D)) : Set (Fock H)) := by
  have h := dense_span_monomial_of (s:=(D:Set H)) (by rwa [Submodule.span_eq])
  refine h.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨k,l,u,v,hu,hv,rfl⟩
  exact Submodule.subset_span ⟨⟨k,l,fun i => ⟨u i,hu i⟩,fun i => ⟨v i,hv i⟩⟩,rfl⟩

theorem actMap_eq_of_coreMap_eq (h : D →ₗ[ℝ] H)
    (hs : ∀ x y : D,⟪h x,(y:H)⟫_ℝ=⟪(x:H),h y⟫_ℝ) (hd : Dense (D : Set H))
    {c d : Mode D →₀ ℂ} (he : coreMap D c=coreMap D d) : actMap D h c=actMap D h d := by
  refine sub_eq_zero.mp ?_
  rw [← map_sub]
  refine eq_zero_of_inner (dense_coreVector D hd) ?_
  rintro _ ⟨p,rfl⟩
  have h₁ : coreMap D (Finsupp.single p 1)=coreVector D p := by
    simp [coreMap,Finsupp.linearCombination_single]
  rw [← h₁,← inner_actMap D h hs,map_sub,he,sub_self,inner_zero_right]

structure Diagonalization (h : D →ₗ[ℝ] H) (ι : Type*) where
  basis : HilbertBasis ι ℝ H
  weight : ι → ℝ
  mem : ∀ i,basis i ∈ D
  eigen : ∀ i,h ⟨basis i,mem i⟩=weight i • basis i
  symmetric : ∀ x y : D,⟪h x,(y:H)⟫_ℝ=⟪(x:H),h y⟫_ℝ

namespace Diagonalization

variable {D} {h : D →ₗ[ℝ] H} {ι : Type*} (E : Diagonalization D h ι)

include E in
theorem dense_domain : Dense (D : Set H) := by
  have hs : Dense (Submodule.span ℝ (range E.basis) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr E.basis.dense_span
  exact hs.mono (Submodule.span_le.mpr (range_subset_iff.mpr E.mem))

def basisVector (p : Mode ι) : Fock H := monomial (E.basis ∘ p.boson) (E.basis ∘ p.fermion)

def basisMode (p : Mode ι) : Mode D :=
  ⟨p.bosons,p.fermions,fun i => ⟨E.basis (p.boson i),E.mem _⟩,
    fun i => ⟨E.basis (p.fermion i),E.mem _⟩⟩

theorem coreVector_basisMode (p : Mode ι) : coreVector D (E.basisMode p)=E.basisVector p := rfl

def action (p : Mode ι) : Fock H :=
  (Real.sqrt 2 : ℂ) • (∑ j,(E.weight (p.boson j) : ℂ) • E.basisVector (lowMode p j)+
    ∑ j : Fin p.fermions,((-1:ℂ)^(j:ℕ)*(E.weight (p.fermion j) : ℂ)) •
      E.basisVector (raiseMode p j))

theorem image_basisMode (p : Mode ι) : image D h (E.basisMode p)=E.action p := by
  have hl (j : Fin p.bosons) : lowVector D h (E.basisMode p) j=
      (E.weight (p.boson j) : ℂ) • E.basisVector (lowMode p j) := by
    change monomial (drop j (E.basis ∘ p.boson)) (Fin.cons (h ⟨E.basis (p.boson j),E.mem _⟩)
      (E.basis ∘ p.fermion))=_
    rw [E.eigen,monomial_cons_fermion_smul,basisVector]
    change _=_ • monomial (E.basis ∘ drop j p.boson)
      (E.basis ∘ Fin.cons (p.boson j) p.fermion)
    rw [comp_drop,Fin.comp_cons]
  have hr (j : Fin p.fermions) : raiseVector D h (E.basisMode p) j=
      (E.weight (p.fermion j) : ℂ) • E.basisVector (raiseMode p j) := by
    change monomial (Fin.cons (h ⟨E.basis (p.fermion j),E.mem _⟩) (E.basis ∘ p.boson))
      (drop j (E.basis ∘ p.fermion))=_
    rw [E.eigen,monomial_cons_boson_smul,basisVector]
    change _=_ • monomial (E.basis ∘ Fin.cons (p.fermion j) p.boson)
      (E.basis ∘ drop j p.fermion)
    rw [comp_drop,Fin.comp_cons]
  change (Real.sqrt 2 : ℂ) • (∑ j : Fin p.bosons,lowVector D h (E.basisMode p) j+
    ∑ j : Fin p.fermions,(-1:ℂ)^(j:ℕ) • raiseVector D h (E.basisMode p) j)=_
  simp only [action,hl,hr,smul_smul]

theorem low_low {k l : ℕ} (f : Fin k → ι) (g : Fin l → ι) :
    ∑ j : Fin k,∑ i : Fin (k-1),((E.weight (f j) : ℂ)*(E.weight (drop j f i) : ℂ)) •
      E.basisVector (lowMode (lowMode ⟨k,l,f,g⟩ j) i)=0 := by
  match k, f with
  | 0, f => simp
  | 1, f => exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ =>
      absurd i.isLt (Nat.not_lt_zero _)
  | n+2, f =>
    let term (a : Fin (n+2) × Fin (n+1)) : Fock H :=
      ((E.weight (f a.1) : ℂ)*(E.weight (f (a.1.succAbove a.2)) : ℂ)) •
        monomial (E.basis ∘ ((f ∘ a.1.succAbove) ∘ a.2.succAbove))
          (Fin.cons (E.basis (f (a.1.succAbove a.2)))
            (Fin.cons (E.basis (f a.1)) (E.basis ∘ g)))
    have h₁ : ∑ j : Fin (n+2),∑ i : Fin (n+1),
        ((E.weight (f j) : ℂ)*(E.weight (drop j f i) : ℂ)) •
          E.basisVector (lowMode (lowMode ⟨n+2,l,f,g⟩ j) i)=∑ a,term a := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      change _ • monomial (E.basis ∘ ((f ∘ j.succAbove) ∘ i.succAbove))
        (E.basis ∘ Fin.cons (f (j.succAbove i)) (Fin.cons (f j) g))=_
      rw [Fin.comp_cons,Fin.comp_cons]
      rfl
    refine h₁.trans (Finset.sum_involution (fun a _ => (a.1.succAbove a.2,a.2.predAbove a.1))
      (fun a _ => ?_) (fun a _ _ he => Fin.succAbove_ne a.1 a.2 (congrArg Prod.fst he))
      (fun _ _ => Finset.mem_univ _) fun a _ => Prod.ext
        (Fin.succAbove_succAbove_predAbove _ _) (Fin.predAbove_predAbove_succAbove _ _))
    obtain ⟨j,i⟩ := a
    have hb : (f ∘ (j.succAbove i).succAbove) ∘ (i.predAbove j).succAbove=
        (f ∘ j.succAbove) ∘ i.succAbove := by
      funext m
      exact congrArg f (Fin.succAbove_succAbove_succAbove_predAbove j i m)
    change term (j,i)+term (j.succAbove i,i.predAbove j)=0
    simp only [term,Fin.succAbove_succAbove_predAbove,hb]
    rw [monomial_swap_fermion (E.basis (f j)),smul_neg,
      mul_comm (E.weight (f (j.succAbove i)) : ℂ),add_neg_cancel]

theorem raise_raise {k l : ℕ} (f : Fin k → ι) (g : Fin l → ι) :
    ∑ j : Fin l,∑ i : Fin (l-1),(((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ))*
        ((-1:ℂ)^(i:ℕ)*(E.weight (drop j g i) : ℂ))) •
      E.basisVector (raiseMode (raiseMode ⟨k,l,f,g⟩ j) i)=0 := by
  match l, g with
  | 0, g => simp
  | 1, g => exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ =>
      absurd i.isLt (Nat.not_lt_zero _)
  | n+2, g =>
    let term (a : Fin (n+2) × Fin (n+1)) : Fock H :=
      (((-1:ℂ)^(a.1:ℕ)*(E.weight (g a.1) : ℂ))*
        ((-1:ℂ)^(a.2:ℕ)*(E.weight (g (a.1.succAbove a.2)) : ℂ))) •
        monomial (Fin.cons (E.basis (g (a.1.succAbove a.2)))
            (Fin.cons (E.basis (g a.1)) (E.basis ∘ f)))
          (E.basis ∘ ((g ∘ a.1.succAbove) ∘ a.2.succAbove))
    have h₁ : ∑ j : Fin (n+2),∑ i : Fin (n+1),(((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ))*
          ((-1:ℂ)^(i:ℕ)*(E.weight (drop j g i) : ℂ))) •
          E.basisVector (raiseMode (raiseMode ⟨k,n+2,f,g⟩ j) i)=∑ a,term a := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      change _ • monomial (E.basis ∘ Fin.cons (g (j.succAbove i)) (Fin.cons (g j) f))
        (E.basis ∘ ((g ∘ j.succAbove) ∘ i.succAbove))=_
      rw [Fin.comp_cons,Fin.comp_cons]
      rfl
    refine h₁.trans (Finset.sum_involution (fun a _ => (a.1.succAbove a.2,a.2.predAbove a.1))
      (fun a _ => ?_) (fun a _ _ he => Fin.succAbove_ne a.1 a.2 (congrArg Prod.fst he))
      (fun _ _ => Finset.mem_univ _) fun a _ => Prod.ext
        (Fin.succAbove_succAbove_predAbove _ _) (Fin.predAbove_predAbove_succAbove _ _))
    obtain ⟨j,i⟩ := a
    have hb : (g ∘ (j.succAbove i).succAbove) ∘ (i.predAbove j).succAbove=
        (g ∘ j.succAbove) ∘ i.succAbove := by
      funext m
      exact congrArg g (Fin.succAbove_succAbove_succAbove_predAbove j i m)
    have hsign := neg_one_pow_succAbove_predAbove j i
    have hc : (((-1:ℂ)^(j.succAbove i:ℕ)*(E.weight (g (j.succAbove i)) : ℂ))*
          ((-1:ℂ)^(i.predAbove j:ℕ)*(E.weight (g j) : ℂ)))=
        -(((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ))*
          ((-1:ℂ)^(i:ℕ)*(E.weight (g (j.succAbove i)) : ℂ))) := by
      rw [mul_mul_mul_comm,hsign]
      ring
    change term (j,i)+term (j.succAbove i,i.predAbove j)=0
    simp only [term,Fin.succAbove_succAbove_predAbove,hb]
    rw [monomial_swap_boson (E.basis (g j)),hc,neg_smul,add_neg_cancel]

theorem low_raise {k l : ℕ} (f : Fin k → ι) (g : Fin l → ι) :
    (∑ j : Fin l,∑ i : Fin (k+1),(((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ))*
        (E.weight ((Fin.cons (g j) f : Fin (k+1) → ι) i) : ℂ)) •
          E.basisVector (lowMode (raiseMode ⟨k,l,f,g⟩ j) i))+
      ∑ i : Fin k,∑ j : Fin (l+1),((E.weight (f i) : ℂ)*((-1:ℂ)^(j:ℕ)*
        (E.weight ((Fin.cons (f i) g : Fin (l+1) → ι) j) : ℂ))) •
          E.basisVector (raiseMode (lowMode ⟨k,l,f,g⟩ i) j)=
      (∑ j,(E.weight (g j) : ℂ)^2+∑ i,(E.weight (f i) : ℂ)^2) •
        E.basisVector ⟨k,l,f,g⟩ := by
  let e : Fock H := E.basisVector ⟨k,l,f,g⟩
  let X (j : Fin l) (i : Fin k) : Fock H :=
    ((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ)*(E.weight (f i) : ℂ)) •
      E.basisVector (lowMode (raiseMode ⟨k,l,f,g⟩ j) i.succ)
  have hA (j : Fin l) : ∑ i : Fin (k+1),(((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ))*
        (E.weight ((Fin.cons (g j) f : Fin (k+1) → ι) i) : ℂ)) •
          E.basisVector (lowMode (raiseMode ⟨k,l,f,g⟩ j) i)=
      (E.weight (g j) : ℂ)^2 • e+∑ i : Fin k,X j i := by
    obtain ⟨m,rfl⟩ : ∃ m,l=m+1 := ⟨l-1,by
      have := j.isLt
      omega⟩
    rw [Fin.sum_univ_succ]
    have h₀ : E.basisVector (lowMode (raiseMode ⟨k,m+1,f,g⟩ j) (0 : Fin (k+1)))=(-1:ℂ)^(j:ℕ) • e := by
      change monomial (E.basis ∘ (Fin.cons (g j) f ∘ Fin.succAbove 0))
        (E.basis ∘ Fin.cons (g j) (g ∘ j.succAbove))=_
      have hz : (Fin.cons (g j) f : Fin (k+1) → ι) ∘ Fin.succAbove 0=f := by
        funext i
        simp
      rw [hz,Fin.comp_cons]
      exact monomial_insert_fermion (E.basis ∘ f) (E.basis ∘ g) j
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => rfl)
    rw [h₀,smul_smul]
    refine congrArg (fun c : ℂ => c • e) ?_
    have hs : (-1:ℂ)^(j:ℕ)*(-1)^(j:ℕ)=1 := by
      rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
    change (-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ)*(E.weight (g j) : ℂ)*(-1)^(j:ℕ)=_
    linear_combination (E.weight (g j) : ℂ)^2*hs
  have hB (i : Fin k) : ∑ j : Fin (l+1),((E.weight (f i) : ℂ)*((-1:ℂ)^(j:ℕ)*
        (E.weight ((Fin.cons (f i) g : Fin (l+1) → ι) j) : ℂ))) •
          E.basisVector (raiseMode (lowMode ⟨k,l,f,g⟩ i) j)=
      (E.weight (f i) : ℂ)^2 • e-∑ j : Fin l,X j i := by
    obtain ⟨n,rfl⟩ : ∃ n,k=n+1 := ⟨k-1,by
      have := i.isLt
      omega⟩
    rw [Fin.sum_univ_succ,sub_eq_add_neg,← Finset.sum_neg_distrib]
    have h₀ : E.basisVector (raiseMode (lowMode ⟨n+1,l,f,g⟩ i) (0 : Fin (l+1)))=e := by
      change monomial (E.basis ∘ Fin.cons (f i) (f ∘ i.succAbove))
        (E.basis ∘ (Fin.cons (f i) g ∘ Fin.succAbove 0))=_
      have hz : (Fin.cons (f i) g : Fin (l+1) → ι) ∘ Fin.succAbove 0=g := by
        funext j
        simp
      rw [hz,Fin.comp_cons]
      exact monomial_insert_boson (E.basis ∘ f) i (E.basis ∘ g)
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
    · rw [h₀]
      refine congrArg (fun c : ℂ => c • e) ?_
      change (E.weight (f i) : ℂ)*((-1)^0*(E.weight (f i) : ℂ))=_
      ring
    · obtain ⟨m,rfl⟩ : ∃ m,l=m+1 := ⟨l-1,by
        have := j.isLt
        omega⟩
      have hv : E.basisVector (raiseMode (lowMode ⟨n+1,m+1,f,g⟩ i) j.succ)=
          E.basisVector (lowMode (raiseMode ⟨n+1,m+1,f,g⟩ j) i.succ) := by
        change monomial (E.basis ∘ Fin.cons (g j) (f ∘ i.succAbove))
            (E.basis ∘ (Fin.cons (f i) g ∘ j.succ.succAbove))=
          monomial (E.basis ∘ (Fin.cons (g j) f ∘ i.succ.succAbove))
            (E.basis ∘ Fin.cons (f i) (g ∘ j.succAbove))
        rw [cons_succ_succAbove,cons_succ_succAbove]
      rw [hv,← neg_smul]
      refine congrArg (fun c : ℂ => c • E.basisVector
        (lowMode (raiseMode ⟨n+1,m+1,f,g⟩ j) i.succ)) ?_
      change (E.weight (f i) : ℂ)*((-1)^(j.val+1)*(E.weight (g j) : ℂ))=
        -((-1)^(j:ℕ)*(E.weight (g j) : ℂ)*(E.weight (f i) : ℂ))
      rw [pow_succ]
      ring
  simp_rw [hA,hB]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_comm (f:=fun i j => X j i),
    add_smul,Finset.sum_smul,Finset.sum_smul]
  abel

end Diagonalization

end FockSpace

end Bost.Amenable.HigsonKasparov
